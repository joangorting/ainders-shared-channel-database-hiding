import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Alpha5
open Finset Function
noncomputable section
abbrev Word (q n : ℕ) := Fin n → Fin q
abbrev Table (q n : ℕ) := Word q n → ℤ
variable {q r n : ℕ}

def ZeroLineSum (q n : ℕ) : Submodule ℤ (Table q n) where
  carrier := {w | ∀ (x : Word q n) i, ∑ a, w (update x i a) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro w z hw hz x i
    simp [sum_add_distrib, hw x i, hz x i]
  smul_mem' := by
    intro c w hw x i
    simp [← mul_sum, hw x i]

def contrast (a : Fin r) (b : Fin (r+1)) : ℤ :=
  (if b = a.succ then 1 else 0) - (if b = 0 then 1 else 0)

def pureTable (f : Fin n → Fin q → ℤ) : Table q n := fun x => ∏ i, f i (x i)

theorem pure_zero (f : Fin n → Fin q → ℤ) (h : ∀ i, ∑ a, f i a = 0) :
    pureTable f ∈ ZeroLineSum q n := by
  intro x i
  have E (a : Fin q) : pureTable f (update x i a) =
      (∏ j ∈ univ.erase i, f j (x j)) * f i a := by
    unfold pureTable
    rw [← prod_erase_mul _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp_rw [E, ← mul_sum, h, mul_zero]

def basisTable (u : Word r n) := pureTable (fun i => contrast (u i))

theorem basis_zero (u : Word r n) : basisTable u ∈ ZeroLineSum (r+1) n :=
  pure_zero _ fun i => by simp [contrast, sum_sub_distrib]

def expand (c : Table r n) : ZeroLineSum (r+1) n :=
  ⟨∑ u, c u • basisTable u, Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (basis_zero u)⟩

theorem expand_apply (c : Table r n) (x : Word (r+1) n) :
    (expand c).val x = ∑ u, c u * basisTable u x := by
  simp [expand, Finset.sum_apply]

def reduce (w : ZeroLineSum (r+1) n) : Table r n := fun u => w.val (Fin.succ ∘ u)

theorem reduce_expand (c : Table r n) : reduce (expand c) = c := by
  funext u
  simp [reduce, expand_apply, basisTable, pureTable, contrast, Fintype.prod_ite_zero,
    ← funext_iff]

theorem reduce_injective : Injective (reduce (r := r) (n := n)) := by
  intro w z h
  have aux (s : Finset (Fin n)) (x : Word (r+1) n) (hx : ∀ i, x i = 0 → i ∈ s) :
      w.val x = z.val x := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have H (i) : ∃ a : Fin r, x i = a.succ := by
        exact Fin.exists_succ_eq_of_ne_zero (fun e => by simpa using hx i e) |>.imp fun _ e => e.symm
      choose u hu using H
      rw [show x = Fin.succ ∘ u from funext hu]
      exact congrFun h u
    | @insert i s hi ih =>
      by_cases e : x i = 0
      · have A := w.property x i
        have B := z.property x i
        rw [Fin.sum_univ_succ, ← e, update_eq_self] at A B
        have E : ∀ a : Fin r, w.val (update x i a.succ) = z.val (update x i a.succ) := by
          intro a
          apply ih
          intro j hj
          by_cases hj' : j = i
          · simp [hj'] at hj
          rw [update_of_ne hj'] at hj
          exact (mem_insert.mp (hx j hj)).resolve_left hj'
        simp_rw [E] at A
        exact add_right_cancel (A.trans B.symm)
      · apply ih
        intro j hj
        exact (mem_insert.mp (hx j hj)).resolve_left (by rintro rfl; contradiction)
  exact Subtype.ext (funext fun x => aux univ x fun _ _ => mem_univ _)

def contrastEquiv : ZeroLineSum (r+1) n ≃ₗ[ℤ] Table r n where
  toFun := reduce
  invFun := expand
  left_inv := fun _ => reduce_injective (reduce_expand _)
  right_inv := reduce_expand
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def output (p : Fin q → ℝ) (x : Word q n) (y : Fin n → Bool) : ℝ :=
  ∏ i, if y i then p (x i) else 1 - p (x i)

def moment (d : ℕ) (p : Fin (r+1) → ℝ) (c : Table r n) (b : Word d n) : ℝ :=
  ∑ u, (c u : ℝ) * ∏ i, (p (u i).succ - p 0) ^ ((b i).val + 1)

def U (d : ℕ) (p : Fin (r+1) → ℝ) (w : ZeroLineSum (r+1) n) := moment d p (reduce w)
end
end Alpha5
