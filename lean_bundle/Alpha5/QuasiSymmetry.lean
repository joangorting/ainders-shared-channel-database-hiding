import Alpha5.PaschObstruction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

namespace Alpha5
open Finset Function Equiv
noncomputable section
variable {q n : ℕ}

def histogram (x : Word q n) : Fin q →₀ ℕ := ∑ i, Finsupp.single (x i) 1

theorem histogram_card (x : Word q n) (a : Fin q) :
    histogram x a = Fintype.card {i // x i = a} := by
  simp [histogram, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

theorem histogram_eq (x y : Word q n) :
    histogram y = histogram x ↔ ∃ σ : Perm (Fin n), y = x ∘ σ := by
  constructor
  · intro h
    let e (a : Fin q) : {i // y i = a} ≃ {i // x i = a} :=
      Fintype.equivOfCardEq (by rw [← histogram_card, ← histogram_card, h])
    refine ⟨(sigmaFiberEquiv y).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv x)), ?_⟩
    funext i
    exact (e (y i) ⟨i,rfl⟩).property.symm
  · rintro ⟨σ,rfl⟩
    exact Equiv.sum_comp σ (fun i => Finsupp.single (x i) 1)

def wordOrbit (x : Word q n) := univ.filter (fun y : Word q n => histogram y = histogram x)

theorem mem_wordOrbit (x y : Word q n) :
    y ∈ wordOrbit x ↔ ∃ σ : Perm (Fin n), y = x ∘ σ := by
  simp [wordOrbit, histogram_eq]

def orbitPoly (w : Table q n) : MvPolynomial (Fin q) ℝ :=
  ∑ x, MvPolynomial.monomial (histogram x) (w x : ℝ)

theorem eval_orbitPoly (w : Table q n) (p : Fin q → ℝ) :
    MvPolynomial.eval p (orbitPoly w) = contract w (fun _ => p) := by
  rw [orbitPoly, map_sum]
  apply sum_congr rfl
  intro x _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [← prod_fiberwise univ x (fun i => p (x i))]
  apply prod_congr rfl
  intro a _
  rw [histogram_card, Fintype.card_subtype, ← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem orbitPoly_zero (w : Table q n) :
    orbitPoly w = 0 ↔ ∀ x : Word q n, ∑ y ∈ wordOrbit x, w y = 0 := by
  have E (m : Fin q →₀ ℕ) : (orbitPoly w).coeff m =
      ((∑ y with histogram y = m, w y : ℤ) : ℝ) := by
    simp [orbitPoly, MvPolynomial.coeff_monomial, sum_filter]
  constructor
  · intro H x
    have h := E (histogram x)
    rw [H, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact_mod_cast h.symm
  · intro H
    apply MvPolynomial.ext
    intro m
    rw [E, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases h : ∃ x : Word q n, histogram x = m
    · obtain ⟨x,rfl⟩ := h
      exact_mod_cast H x
    push Not at h
    simp [h]

theorem tensor_one_iff (w : ZeroLineSum q n) (p : Fin q → ℝ) :
    tensor 1 p w.val = 0 ↔ contract w.val (fun _ => p) = 0 := by
  rw [tensor_iff _ _ 0]
  constructor
  · intro H
    simpa using H (fun _ => 1) (fun _ => le_rfl)
  · intro H k hk
    by_cases h : ∃ i, k i = 0
    · obtain ⟨i,hi⟩ := h
      apply line_cancel _ i (fun x => w.property x i)
      intro x a
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [hj,hi]
      rw [update_of_ne hj]
    push Not at h
    have E (i) : k i = 1 := by have := hk i; have := h i; omega
    simpa only [E, pow_one, sub_zero] using H

theorem quasi_symmetry (w : ZeroLineSum q n) :
    (∀ p, tensor 1 p w.val = 0) ↔ ∀ x : Word q n, ∑ y ∈ wordOrbit x, w.val y = 0 := by
  rw [← orbitPoly_zero, MvPolynomial.funext_iff]
  simp only [tensor_one_iff, eval_orbitPoly, map_zero]

theorem quasi_symmetry_U (w : ZeroLineSum (q+1) n) :
    (∀ p, U 1 p w = 0) ↔ ∀ x : Word (q+1) n, ∑ y ∈ wordOrbit x, w.val y = 0 := by
  simpa only [tensor_iff_U] using quasi_symmetry w

theorem lift_blind (w : ZeroLineSum q n) (a b : Fin q)
    (h : ∀ p, tensor 1 p w.val = 0) (p : Fin q → ℝ) :
    tensor 1 p (liftEdge a b w.val) = 0 := by
  apply (tensor_one_iff ⟨_,liftEdge_zero a b w.property⟩ p).mpr
  rw [contract_edge]
  exact mul_eq_zero_of_right _ ((tensor_one_iff w p).mp (h p))

theorem orbit_two (x : Word q 2) : wordOrbit x = {x, ![x 1,x 0]} := by
  ext y
  rw [mem_wordOrbit, mem_insert, mem_singleton]
  constructor
  · rintro ⟨σ,rfl⟩
    have h := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    have cases2 (z : Fin 2) : z = 0 ∨ z = 1 := by omega
    obtain a | a := cases2 (σ 0) <;> obtain b | b := cases2 (σ 1) <;> simp [a,b] at h
    · left; funext i; fin_cases i <;> simp [a,b]
    · right; funext i; fin_cases i <;> simp [a,b]
  · rintro (rfl|rfl)
    · exact ⟨1,rfl⟩
    exact ⟨swap 0 1, by funext i; fin_cases i <;> simp⟩

theorem blind_two (w : ZeroLineSum q 2) :
    (∀ p, tensor 1 p w.val = 0) ↔ ∀ i j, w.val ![i,j] = -w.val ![j,i] := by
  rw [quasi_symmetry]
  have E (i j : Fin q) : (∑ y ∈ wordOrbit ![i,j], w.val y) = 0 ↔
      w.val ![i,j] = -w.val ![j,i] := by
    rw [orbit_two]
    change (∑ y ∈ {![i,j], ![j,i]}, w.val y) = 0 ↔ _
    by_cases h : i = j
    · subst j; simp; omega
    have ne : ![i,j] ≠ ![j,i] := fun he => h (congrFun he 0)
    rw [sum_insert (by simpa using ne), sum_singleton]
    omega
  constructor
  · exact fun H i j => (E i j).mp (H _)
  · intro H x
    have hx : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    exact hx ▸ (E (x 0) (x 1)).mpr (H _ _)

end
end Alpha5
