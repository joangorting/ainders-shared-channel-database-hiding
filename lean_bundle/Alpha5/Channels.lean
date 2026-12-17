import Alpha5.LatticeQuotient

namespace Alpha5
open Finset Function
noncomputable section
variable {q r n d : ℕ}

def tensor (d : ℕ) (p : Fin q → ℝ) (w : Table q n) (y : Fin d → Fin n → Bool) : ℝ :=
  ∑ x, (w x : ℝ) * ∏ j, output p x (y j)

def bern (z : ℝ) (b : Fin d → Bool) := ∏ j, if b j then z else 1-z

theorem bern_powers {α : Type} [Fintype α] (p : α → ℝ) (a : ℝ) (c : α → ℝ) :
    (∀ b : Fin d → Bool, ∑ x, c x * bern (p x) b = 0) ↔
    (∀ k : ℕ, k ≤ d → ∑ x, c x * (p x - a)^k = 0) := by
  induction d generalizing c with
  | zero =>
    simp [bern]
  | succ d ih =>
    have E : (∀ b : Fin (d+1) → Bool, ∑ x, c x * bern (p x) b = 0) ↔
        (∀ b : Fin d → Bool, ∑ x, (c x * p x) * bern (p x) b = 0) ∧
        (∀ b : Fin d → Bool, ∑ x, (c x * (1-p x)) * bern (p x) b = 0) := by
      constructor
      · intro H
        constructor
        · intro b
          simpa [bern,Fin.prod_univ_succ,mul_assoc] using H (Fin.cons true b)
        · intro b
          simpa [bern,Fin.prod_univ_succ,mul_assoc] using H (Fin.cons false b)
      · rintro ⟨A,B⟩ b
        simp only [bern,Fin.prod_univ_succ,← mul_assoc]
        cases hb : b 0
        · exact B (fun i => b i.succ)
        · exact A (fun i => b i.succ)
    rw [E,ih,ih]
    let M (k : ℕ) := ∑ x, c x * (p x - a)^k
    have A (k : ℕ) : ∑ x, c x * p x * (p x - a)^k = M (k+1) + a * M k := by
      unfold M
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have B (k : ℕ) : ∑ x, c x * (1-p x) * (p x - a)^k = M k - (M (k+1) + a * M k) := by
      rw [← A]
      unfold M
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [A,B]
    constructor
    · rintro ⟨H,K⟩ k hk
      change M k = 0
      have Z (l : ℕ) (hl : l ≤ d) : M l = 0 := by linarith [H l hl,K l hl]
      cases k with
      | zero => exact Z _ (Nat.zero_le _)
      | succ k =>
        have h : k ≤ d := by omega
        simpa [Z k h] using H k h
    · intro H
      change ∀ k, k ≤ d+1 → M k = 0 at H
      constructor <;> intro k hk <;> simp [H k (by omega),H (k+1) (by omega)]

def contract (w : Table q n) (f : Fin n → Fin q → ℝ) : ℝ :=
  ∑ x, (w x : ℝ) * ∏ i, f i (x i)

theorem contract_update (w : Table q n) (f : Fin n → Fin q → ℝ) (i : Fin n) (g : Fin q → ℝ) :
    contract w (update f i g) =
      ∑ x, ((w x : ℝ) * ∏ j ∈ univ.erase i, f j (x j)) * g (x i) := by
  apply sum_congr rfl
  intro x _
  rw [← prod_erase_mul _ _ (mem_univ i),update_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

def hybrid (w : Table q n) (p : Fin q → ℝ) (a : ℝ) (d : ℕ) (s : Finset (Fin n)) :=
  ∀ f : Fin n → Fin q → ℝ,
    (∀ i ∈ s, ∃ k : ℕ, k ≤ d ∧ f i = fun z => (p z - a)^k) →
    (∀ i ∉ s, ∃ b : Fin d → Bool, f i = fun z => bern (p z) b) → contract w f = 0

theorem hybrid_iff (w : Table q n) (p : Fin q → ℝ) (a : ℝ) (d : ℕ) (s : Finset (Fin n)) :
    hybrid w p a d s ↔ hybrid w p a d ∅ := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i t hi ih =>
    rw [← ih]
    have E (f : Fin n → Fin q → ℝ) :
        (∀ b : Fin d → Bool, contract w (update f i (fun z => bern (p z) b)) = 0) ↔
        (∀ k : ℕ, k ≤ d → contract w (update f i (fun z => (p z-a)^k)) = 0) := by
      simp only [contract_update]
      exact bern_powers (fun x : Word q n => p (x i)) a _
    constructor
    · intro H f A B
      obtain ⟨b,hb⟩ := B i hi
      have F := (E f).mpr (by
        intro k hk
        apply H
        · intro j hj
          rcases mem_insert.mp hj with rfl|hj
          · exact ⟨k,hk,update_self ..⟩
          rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact A j hj
        · intro j hj
          simp only [mem_insert,not_or] at hj
          rw [update_of_ne hj.1]
          exact B j hj.2) b
      rwa [← hb,update_eq_self] at F
    · intro H f A B
      obtain ⟨k,hk,hk'⟩ := A i (mem_insert_self ..)
      have F := (E f).mp (by
        intro b
        apply H
        · intro j hj
          rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact A j (mem_insert_of_mem hj)
        · intro j hj
          by_cases he : j = i
          · subst j; exact ⟨b,update_self ..⟩
          rw [update_of_ne he]
          exact B j (by simp [he,hj])) k hk
      rwa [← hk',update_eq_self] at F

theorem tensor_iff (w : Table q n) (p : Fin q → ℝ) (a : ℝ) (d : ℕ) :
    tensor d p w = 0 ↔
      ∀ k : Fin n → ℕ, (∀ i, k i ≤ d) → contract w (fun i z => (p z-a)^(k i)) = 0 := by
  have E (y : Fin d → Fin n → Bool) :
      tensor d p w y = contract w (fun i z => bern (p z) (fun j => y j i)) := by
    unfold tensor contract output bern
    exact sum_congr rfl fun _ _ => by rw [prod_comm]
  rw [show tensor d p w = 0 ↔ hybrid w p a d ∅ by
    constructor
    · intro H f _ B
      choose b hb using fun i => B i (notMem_empty _)
      rw [funext hb]
      exact (E (fun j i => b i j)).symm.trans (congrFun H _)
    · intro H
      funext y
      rw [E]
      exact H _ (by simp) (fun i _ => ⟨_,rfl⟩),← hybrid_iff w p a d univ]
  constructor
  · intro H k hk
    exact H _ (fun i _ => ⟨k i,hk i,rfl⟩) (by simp)
  · intro H f A _
    choose k hk he using fun i => A i (mem_univ _)
    rw [funext he]
    exact H k hk

theorem contract_reduce (w : ZeroLineSum (r+1) n) (f : Fin n → Fin (r+1) → ℝ) :
    contract w.val f = ∑ u, (reduce w u : ℝ) *
      ∏ i, (f i (u i).succ - f i 0) := by
  have E : (expand (reduce w)).val = w.val := congrArg Subtype.val
    (reduce_injective (reduce_expand (reduce w)))
  unfold contract
  conv_lhs => rw [← E]
  simp only [expand_apply,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [basisTable,pureTable,Int.cast_prod,mul_assoc,← prod_mul_distrib,← mul_sum,
    ← Fintype.prod_sum (fun i a => (contrast (u i) a : ℝ) * f i a)]
  simp [contrast,sub_mul,sum_sub_distrib]

theorem tensor_iff_U (w : ZeroLineSum (r+1) n) (p : Fin (r+1) → ℝ) (d : ℕ) :
    tensor d p w.val = 0 ↔ U d p w = 0 := by
  rw [tensor_iff _ _ (p 0)]
  constructor
  · intro H
    funext b
    have A := H (fun i => (b i).val+1) (fun i => (b i).isLt)
    rw [contract_reduce] at A
    simpa [U,moment] using A
  · intro H k hk
    rw [contract_reduce]
    by_cases hz : ∃ i, k i = 0
    · obtain ⟨i,hi⟩ := hz
      exact sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [hi]))
    push Not at hz
    let b : Word d n := fun i => ⟨k i - 1,by have := hk i; have := hz i; omega⟩
    have E (i) : k i = (b i).val+1 := by simp [b,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hz i))]
    simp_rw [E,sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero]
    exact congrFun H b

namespace Lattice

def binary (f : Fin (r+1) → Bool) : Fin (r+1) → ℝ := fun i => if f i then 1 else 0

def deterministic (w : Table (r+1) n) :=
  ∀ (f : Fin (r+1) → Bool) (y : Fin n → Bool), ∑ x with f ∘ x = y, w x = 0

theorem deterministic_iff (w : ZeroLineSum (r+1) n) :
    deterministic w.val ↔ ∀ f, U 1 (binary f) w = 0 := by
  have E (f : Fin (r+1) → Bool) (y : Fin 1 → Fin n → Bool) :
      tensor 1 (binary f) w.val y = ↑(∑ x with f ∘ x = y 0, w.val x) := by
    unfold tensor
    rw [Int.cast_sum,sum_filter]
    apply sum_congr rfl
    intro x _
    have A (i) : (if y 0 i then binary f (x i) else 1 - binary f (x i)) =
        if (f ∘ x) i = y 0 i then (1 : ℝ) else 0 := by
      simp only [binary,comp_apply]
      by_cases h : f (x i) = true <;> cases y 0 i <;> simp_all
    simp [output,A,Fintype.prod_ite_zero,← funext_iff,Function.comp_def]
  simp_rw [← tensor_iff_U]
  constructor
  · intro H f
    funext y
    rw [E,H f,Int.cast_zero]; rfl
  · intro H f y
    have A := E f (fun _ => y)
    rw [H] at A
    exact Int.cast_injective (α := ℝ) (A.symm.trans Int.cast_zero.symm)

theorem deterministic_L (w : ZeroLineSum (r+1) n) :
    deterministic w.val ↔ reduce w ∈ L r n := by
  rw [deterministic_iff]
  have E (f : Fin (r+1) → Bool) (s : Finset (Fin r)) (z : ℝ)
      (hf : ∀ a : Fin r, binary f a.succ - binary f 0 = if a ∈ s then z else 0)
      (b : Word 1 n) :
      U 1 (binary f) w b = (test s (reduce w) : ℝ) * z^n := by
    unfold U moment test
    rw [Int.cast_sum,sum_mul,sum_filter]
    apply sum_congr rfl
    intro u _
    have H (i) : (b i).val = 0 := by simp
    simp only [H,zero_add,pow_one,hf,Fintype.prod_ite_zero,prod_const,card_univ,
      Fintype.card_fin,mul_ite,mul_zero]
    simp [letters,image_subset_iff]
  constructor
  · intro H s
    let f : Fin (r+1) → Bool := Fin.cases false (fun a => decide (a ∈ s))
    have A := E f s 1 (by intro a; simp [binary,f]) 0
    rw [H] at A
    simpa using A.symm
  · intro H f
    funext b
    let s := univ.filter (fun a : Fin r => f a.succ ≠ f 0)
    rw [E f s (if f 0 then -1 else 1) (by
      intro a
      simp only [binary,s,mem_filter,mem_univ,true_and]
      cases f 0 <;> cases f a.succ <;> norm_num),show test s (reduce w) = 0 from H s]
    simp
end Lattice
end
end Alpha5
