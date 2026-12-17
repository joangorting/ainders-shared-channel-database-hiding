import Mathlib.Tactic.IntervalCases
import Alpha5.Channels
import Alpha5.ContrastSpan

namespace Alpha5
open Finset Function Equiv
noncomputable section
variable {q n : ℕ}

/-- Prepend an oriented edge to a table. -/
def liftEdge (a b : Fin q) (w : Table q n) : Table q (n+1) :=
  fun x => ((if x 0 = a then 1 else 0) - (if x 0 = b then 1 else 0)) * w (Fin.tail x)

theorem liftEdge_zero (a b : Fin q) {w : Table q n} (hw : w ∈ ZeroLineSum q n) :
    liftEdge a b w ∈ ZeroLineSum q (n+1) := by
  intro x i
  cases i using Fin.cases with
  | zero => simp [liftEdge, ← sum_mul, sum_sub_distrib]
  | succ i =>
    simp [liftEdge, update_of_ne (Fin.succ_ne_zero i).symm, ← mul_sum, hw (Fin.tail x) i]

theorem contract_edge (a b : Fin q) (w : Table q n) (f : Fin (n+1) → Fin q → ℝ) :
    contract (liftEdge a b w) f = (f 0 a - f 0 b) * contract w (Fin.tail f) := by
  unfold contract
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin q)), Fintype.sum_prod_type, sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  simp [Fin.consEquiv, liftEdge, Fin.prod_univ_succ, Fin.tail, sub_mul, sum_sub_distrib]
  ring

theorem contract_sub (w v : Table q n) (f : Fin n → Fin q → ℝ) :
    contract (w-v) f = contract w f - contract v f := by
  simp [contract, sub_mul, sum_sub_distrib]

abbrev Triple := Fin 6 × Fin 6 × Fin 6

def block (t : Triple) (w : Table 6 n) : Table 6 (n+2) :=
  liftEdge t.2.1 t.1 (liftEdge t.2.2 t.1 w) -
  liftEdge t.2.2 t.1 (liftEdge t.2.1 t.1 w)

theorem block_zero (t : Triple) {w : Table 6 n} (hw : w ∈ ZeroLineSum 6 n) :
    block t w ∈ ZeroLineSum 6 (n+2) :=
  Submodule.sub_mem _ (liftEdge_zero _ _ (liftEdge_zero _ _ hw))
    (liftEdge_zero _ _ (liftEdge_zero _ _ hw))

/-- Determinant with first row all ones, expanded by column subtraction. -/
def area (t : Triple) (f g : Fin 6 → ℝ) :=
  (f t.2.1 - f t.1) * (g t.2.2 - g t.1) - (f t.2.2 - f t.1) * (g t.2.1 - g t.1)

theorem contract_block (t : Triple) (w : Table 6 n) (f : Fin (n+2) → Fin 6 → ℝ) :
    contract (block t w) f = area t (f 0) (Fin.tail f 0) * contract w (Fin.tail (Fin.tail f)) := by
  simp only [block, contract_sub, contract_edge, area]
  ring

abbrev Trade := Triple × Triple × Triple × Triple
def PASCH1 : Trade := ((0,1,2),(0,3,4),(1,3,5),(2,4,5))
def PASCH2 : Trade := ((0,1,3),(0,2,4),(1,2,5),(3,4,5))
def unitTable : Table 6 0 := fun _ => 1
def blockProduct (s : Trade) : Table 6 8 :=
  block s.1 (block s.2.1 (block s.2.2.1 (block s.2.2.2 unitTable)))
def w_pasch := blockProduct PASCH1 - blockProduct PASCH2

theorem blockProduct_zero (s : Trade) : blockProduct s ∈ ZeroLineSum 6 8 :=
  block_zero _ (block_zero _ (block_zero _ (block_zero _ (show unitTable ∈ ZeroLineSum 6 0
    from fun _ i => Fin.elim0 i))))

theorem w_pasch_zeroLineSum : w_pasch ∈ ZeroLineSum 6 8 :=
  Submodule.sub_mem _ (blockProduct_zero _) (blockProduct_zero _)

theorem contract_blocks (s : Trade) (f : Fin 8 → Fin 6 → ℝ) :
    contract (blockProduct s) f = area s.1 (f 0) (f 1) * (area s.2.1 (f 2) (f 3) *
      (area s.2.2.1 (f 4) (f 5) * area s.2.2.2 (f 6) (f 7))) := by
  have E (g : Fin 0 → Fin 6 → ℝ) : contract unitTable g = 1 := by simp [contract, unitTable]
  simp only [blockProduct, contract_block, E, mul_one]
  rfl

def vand (t : Triple) (p : Fin 6 → ℝ) :=
  (p t.2.1 - p t.1) * (p t.2.2 - p t.1) * (p t.2.2 - p t.2.1)

theorem area_power (t : Triple) (p : Fin 6 → ℝ) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    area t (fun z => p z ^ i) (fun z => p z ^ j) =
      area (0,1,2) (fun z => (z.val : ℝ) ^ i) (fun z => (z.val : ℝ) ^ j) / 2 * vand t p := by
  interval_cases i <;> interval_cases j <;> norm_num [area, vand] <;> ring

theorem pasch_pairs (p : Fin 6 → ℝ) :
    vand PASCH1.1 p * vand PASCH1.2.1 p * vand PASCH1.2.2.1 p * vand PASCH1.2.2.2 p =
    vand PASCH2.1 p * vand PASCH2.2.1 p * vand PASCH2.2.2.1 p * vand PASCH2.2.2.2 p := by
  unfold PASCH1 PASCH2 vand
  dsimp only
  ac_rfl

theorem tensor_pasch (p : Fin 6 → ℝ) : tensor 2 p w_pasch = 0 := by
  apply (tensor_iff _ _ 0 _).mpr
  intro k hk
  let c (i j : Fin 8) := area (0,1,2) (fun z => (z.val : ℝ) ^ k i)
    (fun z => (z.val : ℝ) ^ k j) / 2
  have E (s : Trade) : contract (blockProduct s) (fun i z => (p z - 0)^k i) =
      c 0 1 * c 2 3 * c 4 5 * c 6 7 *
      (vand s.1 p * vand s.2.1 p * vand s.2.2.1 p * vand s.2.2.2 p) := by
    simp only [contract_blocks, sub_zero, area_power _ p _ _ (hk _) (hk _), c]
    ac_rfl
  rw [w_pasch, contract_sub, E, E, pasch_pairs, sub_self]

theorem U_pasch (p : Fin 6 → ℝ) : U 2 p ⟨w_pasch,w_pasch_zeroLineSum⟩ = 0 :=
  (tensor_iff_U _ _ _).mp (tensor_pasch p)

theorem contract_linear {ι : Type} [Fintype ι] (w : Table q n)
    (F : ι → Fin q → ℝ) (a : Fin n → ι → ℝ)
    (h : ∀ b : Fin n → ι, contract w (fun i => F (b i)) = 0) :
    contract w (fun i z => ∑ j, F j z * a i j) = 0 := by
  classical
  unfold contract at *
  simp_rw [Fintype.prod_sum, prod_mul_distrib, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h, zero_mul, sum_const_zero]

theorem Z_three_contract {w : Table q n} (hw : w ∈ Z q n 3)
    (F : Fin 3 → Fin q → ℝ) (hF : F 0 = fun _ => 1) (b : Word 3 n) :
    contract w (fun i => F (b i)) = 0 := by
  unfold Z faceSpan at hw
  unfold contract
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨hl,t,ht,hc,hs⟩ := hw
    by_cases hz : ∃ i ∈ t, b i = 0
    · obtain ⟨i,hi,he⟩ := hz
      apply line_cancel w i (hl i (ht hi))
      intro x a
      apply prod_congr rfl
      intro j _
      by_cases h : j = i
      · simp [h,he,hF]
      rw [update_of_ne h]
    push Not at hz
    obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := t) (t := univ.erase (0 : Fin 3)) (f := b)
      (by simp; omega) (by intro i hi; simp [hz i hi])
    let E := (swap i j).arrowCongr (Equiv.refl (Fin q))
    let f (x : Word q n) := (w x : ℝ) * ∏ l, F (b l) (x l)
    have A (x) : f (E x) = - f x := by
      change ((w (x ∘ swap i j) : ℤ) : ℝ) * (∏ l, F (b l) (x (swap i j l))) = _
      unfold f
      rw [hs i hi j hj ne, Int.cast_neg, neg_mul, ← Equiv.prod_comp (swap i j)
        (fun l => F (b l) (x l))]
      congr 2
      apply prod_congr rfl
      intro l _
      by_cases h : l = i
      · simp [h,eq]
      by_cases h' : l = j
      · simp [h',eq]
      rw [swap_apply_of_ne_of_ne h h']
    have H := Equiv.sum_comp E f
    simp_rw [A, sum_neg_distrib] at H
    change ∑ x, f x = 0
    linarith
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, sum_add_distrib, hx, hy]
  | smul c x _ hx => simp [mul_assoc, ← mul_sum, hx]

theorem Z_three_affine {w : Table q n} (hw : w ∈ Z q n 3)
    (X Y : Fin q → ℝ) (a : Fin n → Fin 3 → ℝ) :
    contract w (fun i z => a i 0 + X z * a i 1 + Y z * a i 2) = 0 := by
  let F : Fin 3 → Fin q → ℝ := ![fun _ => 1, X, Y]
  simpa [Fin.sum_univ_succ,F,add_assoc] using
    contract_linear w F a (Z_three_contract hw F rfl)

def planar : Fin 3 → Fin 6 → ℝ := ![fun _ => 1, ![0,1,0,1,2,3], ![0,0,1,1,5,1]]
def planarSlots : Word 3 8 := ![1,2,1,2,1,2,1,2]

theorem pasch_value : contract w_pasch (fun i => planar (planarSlots i)) = 120 := by
  rw [w_pasch, contract_sub, contract_blocks, contract_blocks]
  norm_num [area, PASCH1, PASCH2, planar, planarSlots, Matrix.cons_val]

theorem pasch_not_Z : w_pasch ∉ Z 6 8 3 := by
  intro h
  have H := Z_three_contract h planar rfl planarSlots
  rw [pasch_value] at H
  norm_num at H

theorem pasch_not_contrastSpan : w_pasch ∉ contrastSpan 5 8 3 := by
  rw [← Z_eq_contrastSpan]
  exact pasch_not_Z

theorem pasch_ne_zero : w_pasch ≠ 0 :=
  fun h => pasch_not_Z (h.symm ▸ (Z 6 8 3).zero_mem)

theorem pasch_obstruction :
    {w : Table 6 8 | w ∈ ZeroLineSum 6 8 ∧ ∀ p, tensor 2 p w = 0} ≠ ↑(Z 6 8 3) := by
  intro h
  apply pasch_not_Z
  change w_pasch ∈ (Z 6 8 3 : Set (Table 6 8))
  rw [← h]
  exact ⟨w_pasch_zeroLineSum,tensor_pasch⟩

end
end Alpha5
