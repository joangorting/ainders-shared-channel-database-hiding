import Alpha5.Basic
import Mathlib.Analysis.Complex.Trigonometric

namespace Alpha5
noncomputable section
variable {q : ℕ} {ε : ℝ}

def BinaryLDP (ε : ℝ) (p : Fin q → ℝ) : Prop :=
  (∀ i, 0 < p i ∧ p i < 1) ∧
  (∀ i j, p i ≤ Real.exp ε * p j) ∧
  (∀ i j, 1 - p i ≤ Real.exp ε * (1 - p j))

theorem tanh_half_exp (ε : ℝ) :
    Real.tanh (ε / 2) = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have h : Real.exp ε = Real.exp (ε/2) * Real.exp (ε/2) := by
    rw [← Real.exp_add,add_halves]
  rw [h]
  have hp := Real.exp_pos (ε/2)
  field_simp

/-- Adding the two privacy inequalities with opposite orientations bounds the width. -/
theorem binary_ldp_width {p : Fin q → ℝ} (h : BinaryLDP ε p) (i j : Fin q) :
    |p i - p j| ≤ Real.tanh (ε / 2) := by
  rw [tanh_half_exp, abs_le]
  have hp : 0 < Real.exp ε + 1 := by positivity
  have H (a b : Fin q) : p a - p b ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := by
    rw [le_div_iff₀ hp]
    linarith only [h.2.1 a b, h.2.2 b a]
  exact ⟨by linarith only [H j i],H i j⟩

/-- Randomized response attains the bound on two letters. -/
theorem binary_ldp_sharp (hε : 0 < ε) :
    ∃ p : Fin 2 → ℝ, BinaryLDP ε p ∧ |p 0 - p 1| = Real.tanh (ε / 2) := by
  let E := Real.exp ε
  have hE : 1 < E := Real.one_lt_exp_iff.mpr hε
  have hp : 0 < E := by linarith
  let p : Fin 2 → ℝ := fun i => if i = 0 then E / (E+1) else 1 / (E+1)
  have D : 0 < E+1 := by linarith
  have H (i : Fin 2) : 1 / (E+1) ≤ p i ∧ p i ≤ E / (E+1) := by
    have le := div_le_div_of_nonneg_right hE.le D.le
    unfold p
    split
    · exact ⟨le,le_rfl⟩
    exact ⟨le_rfl,le⟩
  have A : 1 - E / (E+1) = 1 / (E+1) := by field_simp; ring
  have B : 1 - 1 / (E+1) = E / (E+1) := by linarith
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact ⟨lt_of_lt_of_le (by positivity) (H i).1,
      lt_of_le_of_lt (H i).2 ((div_lt_iff₀ D).mpr (by linarith))⟩
  · intro i j
    have h := mul_le_mul_of_nonneg_left (H j).1 hp.le
    rw [← mul_div_assoc,mul_one] at h
    exact (H i).2.trans h
  · intro i j
    have h := mul_le_mul_of_nonneg_left (show 1 / (E+1) ≤ 1 - p j by linarith [(H j).2]) hp.le
    rw [← mul_div_assoc,mul_one] at h
    exact le_trans (by linarith [(H i).1]) h
  · rw [tanh_half_exp]
    change |p 0 - p 1| = (E-1)/(E+1)
    simp only [p,one_ne_zero,↓reduceIte,← sub_div]
    exact abs_of_pos (div_pos (by linarith) D)

end
end Alpha5
