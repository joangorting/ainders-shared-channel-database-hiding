import Alpha5.Channels
import Alpha5.ContrastSpan

namespace Alpha5
open Function
noncomputable section
variable {r n m : ℕ}

theorem detection (hr : 2 ≤ r) (hn : 2 ≤ n) (w : ZeroLineSum (r+1) n) (hw : w ≠ 0) :
    ∃ d, 1 ≤ d ∧ d ≤ min n r ∧ ∃ p : Fin (r+1) → ℝ,
      (∀ i, 0 < p i ∧ p i < 1) ∧ tensor d p w.val ≠ 0 := by
  obtain ⟨d,hd,hm,p,hp,h⟩ := sharp_upper hr hn w hw
  exact ⟨d,hd,hm,p,hp,mt (tensor_iff_U w p d).mp h⟩

/-- One witness has both the prescribed moment order and sharp support.
The result holds for every admissible m, in particular min n r. -/
theorem witness (hm : 0 < m) (hr : m ≤ r) (hn : m ≤ n) :
    ∃ w : ZeroLineSum (r+1) n, w ≠ 0 ∧ w.val ∈ contrastSpan r n m ∧
      (supp w.val).card = (m+1).factorial * 2^(n-m) ∧
      (∀ d < m, ∀ p : Fin (r+1) → ℝ, tensor d p w.val = 0) ∧
      (∀ p : Fin (r+1) → ℝ, Injective (p ∘ Fin.castLE (Nat.succ_le_succ hr)) →
        tensor m p w.val ≠ 0) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨w_ext hm hr e,ext_nonzero hm hr e,?_,?_,?_,?_⟩
  · rw [← Z_eq_contrastSpan]
    exact ext_mem hm hr e
  · simpa using ext_card hm hr e
  · exact fun d hd p => (tensor_iff_U _ _ _).mpr (ext_low hm hr e p hd)
  · exact fun p hp => mt (tensor_iff_U _ _ _).mp (ext_high hm hr e p hp)

theorem sharpness (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ∃ w : ZeroLineSum (r+1) n, w ≠ 0 ∧ w.val ∈ Z (r+1) n (min n r) ∧
      (supp w.val).card = (min n r + 1).factorial * 2^(n-min n r) ∧
      (∀ d < min n r, ∀ p : Fin (r+1) → ℝ, U d p w = 0) ∧
      (∀ p : Fin (r+1) → ℝ, Injective (p ∘ Fin.castLE (Nat.succ_le_succ (min_le_right n r))) →
        U (min n r) p w ≠ 0) := by
  obtain ⟨w,hw,hz,hs,hl,hh⟩ := witness (by omega : 0 < min n r) (min_le_right _ _) (min_le_left _ _)
  rw [Z_eq_contrastSpan]
  exact ⟨w,hw,hz,hs,fun d hd p => (tensor_iff_U _ _ _).mp (hl d hd p),
    fun p hp => mt (tensor_iff_U _ _ _).mpr (hh p hp)⟩

theorem sharp_min_support (hm : 0 < m) (hr : m ≤ r) (hn : m ≤ n) :
    IsLeast {k : ℕ | ∃ w : Table (r+1) n, w ∈ contrastSpan r n m ∧ w ≠ 0 ∧
      (supp w).card = k} ((m+1).factorial * 2^(n-m)) := by
  obtain ⟨w,hw,hz,hs,_⟩ := witness hm hr hn
  refine ⟨⟨w.val,hz,fun h => hw (Subtype.ext h),hs⟩,?_⟩
  rintro k ⟨v,hv,ne,rfl⟩
  rw [← Z_eq_contrastSpan] at hv
  exact min_support hm hn hv ne

theorem fixed_channel :
    Injective Fixed.p ∧ (∀ i, 0 < Fixed.p i ∧ Fixed.p i < 1) ∧ Fixed.w ≠ 0 ∧
    tensor 1 Fixed.p Fixed.w.val = 0 ∧ tensor 2 Fixed.p Fixed.w.val = 0 ∧
    tensor 3 Fixed.p Fixed.w.val ≠ 0 := by
  obtain ⟨A,B,C⟩ := Fixed.counterexample
  simp only [tensor_iff_U]
  refine ⟨?_,?_,?_,A,B,mt (tensor_iff_U _ _ _).mp C⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fixed.p]
  · intro i
    fin_cases i <;> norm_num [Fixed.p]
  · intro H
    rw [H] at C
    exact C (by funext b; simp [U,moment,reduce])

end
end Alpha5
