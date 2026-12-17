import Alpha5.PaschObstruction
import Alpha5.Main
import Mathlib.Topology.Instances.Real.Lemmas

namespace Alpha5
open Finset Function Filter Topology
noncomputable section
variable {q n d : ℕ}

/-- Blindness to powers 0 through d-1, with no line constraints. -/
def powerBlind (d : ℕ) (w : Table q n) :=
  ∀ (p : Fin q → ℝ) (b : Word d n), contract w (fun i z => p z ^ (b i).val) = 0

theorem powerBlind_iff (hd : 0 < d) (w : Table q n) :
    powerBlind d w ↔ ∀ p, tensor (d-1) p w = 0 := by
  simp only [tensor_iff _ _ 0, sub_zero]
  constructor
  · intro H p k hk
    exact H p (fun i => ⟨k i,by have := hk i; omega⟩)
  · intro H p b
    exact H p (fun i => (b i).val) (fun i => by have := (b i).isLt; omega)

theorem powerBlind_mix {w : Table q n} (hw : powerBlind (d+1) w)
    (p : Fin q → ℝ) (b : Word d n) (a c : Fin n → ℝ) :
    contract w (fun i z => p z ^ (b i).val * a i + p z ^ d * c i) = 0 := by
  let F (j : Fin (d+1)) (z : Fin q) := p z ^ j.val
  let A (i : Fin n) (j : Fin (d+1)) :=
    (if j = (b i).castSucc then a i else 0) + (if j = Fin.last d then c i else 0)
  simpa [F,A,mul_add,sum_add_distrib] using contract_linear w F A (hw p)

theorem continuous_zero_off (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ t, t ≠ 0 → f t = 0) :
    f 0 = 0 := by
  have E : f =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => 0) :=
    eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht
  exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) (hf.tendsto 0))
    ((tendsto_congr' E).mpr tendsto_const_nhds)

/-- Move one letter to 1/t. The top power corrects every other slot at that
letter and tends to zero elsewhere. The continuous extension isolates a slice. -/
theorem blind_slice {w : Table q n} (hw : powerBlind (d+1) w)
    (i : Fin n) (a : Fin q) : powerBlind d (mask w i a) := by
  intro p b
  have hd : 0 < d := Nat.zero_lt_of_lt (b i).isLt
  let A (j : Fin n) : ℝ := if j = i then 0 else 1
  let C (t : ℝ) (j : Fin n) :=
    p a ^ (b j).val * t ^ d - A j * t ^ (d - (b j).val)
  let F (t : ℝ) (j : Fin n) (z : Fin q) :=
    if z = a then p a ^ (b j).val else p z ^ (b j).val * A j + p z ^ d * C t j
  have cont (j : Fin n) (z : Fin q) : Continuous (fun t => F t j z) := by
    by_cases h : z = a
    · simp [F,h,continuous_const]
    simp only [F,h,↓reduceIte,C]
    fun_prop
  have H : contract w (F 0) = 0 := by
    apply continuous_zero_off (fun t => contract w (F t))
    · exact continuous_finsetSum _ fun x _ =>
        continuous_const.mul (continuous_finsetProd _ fun j _ => cont j (x j))
    intro t ht
    let P (z : Fin q) := if z = a then t⁻¹ else p z
    have E : F t = fun j z => P z ^ (b j).val * A j + P z ^ d * C t j := by
      funext j z
      by_cases h : z = a
      · simp only [F,P,h,↓reduceIte,C,pow_sub₀ t ht (b j).isLt.le,inv_pow]
        field_simp
        ring
      simp [F,P,h]
    rw [E]
    exact powerBlind_mix hw P b A (C t)
  rw [← H]
  apply sum_congr rfl
  intro x _
  have Z (j) : C 0 j = 0 := by
    simp [C,zero_pow hd.ne',zero_pow (Nat.sub_pos_of_lt (b j).isLt).ne']
  by_cases h : x i = a
  · simp only [mask,h,↓reduceIte]
    congr 1
    apply prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,h,F]
    simp [F,Z,A,hj]
    intro e; rw [e]
  · symm
    rw [prod_eq_zero (mem_univ i) (show F 0 i (x i) = 0 by simp [F,h,Z,A])]
    simp [mask,h]

theorem blind_large_axis (hd : 0 < d) {s : Finset (Fin n)} {w : Table q n}
    (hw : powerBlind d w) (hn : w ≠ 0)
    (hf : ∀ i ∉ s, (active w i).card ≤ 1) :
    ∃ i ∈ s, d < (active w i).card := by
  by_contra! h
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext hn)
  apply separate w x hx (fun _ y b => (y.val : ℝ)^ (b : Fin d).val) _ (funext (hw (fun y => (y.val : ℝ))))
  intro i
  let t := active w i
  have ht : t.card ≤ d := by
    by_cases hi : i ∈ s
    · exact h i hi
    · exact (hf i hi).trans hd
  have M (u) (hu : w u ≠ 0) : u i ∈ t :=
    mem_image_of_mem (fun z => z i) (show u ∈ supp w by simp [supp,hu])
  obtain ⟨a,ha⟩ := interpolate t (fun y => (y.val : ℝ))
    (fun _ _ _ _ e => Fin.ext (by dsimp at e; exact_mod_cast e)) (x i) (M x hx)
  let A (b : Fin d) := if hb : b.val < t.card then a ⟨b.val,hb⟩ else 0
  refine ⟨A, fun u hu => ?_⟩
  rw [← sum_subset (subset_univ (univ.image (Fin.castLE ht))), sum_image (Fin.castLE_injective ht).injOn]
  · simpa [A] using ha _ (M u hu)
  · intro j _ hj
    have H : ¬ j.val < t.card := fun h' => hj (mem_image.mpr ⟨⟨j.val,h'⟩,mem_univ _,rfl⟩)
    simp [A,H]

/-- With e extra free axes, line sums are needed only when e is positive. -/
theorem blind_face_bound (d e : ℕ) (hd : 0 < d) {s : Finset (Fin n)} (hs : d+e ≤ s.card)
    {w : Table q n} (hw : powerBlind d w) (hn : w ≠ 0)
    (hf : ∀ i ∉ s, (active w i).card ≤ 1)
    (hl : 0 < e → ∀ i ∈ s, ∀ x, ∑ a, w (update x i a) = 0) :
    (d+1).factorial * 2^e ≤ (supp w).card := by
  induction d generalizing s w with
  | zero => omega
  | succ d ih =>
    obtain ⟨i,hi,hc⟩ := blind_large_axis hd hw hn hf
    by_cases hz : d = 0
    · subst d
      by_cases he : e = 0
      · subst e
        have h : (active w i).card ≤ (supp w).card := card_image_le
        simpa using (show 2 ≤ (supp w).card by omega)
      have hm : w ∈ faceSpan q 1 s := Submodule.subset_span
        ⟨hl (by omega), {i}, singleton_subset_iff.mpr hi, by simp, by simp [skew]⟩
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show e ≤ s.card-1 by omega))) (face_bound _ rfl hd (by omega) hm hn hf)
    let B := (d+1).factorial * 2^e
    have H (a) (ha : a ∈ active w i) : B ≤ ((supp w).filter fun x => x i = a).card := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have E : supp (mask w i (x i)) = (supp w).filter fun y => y i = x i := by
        ext u
        simp [supp,mask,and_comm]
      rw [← E]
      apply ih (by omega) (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
        (blind_slice hw i (x i))
      · intro he
        have := congrFun he x
        simp [mask, (mem_filter.mp hx).2] at this
      · intro j hj
        unfold active
        rw [E]
        by_cases he : j = i
        · subst j
          apply card_le_one.mpr
          intro a ha b hb
          obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
          exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
        exact (card_le_card (image_mono _ (filter_subset _ _))).trans
          (hf j fun hj' => hj (mem_erase.mpr ⟨he,hj'⟩))
      · intro he j hj y
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        simp only [mask, update_of_ne ne.symm]
        split <;> simp [hl he j hj]
    calc
      _ = (d+2) * B := by rw [Nat.factorial_succ,mul_assoc]
      _ ≤ (active w i).card * B := Nat.mul_le_mul_right _ hc
      _ = ∑ _a ∈ active w i, B := by simp
      _ ≤ _ := sum_le_sum H
      _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
        exact fun x hx => mem_image_of_mem (fun z => z i) hx

theorem unconditional_support (hd : 0 < d) (hn : d ≤ n) {w : Table q n}
    (hl : w ∈ ZeroLineSum q n) (hw : ∀ p, tensor (d-1) p w = 0) (hne : w ≠ 0) :
    (d+1).factorial * 2^(n-d) ≤ (supp w).card :=
  blind_face_bound d (n-d) hd (s := univ) (by simp; omega)
    ((powerBlind_iff hd _).mpr hw) hne (by simp) (fun _ i _ x => hl x i)

theorem unconditional_factorial (hd : 0 < d) (hn : d ≤ n) {w : Table q n}
    (hw : ∀ p, tensor (d-1) p w = 0) (hne : w ≠ 0) :
    (d+1).factorial ≤ (supp w).card := by
  simpa using blind_face_bound d 0 hd (s := univ) (by simpa)
    ((powerBlind_iff hd _).mpr hw) hne (by simp) (by simp)

/-- The alternating witness attains the minimum over the whole blind lattice. -/
theorem sharp_unconditional_support (hd : 0 < d) (hq : d ≤ q) (hn : d ≤ n) :
    IsLeast {k : ℕ | ∃ w : ZeroLineSum (q+1) n, w ≠ 0 ∧
      (∀ p, tensor (d-1) p w.val = 0) ∧ (supp w.val).card = k}
      ((d+1).factorial * 2^(n-d)) := by
  obtain ⟨w,hw,_,hs,hb,_⟩ := witness hd hq hn
  refine ⟨⟨w,hw,hb (d-1) (by omega),hs⟩,?_⟩
  rintro k ⟨v,hv,blind,rfl⟩
  exact unconditional_support hd hn v.property blind (fun h => hv (Subtype.ext h))

end
end Alpha5
