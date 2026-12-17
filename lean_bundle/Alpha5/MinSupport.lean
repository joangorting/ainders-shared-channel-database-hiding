import Alpha5.DegreeBound
import Mathlib.Data.Fintype.CardEmbedding
namespace Alpha5
open Finset Function Equiv Matrix
noncomputable section
variable {q n d r m e : ℕ}

def supp (w : Table q n) := univ.filter fun x => w x ≠ 0

def skew (t : Finset (Fin n)) (w : Table q n) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ x, w (x ∘ swap i j) = - w x

/-- On a face, only the free axes s retain their line constraints. -/
def faceSpan (q d : ℕ) (s : Finset (Fin n)) : Submodule ℤ (Table q n) :=
  Submodule.span ℤ {w | (∀ i ∈ s, ∀ x, ∑ a, w (update x i a) = 0) ∧
    ∃ t ⊆ s, d ≤ t.card ∧ skew t w}

def Z (q n d : ℕ) := faceSpan q d (univ : Finset (Fin n))

def mask (w : Table q n) (i : Fin n) (a : Fin q) : Table q n :=
  fun x => if x i = a then w x else 0

theorem mask_mem {s : Finset (Fin n)} {w : Table q n} (hw : w ∈ faceSpan q d s)
    (i : Fin n) (a : Fin q) (hk : k ≤ d - 1 ∨ k = 1 ∧ 1 < s.card) (hi : i ∈ s) :
    mask w i a ∈ faceSpan q k (s.erase i) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨hl,t,ht,hc,hs⟩ := hw
    apply Submodule.subset_span
    constructor
    · intro j hj x
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      simp only [mask, update_of_ne ne.symm]
      split <;> simp [hl j hj]
    · rcases hk with hk | ⟨rfl,hk⟩
      · refine ⟨t.erase i, erase_subset_erase _ ht, ?_, ?_⟩
        · by_cases hi : i ∈ t
          · rw [card_erase_of_mem hi]; omega
          rw [erase_eq_of_notMem hi]
          omega
        · intro j hj l hl ne x
          obtain ⟨ji,hj⟩ := mem_erase.mp hj
          obtain ⟨li,hl⟩ := mem_erase.mp hl
          simp [mask, swap_apply_of_ne_of_ne ji.symm li.symm, hs j hj l hl ne x]
          split <;> simp
      · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.erase i).card by rw [card_erase_of_mem hi]; omega)
        exact ⟨{j}, singleton_subset_iff.mpr hj, by simp, by simp [skew]⟩
  | zero => rw [show mask (0 : Table q n) i a = 0 by funext u; simp [mask]]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show mask (x+y) i a = mask x i a + mask y i a by funext u; simp [mask]; split <;> simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show mask (c • x) i a = c • mask x i a by funext u; simp [mask]]
    exact Submodule.smul_mem _ _ hx

theorem line_cancel (w : Table q n) (i : Fin n)
    (hl : ∀ x, ∑ a, w (update x i a) = 0) (f : Word q n → ℝ)
    (hf : ∀ x a, f (update x i a) = f x) : ∑ x, (w x : ℝ) * f x = 0 := by
  classical
  by_cases h : Nonempty (Fin q)
  · let g (x : Word q n × Fin q) := (update x.1 i x.2, x.1 i)
    let E : Perm (Word q n × Fin q) := ⟨g,g,by intro x; simp [g],by intro x; simp [g]⟩
    have H := Equiv.sum_comp E (fun z => (w z.1 : ℝ) * f z.1)
    simp only [E, g, Equiv.coe_fn_mk, Fintype.sum_prod_type, hf, ← sum_mul, ← Int.cast_sum, hl,
      Int.cast_zero, zero_mul, sum_const_zero, sum_const, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum, card_univ] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (by exact_mod_cast Fintype.card_pos.ne')
  · exact sum_eq_zero fun x _ => (h ⟨x i⟩).elim

theorem face_cancel (hd : 0 < d) {s : Finset (Fin n)} {w : Table q n} (hw : w ∈ faceSpan q d s)
    (b : Word d n) :
    ∑ x, (w x : ℝ) * ∏ i, (↑(x i).val : ℝ) ^ (b i).val = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨hl,t,ht,hc,hs⟩ := hw
    by_cases hz : ∃ i ∈ t, (b i).val = 0
    · obtain ⟨i,hi,he⟩ := hz
      apply line_cancel w i (hl i (ht hi))
      intro x a
      apply prod_congr rfl
      intro j _
      by_cases h : j = i
      · simp [h,he]
      rw [update_of_ne h]
    push Not at hz
    obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := t) (t := univ.erase (⟨0,hd⟩ : Fin d)) (f := b)
      (by simp; omega) (by intro i hi; simp; exact fun h => hz i hi (by rw [h]))
    let E := (swap i j).arrowCongr (Equiv.refl (Fin q))
    let f (x : Word q n) := (w x : ℝ) * ∏ l, (↑(x l).val : ℝ) ^ (b l).val
    have A (x) : f (E x) = - f x := by
      change ((w (x ∘ swap i j) : ℤ) : ℝ) * (∏ l, (↑(x (swap i j l)).val : ℝ) ^ (b l).val) = _
      unfold f
      rw [hs i hi j hj ne, Int.cast_neg, neg_mul, ← Equiv.prod_comp (swap i j)
        (fun l => (↑(x l).val : ℝ) ^ (b l).val)]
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

def active (w : Table q n) (i : Fin n) := (supp w).image (fun x => x i)

theorem large_axis (hd : 0 < d) {s : Finset (Fin n)} {w : Table q n}
    (hw : w ∈ faceSpan q d s) (hn : w ≠ 0)
    (hf : ∀ i ∉ s, (active w i).card ≤ 1) :
    ∃ i ∈ s, d < (active w i).card := by
  by_contra! h
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext hn)
  apply separate w x hx (fun _ y b => (y.val : ℝ)^ (b : Fin d).val) _ (funext (face_cancel hd hw))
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

theorem face_bound (l : ℕ) {s : Finset (Fin n)} (hs : s.card = l)
    (hd : 0 < d) (dl : d ≤ l) {w : Table q n} (hw : w ∈ faceSpan q d s) (hn : w ≠ 0)
    (hf : ∀ i ∉ s, (active w i).card ≤ 1) :
    (d+1).factorial * 2^(l-d) ≤ (supp w).card := by
  induction l generalizing s d w with
  | zero => omega
  | succ l ih =>
    obtain ⟨i,hi,hc⟩ := large_axis hd hw hn hf
    let k := max 1 (d-1)
    let B := if l = 0 then 1 else (k+1).factorial * 2^(l-k)
    have H (a) (ha : a ∈ active w i) : B ≤ ((supp w).filter fun x => x i = a).card := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      by_cases hl : l = 0
      · simp only [B,hl,↓reduceIte]
        exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      have E : supp (mask w i (x i)) = (supp w).filter fun y => y i = x i := by
        ext u
        simp [supp,mask,and_comm]
      rw [← E]
      simp only [B,hl,↓reduceIte]
      apply ih (by rw [card_erase_of_mem hi,hs]; omega) (by unfold k; omega)
        (by unfold k; omega) (mask_mem hw i _ (by unfold k; omega) hi)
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
    calc
      _ = (d+1) * B := by
        by_cases hl : l = 0
        · have : d = 1 := by omega
          simp [this,B,hl]
        by_cases hd' : d = 1
        · simp [hd',B,k,hl,show l+1-1 = l from rfl]
          rw [show l = l-1+1 from by omega] -- normalize powers
          simp [pow_succ]
          ring
        have K : k+1 = d := by unfold k; omega
        simp only [B,hl,↓reduceIte,K,show l+1-d = l-k by omega,Nat.factorial_succ,mul_assoc]
      _ ≤ (active w i).card * B := Nat.mul_le_mul_right _ hc
      _ = ∑ _a ∈ active w i, B := by simp
      _ ≤ _ := sum_le_sum H
      _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
        exact fun x hx => mem_image_of_mem (fun z => z i) hx

theorem min_support (hd : 0 < d) (hn : d ≤ n) {w : Table q n} (hw : w ∈ Z q n d)
    (hne : w ≠ 0) : (d+1).factorial * 2^(n-d) ≤ (supp w).card :=
  face_bound n (by simp) hd hn hw hne (by simp)

def heads (m e : ℕ) := univ.image (Fin.castAdd e : Fin m → _)

theorem disjoint_pos (a : Fin e) (i : Fin m) : Fin.natAdd m a ≠ Fin.castAdd e i := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

variable (hm : 0 < m) (h : m ≤ r) (e : ℕ)
theorem ext_det (x : Word (r+1) (m+e)) :
    (w_ext hm h e).val x =
    (-1 : ℤ)^(m+e) *
    (of fun j i : Fin m => contrast (Fin.castLE h j) (x (Fin.castAdd e i))).det *
    ∏ i : Fin e, contrast (firstLetter hm h) (x (Fin.natAdd m i)) := by
  rw [w_ext,expand_apply]
  simpa only [Int.cast_id,basisTable,pureTable] using ext_contract hm h e
    (fun i y => contrast y (x i))

theorem ext_skew : skew (heads m e) (w_ext hm h e).val := by
  intro i hi j hj ne x
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  have ij : i ≠ j := fun he => ne (by rw [he])
  let M := of fun k l : Fin m => contrast (Fin.castLE h k) (x (Fin.castAdd e l))
  rw [ext_det,ext_det]
  simp only [Function.comp_apply, ← (Fin.castAdd_injective m e).map_swap,
    swap_apply_of_ne_of_ne (disjoint_pos _ i) (disjoint_pos _ j)]
  have D := det_permute' (swap i j) M
  rw [Perm.sign_swap ij] at D
  change _ * (M.submatrix id (swap i j)).det * _ = _
  rw [D]
  simp [M]

theorem skew_mem {w : ZeroLineSum q (m+e)} (hs : skew (heads m e) w.val) :
    w.val ∈ Z q (m+e) m := by
  apply Submodule.subset_span
  exact ⟨fun i _ x => w.property x i, heads m e, subset_univ _, by
    simp [heads, card_image_of_injective _ (Fin.castAdd_injective m e)],hs⟩

theorem ext_mem : (w_ext hm h e).val ∈ Z (r+1) (m+e) m := skew_mem e (ext_skew hm h e)

def legal (m e : ℕ) (x : Word q (m+e)) : Prop :=
  Injective (x ∘ Fin.castAdd e : Fin m → _) ∧
  (∀ i : Fin m, (x (Fin.castAdd e i)).val < m+1) ∧
  (∀ i : Fin e, (x (Fin.natAdd m i)).val < 2)

theorem ext_legal {x : Word (r+1) (m+e)} (hx : (w_ext hm h e).val x ≠ 0) : legal m e x := by
  refine ⟨?_,?_,?_⟩
  · intro i j he
    by_contra ne
    have H := ext_skew hm h e _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ j)) ((Fin.castAdd_injective m e).ne ne) x
    rw [show x ∘ swap (Fin.castAdd e i) (Fin.castAdd e j) = x from
      funext (apply_swap_eq_self (show x (Fin.castAdd e i) = x (Fin.castAdd e j) from he))] at H
    omega
  · intro i
    by_contra! hi
    apply hx
    rw [ext_det,det_apply']
    have A (σ : Perm (Fin m)) : contrast (Fin.castLE h (σ i)) (x (Fin.castAdd e i)) = 0 := by
      unfold contrast
      split_ifs <;> first | rfl | (simp_all only [Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castLE]; omega)
    rw [sum_eq_zero (fun σ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (A σ)))]
    ring
  · intro i
    by_contra! hi
    apply hx
    rw [ext_det,prod_eq_zero (mem_univ i),mul_zero]
    unfold contrast firstLetter
    split_ifs <;> first | rfl | (simp_all only [Fin.ext_iff, Fin.val_zero, Fin.val_succ]; omega)

def allowed (q m e : ℕ) : Finset (Word q (m+e)) := by
  classical
  exact univ.filter (legal m e)

@[simp] theorem mem_allowed (x : Word q (m+e)) : x ∈ allowed q m e ↔ legal m e x := by
  classical
  simp [allowed]

theorem count_allowed : (allowed q m e).card ≤ (m+1).factorial * 2^e := by
  let f (z : ↥(allowed q m e)) : (Fin m ↪ Fin (m+1)) × Word 2 e :=
    (⟨fun i => ⟨_, ((mem_allowed e _).mp z.property).2.1 i⟩,
      fun i j he => ((mem_allowed e _).mp z.property).1 (Fin.ext (congrArg (@Fin.val (m+1)) he))⟩,
      fun i => ⟨_, ((mem_allowed e _).mp z.property).2.2 i⟩)
  have I : Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    cases j using Fin.addCases with
    | left i => exact Fin.ext (congrArg (fun z => (z.1 i).val) he)
    | right i => exact Fin.ext (congrArg (fun z => (z.2 i).val) he)
  simpa [Fintype.card_embedding_eq, Word, Fintype.card_fun,
    Nat.descFactorial_eq_div (Nat.le_succ m)] using Fintype.card_le_of_injective f I

theorem ext_support : supp (w_ext hm h e).val = allowed (r+1) m e := by
  apply eq_of_subset_of_card_le
  · intro x hx
    exact (mem_allowed e _).mpr (ext_legal hm h e (mem_filter.mp hx).2)
  · apply (count_allowed e).trans
    simpa using min_support hm (Nat.le_add_right m e) (ext_mem hm h e)
      (fun he => ext_nonzero hm h e (Subtype.ext he))

theorem ext_card : (supp (w_ext hm h e).val).card = (m+1).factorial * 2^e := by
  apply le_antisymm
  · rw [ext_support]
    exact count_allowed e
  simpa using min_support hm (Nat.le_add_right m e) (ext_mem hm h e)
    (fun he => ext_nonzero hm h e (Subtype.ext he))
end
end Alpha5
