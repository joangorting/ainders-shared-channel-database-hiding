import Alpha5.UnconditionalSupport

/-!
# Rigidity at the unconditional support bound

* `Rigidity.shape_face` classifies the support on an arbitrary coordinate face.
* `support_rigidity` recovers the integer coefficient and the signed product.
* `Rigidity.template_minimal` proves that every such template attains the bound.
* `minimal_support_count` and `minimal_support_count_one` count distinct supports.
-/

namespace Alpha5
open Finset Function Equiv
noncomputable section
namespace Rigidity
variable {q n d e : ℕ} {w : Table q n} {s : Finset (Fin n)} {i j : Fin n} {a b : Fin q}

def Lines (s : Finset (Fin n)) (w : Table q n) :=
  ∀ i ∈ s, ∀ x, ∑ a, w (update x i a) = 0

def Fixed (s : Finset (Fin n)) (w : Table q n) :=
  ∀ i ∉ s, (active w i).card ≤ 1

theorem mem_active : a ∈ active w i ↔ ∃ x, w x ≠ 0 ∧ x i = a := by
  simp [active,supp]

theorem used {x} (hx : w x ≠ 0) (i) : x i ∈ active w i :=
  mem_active.mpr ⟨x,hx,rfl⟩

theorem masked {x} : mask w i a x ≠ 0 ↔ w x ≠ 0 ∧ x i = a := by
  simp [mask,and_comm]

theorem mask_lines (hl : Lines s w) (i) (a) : Lines (s.erase i) (mask w i a) := by
  intro j hj y
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  simp only [mask, update_of_ne ne.symm]
  split <;> simp [hl j hj]

theorem mask_sub : active (mask w i a) j ⊆ active w j := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_active.mp hz
  exact used (masked.mp hx).1 _

theorem mask_fixed (hf : Fixed s w) (i) (a) : Fixed (s.erase i) (mask w i a) := by
  intro j hj
  by_cases h : j = i
  · subst j
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_active.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_active.mp hv
    exact (masked.mp hx).2.trans (masked.mp hy).2.symm
  exact (card_le_card mask_sub).trans (hf j fun H => hj (mem_erase.mpr ⟨h,H⟩))

theorem mask_ne (ha : a ∈ active w i) : mask w i a ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := mem_active.mp ha
  exact fun h => masked.mpr ⟨hx,rfl⟩ (congrFun h x)

theorem other (hl : ∀ x, ∑ a, w (update x i a) = 0) {x} (hx : w x ≠ 0) :
    ∃ b, b ≠ x i ∧ w (update x i b) ≠ 0 := by
  by_contra! h
  have H := hl x
  rw [sum_eq_single (x i) (fun b _ hb => h b hb) (by simp),update_eq_self] at H
  contradiction

theorem two_le (hl : Lines s w) (hi : i ∈ s) (hn : w ≠ 0) : 2 ≤ (active w i).card := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext hn)
  obtain ⟨b,hb,h⟩ := other (hl i hi) hx
  exact one_lt_card.mpr ⟨_,used h i,_,used hx i,by simpa using hb⟩

theorem slice_count {B : ℕ} (hB : 0 < B) (hs : (supp w).card = d * B)
    (hi : d ≤ (active w i).card)
    (hb : ∀ a ∈ active w i, B ≤ (supp (mask w i a)).card) :
    (active w i).card = d ∧ ∀ a ∈ active w i, (supp (mask w i a)).card = B := by
  have E : ∑ a ∈ active w i, (supp (mask w i a)).card = d * B := by
    have H (a) : supp (mask w i a) = (supp w).filter fun x => x i = a := by
      ext; simp [supp,masked]
    simp_rw [H]
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem,hs]
    exact fun x hx => mem_image_of_mem (fun z => z i) hx
  have L := sum_le_sum hb
  rw [E,sum_const,smul_eq_mul] at L
  have C := le_antisymm (Nat.le_of_mul_le_mul_right L hB) hi
  refine ⟨C,fun a ha => le_antisymm (le_of_not_gt fun H => ?_) (hb a ha)⟩
  have T := sum_lt_sum hb ⟨a,ha,H⟩
  rw [E,sum_const,smul_eq_mul,C] at T
  exact lt_irrefl _ T

theorem one_blind (hl : Lines s w) (hs : s.Nonempty) : powerBlind 1 w := by
  obtain ⟨i,hi⟩ := hs
  intro p b
  simpa [contract,Fin.eq_zero] using line_cancel w i (hl i hi) (fun _ => 1) (by simp)

theorem cube (hs : s.card = 1+e) (hf : Fixed s w) (hl : Lines s w) (hn : w ≠ 0)
    (hc : (supp w).card = 2 * 2^e) (hi : i ∈ s) : (active w i).card = 2 := by
  refine (slice_count (by positivity) hc (two_le hl hi hn) ?_).1
  intro a ha
  have H := mask_ne ha
  cases e with
  | zero =>
    obtain ⟨x,hx⟩ := not_forall.mp (mt funext H)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  | succ e =>
    have S : (s.erase i).card = 1+e := by rw [card_erase_of_mem hi]; omega
    have L := mask_lines hl i a
    simpa [pow_succ,mul_comm] using blind_face_bound 1 e (by decide) S.ge
      (one_blind L (card_pos.mp (by omega))) H (mask_fixed hf i a) (fun _ => L)

/-- Slot functions available at a shared real labelling. -/
def Test (d : ℕ) (p f : Fin q → ℝ) :=
  ∃ A : Fin d → ℝ, ∀ z, f z = ∑ k, p z ^ k.val * A k

theorem poly_zero (hw : powerBlind d w) {p : Fin q → ℝ} {f : Fin n → Fin q → ℝ}
    (h : ∀ i, Test d p (f i)) : contract w f = 0 := by
  unfold Test at h
  choose A hA using h
  rw [show f = _ from funext fun i => funext (hA i)]
  exact contract_linear w (fun k : Fin d => fun z => p z ^ k.val) A (hw p)

theorem indicator {p : Fin q → ℝ} {t : Finset (Fin q)} (ht : t.card ≤ d)
    (hp : Set.InjOn p t) (ha : a ∈ t) :
    ∃ f, Test d p f ∧ ∀ z ∈ t, f z = if z = a then 1 else 0 := by
  obtain ⟨A,hA⟩ := interpolate t p hp a ha
  let B (k : Fin d) := if h : k.val < t.card then A ⟨k.val,h⟩ else 0
  refine ⟨_,⟨B,fun _ => rfl⟩,fun z hz => ?_⟩
  rw [← sum_subset (subset_univ (univ.image (Fin.castLE ht))), sum_image (Fin.castLE_injective ht).injOn]
  · simpa [B] using hA z hz
  · intro j _ hj
    have H : ¬ j.val < t.card := fun h => hj (mem_image.mpr ⟨⟨j.val,h⟩,mem_univ _,rfl⟩)
    simp [B,H]

theorem test_pow (p : Fin q → ℝ) (k : Fin d) : Test d p (fun z => p z ^ k.val) := by
  exact ⟨fun l => if l = k then 1 else 0,fun _ => by simp⟩

theorem test_scale {p f : Fin q → ℝ} (h : Test d p f) (c : ℝ) :
    Test d p (fun z => f z * c) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨fun k => A k * c,fun z => by simp [hA,sum_mul,mul_assoc]⟩

theorem test_sub {p f g : Fin q → ℝ} (h : Test d p f) (k : Test d p g) :
    Test d p (fun z => f z - g z) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  exact ⟨fun l => A l - B l,fun z => by simp [hA,hB,mul_sub,sum_sub_distrib]⟩

theorem test_update {p g : Fin q → ℝ} {f : Fin n → Fin q → ℝ}
    (hf : ∀ j, Test d p (f j)) (hg : Test d p g) (i) :
    ∀ j, Test d p (update f i g j) := by
  intro j
  by_cases h : j = i
  · simpa [h]
  rw [update_of_ne h]
  exact hf j

/-- The selected slice inherits a vanishing test when every other slice
is killed either in slot i or in another slot. -/
theorem isolate (hw : powerBlind d w) {p f : Fin q → ℝ} {g : Fin n → Fin q → ℝ}
    (hf : Test d p f) (hg : ∀ j, Test d p (g j)) (ha : f a = 1)
    (hz : ∀ x, w x ≠ 0 → x i ≠ a → f (x i) = 0 ∨ ∃ j ≠ i, g j (x j) = 0) :
    contract (mask w i a) g = 0 := by
  rw [← poly_zero hw (test_update hg (test_scale hf (g i a)) i),contract_update]
  apply sum_congr rfl
  intro x _
  by_cases h : w x = 0
  · simp [mask,h]
  by_cases e : x i = a
  · rw [← prod_erase_mul _ _ (mem_univ i)]
    simp [mask,e,ha,mul_assoc]
  rcases hz x h e with H|⟨j,hj,H⟩
  · simp [mask,e,H]
  rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) H]
  simp [mask,e]

/-- A two-letter axis can be fixed without lowering the blind degree.
Interpolate at distinct labels and then pass to coincident labels by continuity. -/
theorem peel (hd : 2 ≤ d) (hw : powerBlind d w) (hc : (active w i).card = 2)
    (ha : a ∈ active w i) : powerBlind d (mask w i a) := by
  intro p k
  have H (v : Fin q → ℝ) (hv : Set.InjOn v (active w i)) :
      contract (mask w i a) (fun j z => v z ^ (k j).val) = 0 := by
    obtain ⟨f,hf,E⟩ := indicator (hc.le.trans hd) hv ha
    refine isolate hw hf (fun j => test_pow v (k j)) (by simp [E _ ha]) ?_
    intro x hx ne
    exact .inl (by simp [E _ (used hx i),ne])
  by_cases hp : Set.InjOn p (active w i)
  · exact H p hp
  obtain ⟨u,v,ne,he⟩ := card_eq_two.mp hc
  have eq : p u = p v := by
    by_contra h
    apply hp
    rw [he]
    intro x hx y hy e
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> grind
  let P (t : ℝ) (z : Fin q) := p z + if z = u then t else 0
  have C : Continuous (fun t => contract (mask w i a) (fun j z => P t z ^ (k j).val)) := by
    apply continuous_finsetSum
    intro x _
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro j _
    apply Continuous.pow
    by_cases h : x j = u <;> simp only [P,h,↓reduceIte] <;> fun_prop
  have Z := continuous_zero_off _ C (by
    intro t ht
    apply H
    rw [he]
    intro x hx y hy e
    simp at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all [P,ne.symm])
  simpa [P] using Z

theorem detect {p : Fin q → ℝ} (hn : w ≠ 0)
    (hc : ∀ j, (active w j).card ≤ d) (hp : ∀ j, Set.InjOn p (active w j))
    (hz : ∀ g : Fin n → Fin q → ℝ, (∀ j, Test d p (g j)) → contract w g = 0) : False := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext hn)
  choose g hg E using fun j => indicator (hc j) (hp j) (used hx j)
  have Z := hz g hg
  unfold contract at Z
  rw [sum_eq_single x] at Z
  · simp [E _ _ (used hx _)] at Z
    exact hx Z
  · intro y _ hy
    by_cases h : w y = 0
    · simp [h]
    obtain ⟨j,hj⟩ := not_forall.mp (mt funext hy)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [E j _ (used h j),hj]))
  · simp

def label (z : Fin q) : ℝ := z.val

theorem label_inj : Injective (label (q := q)) := by
  intro x y h
  exact Fin.ext (by unfold label at h; exact_mod_cast h)

/-- Colliding two other active labels isolates a. Thus at least one
remaining slot must contain both letters. -/
theorem collision (hw : powerBlind d w) (hi : (active w i).card = d+1)
    (ha : a ∈ active w i) (hb : b ∈ active w i) {c : Fin q} (hc : c ∈ active w i)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hs : ∀ j, (active (mask w i a) j).card ≤ d) :
    ∃ j, b ∈ active (mask w i a) j ∧ c ∈ active (mask w i a) j := by
  by_contra! h
  let p := update label b (label c)
  have P (t : Finset (Fin q)) (ht : b ∉ t ∨ c ∉ t) : Set.InjOn p t := by
    intro x hx y hy e
    change x ∈ t at hx
    change y ∈ t at hy
    by_cases X : x = b <;> by_cases Y : y = b <;>
      simp [p,X,Y,label_inj.eq_iff] at e <;> grind
  obtain ⟨f,hf,E⟩ := indicator (show ((active w i).erase b).card ≤ d by
    rw [card_erase_of_mem hb,hi]; omega) (P _ (.inl (by simp))) (mem_erase.mpr ⟨ab,ha⟩)
  apply detect (mask_ne ha) hs (fun j => P _ (or_iff_not_imp_left.mpr fun H => h j (not_not.mp H)))
  intro g hg
  refine isolate hw hf hg (by simp [E _ (mem_erase.mpr ⟨ab,ha⟩)]) ?_
  intro x hx ne
  left
  by_cases X : x i = b
  · have F : f b = f c := by
      obtain ⟨A,H⟩ := hf
      rw [H,H]
      simp [p,bc.symm]
    rw [X,F,E _ (mem_erase.mpr ⟨bc.symm,hc⟩),ite_eq_right ac.symm]
  rw [E _ (mem_erase.mpr ⟨X,used hx i⟩),ite_eq_right ne]

def quad (p : Fin q → ℝ) (u v z : Fin q) := (p z - p u) * (p z - p v)

theorem quad_test (hd : 3 ≤ d) (p : Fin q → ℝ) (u v) : Test d p (quad p u v) := by
  convert test_sub (test_sub (test_pow p (⟨2,by omega⟩ : Fin d))
    (test_scale (test_pow p (⟨1,by omega⟩ : Fin d)) (p u + p v)))
    (test_scale (test_pow p (⟨0,by omega⟩ : Fin d)) (-(p u * p v))) using 1
  funext z
  dsimp [quad]
  ring

def pinpoint (x : Word q n) (k : Fin n) (z : Fin q) : ℝ := if z = x k then 1 else 0

theorem quad_zero (hd : 3 ≤ d) (hw : powerBlind d w) (hi : (active w i).card = d+1)
    (ha : a ∈ active w i) (hb : b ∈ active w i) (ab : a ≠ b)
    (hs : ∀ k, (active (mask w i a) k).card ≤ d)
    (ji : j ≠ i) {u v} (hpair : active (mask w i b) j = {u,v})
    {x} (hx : mask w i a x ≠ 0) {p : Fin q → ℝ} (hp : Injective p) :
    contract (mask w i a) (update (pinpoint x) j (quad p u v)) = 0 := by
  obtain ⟨f,hf,E⟩ := indicator (show ((active w i).erase b).card ≤ d by
    rw [card_erase_of_mem hb,hi]; omega) hp.injOn (mem_erase.mpr ⟨ab,ha⟩)
  choose g hg G using fun k => indicator (hs k) hp.injOn (used hx k)
  have Z : contract (mask w i a) (update g j (quad p u v)) = 0 := by
    refine isolate hw hf (test_update hg (quad_test hd p u v) j)
      (by simp [E _ (mem_erase.mpr ⟨ab,ha⟩)]) ?_
    intro y hy ne
    by_cases h : y i = b
    · right
      refine ⟨j,ji,?_⟩
      have M := used (masked.mpr ⟨hy,h⟩) j
      rw [hpair] at M
      simp at M
      rcases M with H|H <;> simp [H,quad]
    left
    rw [E _ (mem_erase.mpr ⟨h,used hy i⟩),ite_eq_right ne]
  rw [← Z,contract_update,contract_update]
  apply sum_congr rfl
  intro y _
  by_cases h : mask w i a y = 0
  · simp [h]
  congr 2
  exact prod_congr rfl fun k _ => (G k _ (used h k)).symm

theorem negative_label (a : Fin q) {t : ℝ} (ht : t < 0) : Injective (update label a t) := by
  intro x y he
  have P (z : Fin q) : 0 ≤ label z := Nat.cast_nonneg _
  by_cases X : x = a <;> by_cases Y : y = a <;>
    simp [X,Y,label_inj.eq_iff] at he ⊢
  · linarith [P y]
  · linarith [P x]
  exact he

/-- A binary axis of one slice is binary globally. Two different negative
labels at one cell separate its coefficient in a quadratic test. -/
theorem binary_global (hd : 3 ≤ d) (hw : powerBlind d w) (hi : (active w i).card = d+1)
    (hb : b ∈ active w i) (hs : ∀ a ∈ active w i, ∀ k, (active (mask w i a) k).card ≤ d)
    (ji : j ≠ i) (hc : (active (mask w i b) j).card = 2) : (active w j).card = 2 := by
  suffices active w j ⊆ active (mask w i b) j by rw [Subset.antisymm this mask_sub,hc]
  obtain ⟨u,v,_,hpair⟩ := card_eq_two.mp hc
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_active.mp hz
  by_contra h
  have ne : x i ≠ b := fun he => h (used (masked.mpr ⟨hx,he⟩) j)
  rw [hpair] at h
  simp at h
  have X : mask w i (x i) x ≠ 0 := masked.mpr ⟨hx,rfl⟩
  have Z := fun {p} (hp : Injective (p : Fin q → ℝ)) => quad_zero hd hw hi (used hx i) hb ne (hs _ (used hx i)) ji hpair X hp
  have E := (Z (negative_label (x j) (by norm_num : (-1 : ℝ) < 0))).trans
    (Z (negative_label (x j) (by norm_num : (-2 : ℝ) < 0))).symm
  rw [contract_update,contract_update,← sub_eq_zero,← sum_sub_distrib,sum_eq_single x] at E
  · simp only [pinpoint,↓reduceIte,prod_const_one,mul_one,quad,update_self,
      update_of_ne (Ne.symm h.1),update_of_ne (Ne.symm h.2),← mul_sub] at E
    have H := (mul_eq_zero.mp E).resolve_left (Int.cast_ne_zero.mpr X)
    have U : 0 ≤ label u := Nat.cast_nonneg _
    have V : 0 ≤ label v := Nat.cast_nonneg _
    nlinarith
  · intro y _ hy
    obtain ⟨k,hk⟩ := not_forall.mp (mt funext hy)
    by_cases K : k = j
    · subst k
      simp [quad,update_of_ne hk,update_of_ne (Ne.symm h.1),update_of_ne (Ne.symm h.2)]
    rw [prod_eq_zero (mem_erase.mpr ⟨K,mem_univ _⟩)
      (show pinpoint x k (y k) = 0 by simp [pinpoint,hk])]
    simp
  · simp

/-- Three binary boxes summing to zero can differ in at most one axis.
A letter occurring in one box but absent from another forces the third
box to cover both ends of each transverse line through that letter. -/
theorem three_boxes (hl : Lines s w) (hi : i ∈ s) (hc : (active w i).card = 3)
    (hbox : ∀ a ∈ active w i, ∀ j ∈ s.erase i, (active (mask w i a) j).card = 2)
    (hn : ∀ j ∈ s, (active w j).card ≠ 2) : (s.erase i).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  by_contra jk
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (active w i).card by omega)
  have D : ¬ active w j ⊆ active (mask w i b) j := by
    intro H
    exact hn j (mem_erase.mp hj).2 (by rw [Subset.antisymm H mask_sub,hbox b hb j hj])
  obtain ⟨z,hz,hz'⟩ := not_subset.mp D
  obtain ⟨x,hx,rfl⟩ := mem_active.mp hz
  have ab : x i ≠ b := fun he => hz' (used (masked.mpr ⟨hx,he⟩) j)
  obtain ⟨c,mc,ec⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x i,b}) (t := active w i) (by simp [hc,ab])
  have cover : active w i = {x i,b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,used hx i,hb,mc]
    simp at ec
    simp [hc,ab,Ne.symm ec.1,Ne.symm ec.2]
  have F (y : Word q n) (hy : w y ≠ 0) (yi : y i = x i) (yj : y j = x j) :
      y k ∈ active (mask w i c) k := by
    obtain ⟨t,nt,ht⟩ := other (hl i hi) hy
    have M := used ht i
    rw [update_self,cover] at M
    have tb : t ≠ b := by
      intro he
      apply hz'
      exact mem_active.mpr ⟨_,masked.mpr ⟨ht,by simp [he]⟩,
        by rw [update_of_ne (mem_erase.mp hj).1,yj]⟩
    simp [← yi,nt,tb] at M
    exact mem_active.mpr ⟨_,masked.mpr ⟨ht,by simp [M]⟩,update_of_ne (mem_erase.mp hk).1 _ _⟩
  obtain ⟨v,nv,hv⟩ := other (hl k (mem_erase.mp hk).2) hx
  have ik := (mem_erase.mp hk).1.symm
  have E : active (mask w i (x i)) k = active (mask w i c) k := by
    have T : ({v,x k} : Finset _).card = 2 := by simp [nv]
    have V := F _ hv (update_of_ne ik _ _) (update_of_ne jk _ _)
    rw [update_self] at V
    have U := used (masked.mpr ⟨hv,update_of_ne ik _ _⟩) k
    rw [update_self] at U
    have A := used ((masked (i := i)).mpr ⟨hx,rfl⟩) k
    have B := F _ hx rfl rfl
    exact (eq_of_subset_of_card_le (show {v,x k} ⊆ active (mask w i (x i)) k by
      simp [insert_subset_iff,U,A]) (by rw [T,hbox _ (used hx i) k hk])).symm.trans
      (eq_of_subset_of_card_le (by simp [insert_subset_iff,V,B]) (by rw [T,hbox _ mc k hk]))
  apply hn k (mem_erase.mp hk).2
  suffices active w k ⊆ active (mask w i c) k by rw [Subset.antisymm this mask_sub,hbox _ mc k hk]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_active.mp hz
  have G (u : Word q n) (hu : w u ≠ 0) (ne : u i ≠ b) : u k ∈ active (mask w i c) k := by
    have M := used hu i
    rw [cover] at M
    simp [ne] at M
    rcases M with m|m
    · rw [← E]; exact used (masked.mpr ⟨hu,m⟩) k
    exact used (masked.mpr ⟨hu,m⟩) k
  by_cases h : y i = b
  · obtain ⟨t,nt,ht⟩ := other (hl i hi) hy
    simpa [update_of_ne (mem_erase.mp hk).1] using G _ ht (by simpa [← h] using nt)
  exact G _ hy h

def Core (s : Finset (Fin n)) (I : Finset (Fin q)) (w : Table q n) :=
  ∀ x, w x ≠ 0 → (∀ j ∈ s, x j ∈ I) ∧ Set.InjOn x s

def Shape (d : ℕ) (s : Finset (Fin n)) (w : Table q n) :=
  ∃ J ⊆ s, J.card = d ∧ ∃ I : Finset (Fin q), I.card = d+1 ∧ Core J I w ∧
    ∀ j ∈ s, j ∉ J → (active w j).card = 2

theorem shape_cap (hd : 0 < d) (hf : Fixed s w) (H : Shape d s w) (j) :
    (active w j).card ≤ d+1 := by
  obtain ⟨J,_,_,I,hI,C,P⟩ := H
  by_cases hj : j ∈ s
  · by_cases h : j ∈ J
    · rw [← hI]
      apply card_le_card
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_active.mp hz
      exact (C x hx).1 j h
    rw [P j hj h]; omega
  exact (hf j hj).trans (by omega)

theorem shape_lift (hl : Lines s w) (hi : i ∈ s) (hc : (active w i).card = 2)
    (ha : a ∈ active w i) (H : Shape d (s.erase i) (mask w i a)) : Shape d s w := by
  obtain ⟨J,hJ,hcJ,I,hI,C,P⟩ := H
  have move (x) (hx : w x ≠ 0) : mask w i a (update x i a) ≠ 0 := by
    refine masked.mpr ⟨?_,update_self ..⟩
    by_cases h : x i = a
    · simpa [← h]
    obtain ⟨v,hv,V⟩ := other (hl i hi) hx
    have M := used V i
    rw [update_self] at M
    have E : ({x i,a} : Finset _) = active w i :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff,used hx i,ha]) (by simp [hc,h])
    rw [← E] at M
    simp [hv] at M
    rwa [M] at V
  refine ⟨J,hJ.trans (erase_subset ..),hcJ,I,hI,?_,?_⟩
  · intro x hx
    have M := C _ (move x hx)
    have E (k) (hk : k ∈ J) : update x i a k = x k := update_of_ne (mem_erase.mp (hJ hk)).1 _ _
    constructor
    · intro k hk; rw [← E k hk]; exact M.1 k hk
    intro k hk l hl eq
    exact M.2 hk hl (by rw [E k hk,E l hl,eq])
  intro j hj nj
  by_cases ji : j = i
  · rwa [ji]
  suffices active w j ⊆ active (mask w i a) j by
    rw [Subset.antisymm this mask_sub,P j (mem_erase.mpr ⟨ji,hj⟩) nj]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_active.mp hz
  exact mem_active.mpr ⟨_,move x hx,update_of_ne ji _ _⟩

theorem full_core (hs : s.card = d) (H : Shape d s w) :
    ∃ I : Finset (Fin q), I.card = d+1 ∧ Core s I w := by
  obtain ⟨J,hJ,cJ,I,hI,C,_⟩ := H
  rw [eq_of_subset_of_card_le hJ (by omega)] at C
  exact ⟨I,hI,C⟩

/-- With no excess axes, collisions force the alphabet of the slice at
each letter to be the original alphabet with that letter removed. -/
theorem core_step (hd : 0 < d) (hs : (s.erase i).card = d) (hf : Fixed s w)
    (hw : powerBlind (d+1) w) (hi : (active w i).card = d+1+1)
    (H : ∀ a ∈ active w i, Shape d (s.erase i) (mask w i a)) : Core s (active w i) w := by
  intro x hx
  have ha := used hx i
  obtain ⟨L,hL,C⟩ := full_core hs (H _ ha)
  have E : (active w i).erase (x i) = L := by
    apply eq_of_subset_of_card_le _ (by rw [card_erase_of_mem ha,hi,hL]; omega)
    intro b hb
    obtain ⟨ab,hb⟩ := mem_erase.mp hb
    obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card
      (s := {x i,b}) (t := active w i) (by simp [hi,ab.symm]; omega)
    simp at nc
    obtain ⟨j,hb',hc'⟩ := collision hw hi ha hb hc ab.symm (Ne.symm nc.1) (Ne.symm nc.2)
      (shape_cap hd (mask_fixed hf _ _) (H _ ha))
    have hj : j ∈ s.erase i := by
      by_contra h
      exact nc.2 (card_le_one.mp (mask_fixed hf i (x i) j h) _ hc' _ hb')
    obtain ⟨y,hy,rfl⟩ := mem_active.mp hb'
    exact (C y hy).1 j hj
  rw [← E] at C
  have X := C x (masked.mpr ⟨hx,rfl⟩)
  have M (j) (hj : j ∈ s) (ji : j ≠ i) := mem_erase.mp (X.1 j (mem_erase.mpr ⟨ji,hj⟩))
  constructor
  · intro j hj
    by_cases ji : j = i
    · rwa [ji]
    exact (M j hj ji).2
  intro j hj k hk eq
  by_cases ji : j = i
  · by_contra ne
    exact (M k hk (by grind)).1 (by rw [← eq,ji])
  by_cases ki : k = i
  · exact ((M j hj ji).1 (by rw [eq,ki])).elim
  exact X.2 (mem_erase.mpr ⟨ji,hj⟩) (mem_erase.mpr ⟨ki,hk⟩) eq

/-- Induct on the number of free axes. A binary axis reduces the excess e.
Otherwise a large axis gives minimal slices of degree d - 1 by `blind_slice`.
The three-box and quadratic arguments force zero excess in this branch. -/
theorem shape_face (l : ℕ) (hlength : s.card = l) (hd : 0 < d) (hs : s.card = d+e)
    (hf : Fixed s w) (hl : Lines s w) (hw : powerBlind d w) (hn : w ≠ 0)
    (hc : (supp w).card = (d+1).factorial * 2^e) : Shape d s w := by
  induction l generalizing s d e w with
  | zero => omega
  | succ l ih =>
    cases d with
    | zero => omega
    | succ d =>
      by_cases h : d = 0
      · subst d
        have A {j} (hj : j ∈ s) := cube hs hf hl hn (by simpa using hc) hj
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
        refine ⟨{i},singleton_subset_iff.mpr hi,by simp,active w i,A hi,?_,fun _ hj _ => A hj⟩
        intro x hx
        exact ⟨by simpa using used hx i,by simp⟩
      have D : 0 < d := by omega
      by_cases B : 0 < e ∧ ∃ i ∈ s, (active w i).card = 2
      · obtain ⟨he,i,hi,C⟩ := B
        cases e with
        | zero => omega
        | succ e =>
          have S : (s.erase i).card = d+1+e := by rw [card_erase_of_mem hi]; omega
          have P := fun a ha => peel (by omega) hw C (a := a) ha
          have T : (supp w).card = 2 * ((d+1+1).factorial * 2^e) := by
            rw [hc,pow_succ]; ring
          have M := (slice_count (by positivity) T C.ge fun a ha =>
            blind_face_bound _ _ hd S.ge (P a ha) (mask_ne ha)
              (mask_fixed hf i a) (fun _ => mask_lines hl i a)).2
          obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (active w i).card by omega)
          exact shape_lift hl hi C ha (ih (by omega) hd S (mask_fixed hf i a)
            (mask_lines hl i a) (P a ha) (mask_ne ha) (M a ha))
      obtain ⟨i,hi,L⟩ := blind_large_axis hd hw hn hf
      have S : (s.erase i).card = d+e := by rw [card_erase_of_mem hi]; omega
      have T : (supp w).card = (d+1+1) * ((d+1).factorial * 2^e) := by
        rw [hc,Nat.factorial_succ (d+1),mul_assoc]
      obtain ⟨C,M⟩ := slice_count (by positivity) T L fun a ha =>
        blind_face_bound _ _ D S.ge (blind_slice hw i a) (mask_ne ha)
          (mask_fixed hf i a) (fun _ => mask_lines hl i a)
      have H (a) (ha : a ∈ active w i) : Shape d (s.erase i) (mask w i a) :=
        ih (by omega) D S (mask_fixed hf i a) (mask_lines hl i a)
          (blind_slice hw i a) (mask_ne ha) (M a ha)
      have E : e = 0 := by
        by_contra he
        have N (j) (hj : j ∈ s) (h2 : (active w j).card = 2) : False :=
          B ⟨by omega,j,hj,h2⟩
        by_cases h1 : d = 1
        · subst d
          have F := three_boxes hl hi C (fun a ha _ hj =>
            cube S (mask_fixed hf _ _) (mask_lines hl _ _) (mask_ne ha)
              (by simpa using M a ha) hj) N
          omega
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (active w i).card by omega)
        obtain ⟨J,_,hJ,_,_,_,P⟩ := H a ha
        obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card
          (s := J) (t := s.erase i) (by omega)
        exact N j (mem_erase.mp hj).2 (binary_global (by omega) hw C ha
          (fun b hb => shape_cap D (mask_fixed hf _ _) (H b hb))
          (mem_erase.mp hj).1 (P j hj nj))
      subst e
      exact ⟨s,Subset.rfl,hs,active w i,C,core_step D S hf hw C H,fun _ hj ne => (ne hj).elim⟩

end Rigidity

variable {q n d : ℕ}

/-- The two letters are ordered only to fix the sign. -/
def letterPair (a b z : Fin q) : ℤ := (if z = a then 1 else 0) - (if z = b then 1 else 0)

namespace Rigidity
variable {J : Finset (Fin n)} {I : Finset (Fin q)}
    (L : Option ↥J ≃ ↥I) (σ : Perm (Option ↥J))

def Matches (x : Word q n) := ∀ j : ↥J, x j = (L (σ (some j))).val

def fill (x : Word q n) : Word q n :=
  fun j => if h : j ∈ J then (L (σ (some ⟨j,h⟩))).val else x j

theorem fill_matches (x : Word q n) : Matches L σ (fill L σ x) := by
  intro j
  simp [fill,j.property]

theorem fill_eq {x : Word q n} (h : Matches L σ x) : fill L σ x = x := by
  funext j
  by_cases hj : j ∈ J
  · simpa [fill,hj] using (h ⟨j,hj⟩).symm
  simp [fill,hj]

theorem matching {x : Word q n} (hx : ∀ j ∈ J, x j ∈ I) (hi : Set.InjOn x J) :
    ∃ σ, Matches L σ x := by
  let g (j : ↥J) := L.symm ⟨x j,hx j j.property⟩
  have ig : Injective g := by
    intro j k he
    exact Subtype.ext (hi j.property k.property (congrArg Subtype.val (L.symm.injective he)))
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair some g (fun _ _ h => Option.some.inj h) ig
  exact ⟨τ,fun j => by simp [hτ,g]⟩

theorem unique_match {x : Word q n} {τ} (h : Matches L σ x) (g : Matches L τ x) : σ = τ := by
  have E (j : ↥J) : σ (some j) = τ (some j) :=
    L.injective (Subtype.ext ((h j).symm.trans (g j)))
  apply Equiv.ext; intro t
  cases t with
  | some j => exact E j
  | none =>
    obtain ⟨t,ht⟩ := τ.surjective (σ none)
    cases t with
    | none => exact ht.symm
    | some j => rw [← E] at ht; cases σ.injective ht

theorem missing (j : ↥J) :
    (L (σ (some j))).val ≠ (L (σ none)).val :=
  fun e => by cases σ.injective (L.injective (Subtype.ext e))

theorem fill_swap (x : Word q n) (j : ↥J) :
    fill L (σ * swap (some j) none) x = update (fill L σ x) j.val (L (σ none)).val := by
  funext k
  by_cases h : k = j.val
  · simp [h,fill,j.property]
  by_cases hk : k ∈ J
  · have ne : (⟨k,hk⟩ : ↥J) ≠ j := fun e => h (congrArg Subtype.val e)
    simp [fill,hk,update_of_ne h,swap_apply_of_ne_of_ne (show some (⟨k,hk⟩ : ↥J) ≠ some j
      from fun e => ne (Option.some.inj e)) (show some (⟨k,hk⟩ : ↥J) ≠ none by simp)]
  simp [fill,hk,update_of_ne h]

theorem alternatives (x : Word q n) (j : ↥J) {z : Fin q}
    (hz : z ∈ I) (hin : Set.InjOn (update (fill L σ x) j.val z) J) :
    z = (L (σ (some j))).val ∨ z = (L (σ none)).val := by
  obtain ⟨t,ht⟩ := (σ.trans L).surjective ⟨z,hz⟩
  have E : (L (σ t)).val = z := congrArg Subtype.val ht
  cases t with
  | none => exact .inr E.symm
  | some k =>
    left
    by_cases h : k.val = j.val
    · rwa [Subtype.ext h,eq_comm] at E
    exact (h (hin k.property j.property (by
      rw [update_self,update_of_ne h,fill_matches L σ x k,E]))).elim

variable {w : Table q n}

theorem head_flip (hl : w ∈ ZeroLineSum q n) (C : Core J I w) (x : Word q n) (j : ↥J) :
    w (fill L (σ * swap (some j) none) x) = -w (fill L σ x) := by
  rw [fill_swap]
  have H := two_sum _ (hl (fill L σ x) j.val) (missing L σ j)
  rw [← fill_matches L σ x j,update_eq_self] at H
  apply H
  intro z hz
  have G := C _ hz
  rw [fill_matches L σ x j]
  exact alternatives L σ x j (by simpa using G.1 j j.property) G.2

theorem head_sign (hl : w ∈ ZeroLineSum q n) (C : Core J I w) (x : Word q n) :
    w (fill L σ x) = (Perm.sign σ : ℤ) * w (fill L 1 x) := by
  have S (τ : Perm (Option ↥J)) (a : Option ↥J) (ha : a ≠ none) :
      w (fill L (τ * swap a none) x) = -w (fill L τ x) := by
    cases a with
    | none => contradiction
    | some j => exact head_flip L τ hl C x j
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ a b ne ih =>
    suffices w (fill L (τ * swap a b) x) = -w (fill L τ x) by
      rw [this,ih,map_mul,Perm.sign_swap ne]; simp
    by_cases ha : a = none
    · rw [ha,swap_comm]; exact S τ b (ha ▸ ne.symm)
    by_cases hb : b = none
    · rw [hb]; exact S τ a ha
    rw [← swap_mul_swap_mul_swap hb ne.symm, swap_comm none a,
      ← mul_assoc, ← mul_assoc, S _ _ ha, S _ _ hb, S _ _ ha]
    simp

variable {a b : Word q n}

def Pairs (t : Finset (Fin n)) (a b : Word q n) (w : Table q n) :=
  ∀ i ∈ t, a i ≠ b i ∧ active w i = {a i,b i}

theorem choose_pairs (t : Finset (Fin n)) (hn : w ≠ 0)
    (H : ∀ i ∈ t, (active w i).card = 2) : ∃ a b, Pairs t a b w := by
  obtain ⟨x,_⟩ := not_forall.mp (mt funext hn)
  have A (i) : ∃ u v, i ∈ t → u ≠ v ∧ active w i = {u,v} := by
    by_cases h : i ∈ t
    · obtain ⟨u,v,G⟩ := card_eq_two.mp (H i h)
      exact ⟨u,v,fun _ => G⟩
    exact ⟨x i,x i,fun e => (h e).elim⟩
  choose a b E using A
  exact ⟨a,b,E⟩

theorem pair_step (hl : w ∈ ZeroLineSum q n) {i : Fin n} {u v : Fin q} (ne : u ≠ v)
    (hp : active w i = {u,v}) (x : Word q n) :
    w x = w (update x i u) * letterPair u v (x i) := by
  have H (y) (hy : w y ≠ 0) : y i = u ∨ y i = v := by
    simpa [hp] using used hy i
  have E := two_sum _ (hl x i) ne (fun z hz => by simpa using H _ hz)
  by_cases a : x i = u
  · rw [← a,update_eq_self]; simp [letterPair,show x i ≠ v by omega]
  by_cases b : x i = v
  · rw [← b,update_eq_self] at E
    simp [letterPair,b,ne.symm,E]
  have Z : w x = 0 := by_contra fun h => b ((H x h).resolve_left a)
  simp [Z,letterPair,a,b]

def patch (t : Finset (Fin n)) (a x : Word q n) : Word q n :=
  fun i => if i ∈ t then a i else x i

theorem pair_product (hl : w ∈ ZeroLineSum q n) {t : Finset (Fin n)} (P : Pairs t a b w)
    (x : Word q n) :
    w x = w (patch t a x) * ∏ j ∈ t, letterPair (a j) (b j) (x j) := by
  induction t using Finset.induction_on generalizing x with
  | empty => simp [show patch ∅ a x = x by funext j; simp [patch]]
  | @insert i t hi ih =>
    obtain ⟨ne,H⟩ := P i (mem_insert_self ..)
    have E : patch t a (update x i (a i)) = patch (insert i t) a x := by
      funext j
      by_cases h : j = i
      · simp [patch,h]
      simp [patch,h]
    rw [pair_step hl ne H x,ih (fun j hj => P j (mem_insert_of_mem hj)),E,prod_insert hi,
      mul_assoc,mul_comm _ (letterPair (a i) (b i) (x i))]
    congr 2
    exact prod_congr rfl fun j hj => by rw [update_of_ne (show j ≠ i by grind)]

end Rigidity
open Rigidity

/-- Label the d axes and one spare position by the letters of I.
The entry is the sign of the unique permutation giving the requested letters. -/
def letterAlternator {J : Finset (Fin n)} {I : Finset (Fin q)}
    (L : Option ↥J ≃ ↥I) (x : Word q n) : ℤ := by
  classical
  exact if h : ∃ σ, Matches L σ x then (Perm.sign h.choose : ℤ) else 0

/-- The signed product on J and its complement. Values of a and b on J are ignored. -/
def minimalTemplate (J : Finset (Fin n)) (I : Finset (Fin q))
    (L : Option ↥J ≃ ↥I) (a b : Word q n) : Table q n :=
  fun x => letterAlternator L x * ∏ j ∈ Jᶜ, letterPair (a j) (b j) (x j)

namespace Rigidity
variable {J : Finset (Fin n)} {I : Finset (Fin q)} {w : Table q n}
    (L : Option ↥J ≃ ↥I) {a b : Word q n}

theorem alt_entry {σ} {x} (h : Matches L σ x) :
    letterAlternator L x = (Perm.sign σ : ℤ) := by
  have H : ∃ τ, Matches L τ x := ⟨σ,h⟩
  rw [letterAlternator,dite_eq_left H,unique_match L _ H.choose_spec h]

theorem formula (hl : w ∈ ZeroLineSum q n) (C : Core J I w) (P : Pairs Jᶜ a b w) :
    w = w (fill L 1 a) • minimalTemplate J I L a b := by
  funext x
  change w x = w (fill L 1 a) * (letterAlternator L x * _)
  by_cases H : ∃ σ, Matches L σ x
  · obtain ⟨σ,h⟩ := H
    have E : patch Jᶜ a x = fill L σ a := by
      funext j
      by_cases hj : j ∈ J
      · simpa [patch,fill,hj] using h ⟨j,hj⟩
      simp [patch,fill,hj]
    rw [pair_product hl P x,E,head_sign L σ hl C,alt_entry L h]
    ring
  have Z : w x = 0 := by
    by_contra hx
    exact H (matching L (C x hx).1 (C x hx).2)
  simp [Z,letterAlternator,H]

end Rigidity

/-- Equality in the unconditional support bound. The spare position is
`none`. The tail pairs can be chosen independently of the core alphabet. -/
theorem support_rigidity (hd : 1 ≤ d) (hn : d ≤ n) (w : ZeroLineSum q n) (hw : w ≠ 0)
    (hb : ∀ p : Fin q → ℝ, tensor (d-1) p w.val = 0)
    (hc : (supp w.val).card = (d+1).factorial * 2^(n-d)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ J : Finset (Fin n), J.card = d ∧ ∃ I : Finset (Fin q),
      I.card = d+1 ∧ ∃ (L : Option ↥J ≃ ↥I) (a b : Word q n),
      (∀ j ∉ J, a j ≠ b j) ∧ w.val = c • minimalTemplate J I L a b := by
  have N : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  obtain ⟨J,_,hJ,I,hI,C,P⟩ := shape_face n (s := univ) (by simp) hd
    (e := n-d) (by simp; omega) (by simp [Fixed]) (fun i _ x => w.property x i)
    ((powerBlind_iff hd _).mpr hb) N hc
  obtain ⟨a,b,G⟩ := choose_pairs Jᶜ N (fun j hj => P j (mem_univ _) (mem_compl.mp hj))
  let L : Option ↥J ≃ ↥I := Fintype.equivOfCardEq (by simp [hJ,hI])
  have E := formula L w.property C G
  refine ⟨_,?_,J,hJ,I,hI,L,a,b,fun j hj => (G j (mem_compl.mpr hj)).1,E⟩
  intro H
  exact N (by rw [E,H,zero_smul])

/-- At d = 1 the line conditions alone suffice. -/
theorem support_rigidity_one (w : ZeroLineSum q n) (hw : w ≠ 0)
    (hc : (supp w.val).card = 2^n) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ a b : Word q n, (∀ j, a j ≠ b j) ∧
      w.val = c • pureTable (fun j => letterPair (a j) (b j)) := by
  have N : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  have H (i : Fin n) (_ : i ∈ univ) : (active w.val i).card = 2 := by
    have D := i.isLt
    apply cube (s := univ) (e := n-1) (by simp; omega) (by simp [Fixed])
      (fun j _ x => w.property x j) N _ (mem_univ i)
    rw [hc,← pow_succ',Nat.sub_add_cancel (by omega)]
  obtain ⟨a,b,G⟩ := choose_pairs univ N H
  have E : w.val = w.val a • pureTable (fun j => letterPair (a j) (b j)) := by
    funext x
    have F : patch univ a x = a := by funext j; simp [patch]
    rw [pair_product w.property G x,F]
    rfl
  refine ⟨_,?_,a,b,fun j => (G j (mem_univ _)).1,E⟩
  intro h
  exact N (by rw [E,h,zero_smul])

/-- Degree-one tensor blindness gives a three-letter alternator. -/
theorem support_rigidity_two (hn : 2 ≤ n) (w : ZeroLineSum q n) (hw : w ≠ 0)
    (hb : ∀ p : Fin q → ℝ, tensor 1 p w.val = 0) (hc : (supp w.val).card = 6 * 2^(n-2)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ J : Finset (Fin n), J.card = 2 ∧ ∃ I : Finset (Fin q),
      I.card = 3 ∧ ∃ (L : Option ↥J ≃ ↥I) (a b : Word q n),
      (∀ j ∉ J, a j ≠ b j) ∧ w.val = c • minimalTemplate J I L a b :=
  support_rigidity (by decide : 1 ≤ 2) hn w hw hb hc

/-! ## Converse and enumeration -/

namespace Rigidity
variable {J : Finset (Fin n)} {I : Finset (Fin q)} (L : Option ↥J ≃ ↥I)
    {a b x : Word q n}

theorem matches_core {σ} (h : Matches L σ x) :
    (∀ i ∈ J, x i ∈ I) ∧ Set.InjOn x J := by
  constructor
  · intro i hi
    rw [show x i = _ from h ⟨i,hi⟩]
    exact Subtype.property _
  intro i hi j hj he
  have E := (h ⟨i,hi⟩).symm.trans (he.trans (h ⟨j,hj⟩))
  exact congrArg Subtype.val (Option.some.inj (σ.injective (L.injective (Subtype.ext E))))

theorem template_ne (P : ∀ j ∉ J, a j ≠ b j) :
    minimalTemplate J I L a b x ≠ 0 ↔
      ((∀ i ∈ J, x i ∈ I) ∧ Set.InjOn x J) ∧ ∀ j ∉ J, x j ∈ ({a j,b j} : Finset _) := by
  have A : letterAlternator L x ≠ 0 ↔ (∀ i ∈ J, x i ∈ I) ∧ Set.InjOn x J := by
    constructor
    · intro H
      by_cases h : ∃ σ, Matches L σ x
      · exact matches_core L h.choose_spec
      simp [letterAlternator,h] at H
    intro H
    obtain ⟨σ,h⟩ := matching L H.1 H.2
    rw [alt_entry L h]
    exact Units.ne_zero _
  rw [minimalTemplate,mul_ne_zero_iff,A,prod_ne_zero_iff]
  simp only [mem_compl]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  by_cases h : x j = a j
  · simp [letterPair,h,P j hj]
  simp [letterPair,h]

theorem fill_entry (a b : Word q n) (σ : Perm (Option ↥J)) (x : Word q n) :
    minimalTemplate J I L a b (fill L σ x) =
      (Perm.sign σ : ℤ) * ∏ j ∈ Jᶜ, letterPair (a j) (b j) (x j) := by
  rw [minimalTemplate,alt_entry L (fill_matches L σ x)]
  congr 1
  exact prod_congr rfl fun j hj => by simp [fill,mem_compl.mp hj]

theorem head_line (P : ∀ j ∉ J, a j ≠ b j) (j : ↥J)
    (hx : minimalTemplate J I L a b x ≠ 0) :
    ∑ z, minimalTemplate J I L a b (update x j.val z) = 0 := by
  have H := ((template_ne L P).mp hx).1
  obtain ⟨σ,h⟩ := matching L H.1 H.2
  let u := (L (σ (some j))).val
  let v := (L (σ none)).val
  rw [← sum_subset (subset_univ {u,v}),sum_pair (missing L σ j)]
  · have U : update x j.val u = fill L σ x := by
      rw [fill_eq L σ h,show u = x j.val from (h j).symm,update_eq_self]
    have V : update x j.val v = fill L (σ * swap (some j) none) x := by
      rw [fill_swap,fill_eq L σ h]
    rw [U,V,fill_entry,fill_entry,map_mul,Perm.sign_swap (by simp)]
    simp
  intro z _ hz
  by_contra hn
  have G := ((template_ne L P).mp hn).1
  rw [← fill_eq L σ h] at G
  exact hz (by simpa [u,v] using alternatives L σ x j (by simpa using G.1 j j.property) G.2)

theorem tail_line (a b x : Word q n) {i : Fin n} (hi : i ∉ J) :
    ∑ z, minimalTemplate J I L a b (update x i z) = 0 := by
  have E (z) : letterAlternator L (update x i z) = letterAlternator L x := by
    have H (σ) : Matches L σ (update x i z) ↔ Matches L σ x := by
      unfold Matches
      exact forall_congr' fun j => by
        rw [update_of_ne (show j.val ≠ i from fun h => hi (h ▸ j.property))]
    by_cases h : ∃ σ, Matches L σ x
    · rw [alt_entry L ((H _).mpr h.choose_spec),alt_entry L h.choose_spec]
    have g : ¬∃ σ, Matches L σ (update x i z) := by simpa only [H] using h
    simp [letterAlternator,g,h]
  have F (z) : minimalTemplate J I L a b (update x i z) =
      (letterAlternator L x * ∏ j ∈ Jᶜ.erase i, letterPair (a j) (b j) (x j)) *
        letterPair (a i) (b i) z := by
    rw [minimalTemplate,E,← prod_erase_mul _ _ (mem_compl.mpr hi),update_self,mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp_rw [F,← mul_sum]
  simp [letterPair,sum_sub_distrib]

theorem template_lines (P : ∀ j ∉ J, a j ≠ b j) :
    minimalTemplate J I L a b ∈ ZeroLineSum q n := by
  intro x i
  by_cases hi : i ∈ J
  · by_cases h : ∃ z, minimalTemplate J I L a b (update x i z) ≠ 0
    · simpa using head_line L P ⟨i,hi⟩ h.choose_spec
    push Not at h
    exact sum_eq_zero fun z _ => h z
  exact tail_line L a b x hi

theorem alt_swap {i j : Fin n} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    (x : Word q n) : letterAlternator L (x ∘ swap i j) = -letterAlternator L x := by
  let u := some (⟨i,hi⟩ : ↥J)
  let v := some (⟨j,hj⟩ : ↥J)
  have uv : u ≠ v := by simp [u,v,ne]
  have F (y : Word q n) (σ) (h : Matches L σ y) :
      Matches L (σ * swap u v) (y ∘ swap i j) := by
    rintro ⟨k,hk⟩
    by_cases ki : k = i
    · subst k
      simpa [u,v] using h ⟨j,hj⟩
    by_cases kj : k = j
    · subst k
      simpa [u,v] using h ⟨i,hi⟩
    have U : some (⟨k,hk⟩ : ↥J) ≠ u := by simp [u,ki]
    have V : some (⟨k,hk⟩ : ↥J) ≠ v := by simp [v,kj]
    simpa [swap_apply_of_ne_of_ne ki kj,swap_apply_of_ne_of_ne U V] using h ⟨k,hk⟩
  by_cases H : ∃ σ, Matches L σ x
  · rw [alt_entry L (F _ _ H.choose_spec),alt_entry L H.choose_spec,map_mul,Perm.sign_swap uv]
    simp
  have G : ¬∃ σ, Matches L σ (x ∘ swap i j) := by
    rintro ⟨σ,h⟩
    have e : (x ∘ swap i j) ∘ swap i j = x := by funext k; simp
    exact H ⟨σ * swap u v,by rw [← e]; exact F _ _ h⟩
  simp [letterAlternator,H,G]

theorem template_skew (a b : Word q n) : skew J (minimalTemplate J I L a b) := by
  intro i hi j hj ne x
  rw [minimalTemplate,minimalTemplate,alt_swap L hi hj ne,neg_mul]
  congr 2
  apply prod_congr rfl
  intro k hk
  have N := mem_compl.mp hk
  rw [comp_apply,swap_apply_of_ne_of_ne (show k ≠ i by grind) (show k ≠ j by grind)]

theorem skew_blind {w : Table q n} (hd : 0 < d) (hJ : J.card = d)
    (hl : w ∈ ZeroLineSum q n) (hs : skew J w) : powerBlind d w := by
  intro p b
  by_cases hz : ∃ i ∈ J, (b i).val = 0
  · obtain ⟨i,_,he⟩ := hz
    apply line_cancel w i (fun x => hl x i)
    intro x a
    apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · simp [h,he]
    rw [update_of_ne h]
  push Not at hz
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := J) (t := univ.erase (⟨0,hd⟩ : Fin d)) (f := b)
    (by simp [hJ]; omega) (by intro i hi; simp; exact fun h => hz i hi (by rw [h]))
  let E := (swap i j).arrowCongr (Equiv.refl (Fin q))
  let f (x : Word q n) := (w x : ℝ) * ∏ l, p (x l) ^ (b l).val
  have A (x) : f (E x) = - f x := by
    change ((w (x ∘ swap i j) : ℤ) : ℝ) * (∏ l, p (x (swap i j l)) ^ (b l).val) = _
    unfold f
    rw [hs i hi j hj ne, Int.cast_neg, neg_mul, ← Equiv.prod_comp (swap i j)
      (fun l => p (x l) ^ (b l).val)]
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

theorem template_bound (hJ : J.card = d) (P : ∀ j ∉ J, a j ≠ b j) :
    (supp (minimalTemplate J I L a b)).card ≤ (d+1).factorial * 2^(n-d) := by
  let encode (t : Perm (Option ↥J) × (↥(Jᶜ) → Bool)) :=
    fill L t.1 (fun j => if h : j ∈ Jᶜ then if t.2 ⟨j,h⟩ then a j else b j else a j)
  have S : supp (minimalTemplate J I L a b) ⊆ univ.image encode := by
    intro x hx
    obtain ⟨H,G⟩ := (template_ne L P).mp (mem_filter.mp hx).2
    obtain ⟨σ,h⟩ := matching L H.1 H.2
    refine mem_image.mpr ⟨(σ,fun j => decide (x j = a j)),mem_univ _,?_⟩
    funext j
    by_cases hj : j ∈ J
    · simpa [encode,fill,hj] using (h ⟨j,hj⟩).symm
    have M := G j hj
    simp at M
    simp [encode,fill,hj]
    grind
  exact (card_le_card S).trans (card_image_le.trans (by
    simp [Fintype.card_perm,hJ]))

end Rigidity

/-- Distinct supports, with scalar multiples and orientations forgotten. -/
def minimalSupports (q n d : ℕ) : Finset (Finset (Word q n)) := by
  classical
  exact univ.filter fun S => ∃ w : ZeroLineSum q n, w ≠ 0 ∧
    (∀ p, tensor (d-1) p w.val = 0) ∧ (supp w.val).card = (d+1).factorial * 2^(n-d) ∧
    supp w.val = S

namespace Rigidity
open Alpha5.Lattice
open scoped Classical
variable {J : Finset (Fin n)} {I : Finset (Fin q)} (L : Option ↥J ≃ ↥I)
    {a b : Word q n}

theorem template_minimal (hd : 0 < d) (hJ : J.card = d) (P : ∀ j ∉ J, a j ≠ b j) :
    supp (minimalTemplate J I L a b) ∈ minimalSupports q n d := by
  let w := minimalTemplate J I L a b
  have H := template_lines L P
  have N : w ≠ 0 := by
    intro E
    have X : w (fill L 1 a) ≠ 0 := by
      rw [template_ne L P]
      refine ⟨matches_core L (fill_matches L 1 a),fun j hj => ?_⟩
      simp [fill,hj]
    exact X (congrFun E _)
  have B := (powerBlind_iff hd _).mp (skew_blind hd hJ H (template_skew L a b))
  have C := le_antisymm (template_bound L hJ P)
    (unconditional_support hd (by simpa [hJ] using J.card_le_univ) H B N)
  exact mem_filter.mpr ⟨mem_univ _,⟨w,H⟩,fun e => N (congrArg Subtype.val e),B,C,rfl⟩

abbrev Layout (q n d : ℕ) :=
  Σ J : Index n d, Index q (d+1) × (↥(J.valᶜ) → Index q 2)

def region (J : Finset (Fin n)) (I : Finset (Fin q)) (T : ↥(Jᶜ) → Index q 2) :
    Finset (Word q n) := by
  classical
  exact univ.filter fun x : Word q n =>
    ((∀ i ∈ J, x i ∈ I) ∧ Set.InjOn x J) ∧ ∀ j : ↥(Jᶜ), x j ∈ (T j).val

def realize (t : Layout q n d) := region t.1.val t.2.1.val t.2.2

theorem supp_region {T : ↥(Jᶜ) → Index q 2} (P : ∀ j ∉ J, a j ≠ b j)
    (E : ∀ j : ↥(Jᶜ), (T j).val = {a j,b j}) :
    supp (minimalTemplate J I L a b) = region J I T := by
  ext x
  simp only [supp,region,mem_filter,mem_univ,true_and,template_ne L P,E]
  exact and_congr_right fun _ => ⟨fun h j => h j (mem_compl.mp j.property),
    fun h j hj => h ⟨j,mem_compl.mpr hj⟩⟩

theorem region_pairs (T : ↥(Jᶜ) → Index q 2) (z : Fin q) :
    ∃ a b : Word q n, (∀ j ∉ J, a j ≠ b j) ∧ ∀ j : ↥(Jᶜ), (T j).val = {a j,b j} := by
  choose u v hu hv using fun j => card_eq_two.mp (T j).property
  exact ⟨fun j => if h : j ∈ Jᶜ then u ⟨j,h⟩ else z,
    fun j => if h : j ∈ Jᶜ then v ⟨j,h⟩ else z,
    fun j hj => by simpa [hj] using hu ⟨j,mem_compl.mpr hj⟩,
    fun j => by simpa only [dite_eq_left j.property] using hv j⟩

theorem realize_mem (hd : 0 < d) (t : Layout q n d) :
    realize t ∈ minimalSupports q n d := by
  obtain ⟨⟨J,hJ⟩,⟨I,hI⟩,T⟩ := t
  change region J I T ∈ _
  let L : Option ↥J ≃ ↥I := Fintype.equivOfCardEq (by simp [hI,hJ])
  obtain ⟨a,b,P,E⟩ := region_pairs T (L none).val
  rw [← supp_region L P E]
  exact template_minimal L hd hJ P

theorem realize_surj (hd : 0 < d) (hn : d ≤ n) {S : Finset (Word q n)}
    (hS : S ∈ minimalSupports q n d) : ∃ t : Layout q n d, realize t = S := by
  obtain ⟨_,w,N,B,C,rfl⟩ := mem_filter.mp hS
  obtain ⟨c,hc,J,hJ,I,hI,L,a,b,P,H⟩ := support_rigidity hd hn w N B C
  let T (j : ↥(Jᶜ)) : Index q 2 := ⟨{a j,b j},by simp [P j (mem_compl.mp j.property)]⟩
  refine ⟨⟨⟨J,hJ⟩,⟨I,hI⟩,T⟩,?_⟩
  change region J I T = _
  rw [← supp_region L P (T := T) (fun _ => rfl),H]
  ext x
  simp [supp,hc]

def proj (S : Finset (Word q n)) (i : Fin n) := S.image fun x => x i

theorem region_proj (T : ↥(Jᶜ) → Index q 2) (hI : I.card = J.card+1) :
    (∀ i ∈ J, proj (region J I T) i = I) ∧
    ∀ j : ↥(Jᶜ), proj (region J I T) j = (T j).val := by
  let L : Option ↥J ≃ ↥I := Fintype.equivOfCardEq (by simp [hI])
  obtain ⟨a,b,P,E⟩ := region_pairs T (L none).val
  have F (σ : Perm (Option ↥J)) (y : Word q n) (hy : y = a ∨ y = b) :
      fill L σ y ∈ region J I T := by
    refine mem_filter.mpr ⟨mem_univ _,matches_core L (fill_matches L σ y),fun j => ?_⟩
    rw [E]
    rcases hy with rfl|rfl <;> simp [fill,mem_compl.mp j.property]
  constructor
  · intro i hi
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2.1.1 i hi
    intro hz
    let σ := swap (some (⟨i,hi⟩ : ↥J)) (L.symm ⟨z,hz⟩)
    exact mem_image.mpr ⟨_,F σ a (.inl rfl),by simp [fill,hi,σ]⟩
  intro j
  ext z
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2.2 j
  rw [E]
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact mem_image.mpr ⟨_,F 1 a (.inl rfl),by simp [fill,mem_compl.mp j.property]⟩
  exact mem_image.mpr ⟨_,F 1 b (.inr rfl),by simp [fill,mem_compl.mp j.property]⟩

theorem recover (hd : 2 ≤ d) (t : Layout q n d) :
    univ.filter (fun j => 2 < (proj (realize t) j).card) = t.1.val := by
  obtain ⟨⟨J,hJ⟩,⟨I,hI⟩,T⟩ := t
  change univ.filter (fun j => 2 < (proj (region J I T) j).card) = J
  obtain ⟨A,B⟩ := region_proj T (I := I) (by simp only [hI,hJ])
  ext i
  simp only [mem_filter,mem_univ,true_and]
  by_cases h : i ∈ J
  · rw [A i h,hI]; simp [h,show 2 < d+1 by omega]
  have E : (proj (region J I T) i).card = 2 := by
    have H := congrArg Finset.card (B ⟨i,mem_compl.mpr h⟩)
    exact H.trans (T _).property
  simp [E,h]

theorem realize_inj (hd : 2 ≤ d) : Injective (realize (q := q) (n := n) (d := d)) := by
  rintro ⟨J,I,T⟩ ⟨J',I',T'⟩ H
  have E : J = J' := Subtype.ext (by
    rw [← show _ = J.val from recover hd (q := q) ⟨J,I,T⟩,H]
    exact recover hd ⟨J',I',T'⟩)
  subst J'
  change region J.val I.val T = region J.val I'.val T' at H
  obtain ⟨A,B⟩ := region_proj T (I := I.val) (by rw [I.property,J.property])
  obtain ⟨A',B'⟩ := region_proj T' (I := I'.val) (by rw [I'.property,J.property])
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.val.card by rw [J.property]; omega)
  have U : I = I' := Subtype.ext (by rw [← A i hi,H,A' i hi])
  have V : T = T' := funext fun j => Subtype.ext (by rw [← B j,H,B' j])
  rw [U,V]

theorem layouts (hd : 0 < d) (hn : d ≤ n) :
    minimalSupports q n d = univ.image (realize (q := q) (n := n) (d := d)) := by
  ext S
  simp only [mem_image,mem_univ,true_and]
  exact ⟨realize_surj hd hn,by rintro ⟨t,rfl⟩; exact realize_mem hd t⟩

end Rigidity
open Rigidity Alpha5.Lattice

/-- At least two alternating axes make the core recoverable from the support. -/
theorem minimal_support_count (hd : 2 ≤ d) (hn : d ≤ n) :
    (minimalSupports q n d).card =
      n.choose d * q.choose (d+1) * (q.choose 2)^(n-d) := by
  classical
  rw [layouts (by omega) hn,card_image_of_injective _ (realize_inj hd),card_univ]
  unfold Layout
  rw [Fintype.card_sigma]
  have H (x : Index n d) : x.val.card = d := x.property
  simp [Fintype.card_prod,H,mul_assoc]

namespace Rigidity

def box (T : Fin n → Index q 2) : Finset (Word q n) :=
  Fintype.piFinset (fun j => (T j).val)

theorem box_card (T : Fin n → Index q 2) : (box T).card = 2^n := by
  simp [box,Fintype.card_piFinset,fun i => (T i).property]

theorem box_proj (T : Fin n → Index q 2) (i : Fin n) : proj (box T) i = (T i).val := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mp hx i
  intro hz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (box T).card by rw [box_card]; positivity)
  refine mem_image.mpr ⟨update x i z,Fintype.mem_piFinset.mpr ?_,update_self ..⟩
  intro j
  by_cases h : j = i
  · simpa [h]
  rw [update_of_ne h]
  exact Fintype.mem_piFinset.mp hx j

theorem pure_box {a b : Word q n} (P : ∀ j, a j ≠ b j) (T : Fin n → Index q 2)
    (E : ∀ j, (T j).val = {a j,b j}) :
    supp (pureTable (fun j => letterPair (a j) (b j))) = box T := by
  ext x
  simp only [supp,mem_filter,mem_univ,true_and,pureTable,prod_ne_zero_iff,box,
    Fintype.mem_piFinset,E]
  apply forall_congr'
  intro j
  by_cases h : x j = a j
  · simp [letterPair,h,P j]
  simp [letterPair,h]

theorem boxes (hn : 1 ≤ n) : minimalSupports q n 1 =
    univ.image (box (q := q) (n := n)) := by
  classical
  have E : (1+1).factorial * 2^(n-1) = 2^n := by
    change 2 * 2^(n-1) = _
    rw [← pow_succ',Nat.sub_add_cancel hn]
  ext S
  simp only [minimalSupports,mem_filter,mem_univ,true_and,mem_image,E]
  constructor
  · rintro ⟨w,N,_,C,rfl⟩
    obtain ⟨c,hc,a,b,P,H⟩ := support_rigidity_one w N C
    let T (j) : Index q 2 := ⟨{a j,b j},by simp [P j]⟩
    refine ⟨T,?_⟩
    rw [← pure_box P T (fun _ => rfl),H]
    ext x; simp [supp,hc]
  rintro ⟨T,rfl⟩
  choose a b P G using fun j => card_eq_two.mp (T j).property
  have H := pure_box P T G
  have Z := pure_zero (fun j => letterPair (a j) (b j))
    (fun j => by simp [letterPair,sum_sub_distrib])
  refine ⟨⟨_,Z⟩,?_,?_,H.symm ▸ ?_,H⟩
  · intro h
    have U := congrArg Subtype.val h
    change pureTable _ = 0 at U
    rw [U] at H
    have K := box_card T
    rw [← H] at K
    simp [supp] at K
    exact (by positivity : (2 : ℕ)^n ≠ 0) K.symm
  · exact (powerBlind_iff (by decide : 0 < 1) _).mp
      (one_blind (s := univ) (fun j _ x => Z x j) ⟨⟨0,hn⟩,mem_univ _⟩)
  exact box_card T

end Rigidity

/-- At d = 1 there is no distinguished alternating axis. -/
theorem minimal_support_count_one (hn : 1 ≤ n) :
    (minimalSupports q n 1).card = (q.choose 2)^n := by
  classical
  have inj : Injective (box (q := q) (n := n)) := by
    intro T U h
    exact funext fun j => Subtype.ext (by rw [← box_proj T j,h,box_proj U j])
  rw [boxes hn,card_image_of_injective _ inj,card_univ,Fintype.card_fun,exterior_size,
    Fintype.card_fin]

end
end Alpha5
