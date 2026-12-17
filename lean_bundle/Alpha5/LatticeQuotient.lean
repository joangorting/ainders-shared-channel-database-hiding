import Alpha5.TwoPointFiber
import Mathlib.Data.Rat.Floor
namespace Alpha5.Lattice
open Finset Function Equiv Matrix
noncomputable section
variable {r n : ℕ}

def letters (u : Word r n) := univ.image u

/-- All-success evaluation of a deterministic channel with reference bit zero. -/
def test (s : Finset (Fin r)) (c : Table r n) := ∑ u with letters u ⊆ s, c u

def L (r n : ℕ) : Submodule ℤ (Table r n) where
  carrier := {c | ∀ s, test s c = 0}
  zero_mem' := by simp [test]
  add_mem' := by
    intro x y hx hy s
    unfold test
    simp only [Pi.add_apply,sum_add_distrib]
    rw [show ∑ u with letters u ⊆ s, x u = 0 from hx s]
    exact zero_add _ |>.trans (hy s)
  smul_mem' := by
    intro a x hx s
    simp only [test,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact mul_eq_zero_of_right _ (hx s)

def block (s : Finset (Fin r)) (c : Table r n) := ∑ u with letters u = s, c u

theorem test_blocks (s : Finset (Fin r)) (c : Table r n) :
    test s c = ∑ t ∈ s.powerset, block t c := by
  unfold test block
  rw [← sum_fiberwise_of_maps_to (g := letters) (t := s.powerset)
    (fun u hu => mem_powerset.mpr (mem_filter.mp hu).2)]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext u
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun he => he.symm ▸ mem_powerset.mp ht

theorem mem_L (c : Table r n) : c ∈ L r n ↔ ∀ s, block s c = 0 := by
  constructor
  · intro hc s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have A : test s c = 0 := hc s
      rw [test_blocks,sum_eq_single s] at A
      · exact A
      · intro t ht ne
        exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,ne⟩)
      · simp
  · intro hc s
    simp [test_blocks,hc]

def atom (u : Word r n) : Table r n := fun v => if u = v then 1 else 0
def δ (a : Fin r) : Fin r → ℤ := fun b => if a = b then 1 else 0
def bit (s : Finset (Fin r)) (a : Fin r) : ℤ := if a ∈ s then 1 else 0
def eval (s : Finset (Fin r)) (f : Fin r → ℤ) := ∑ a, f a * bit s a

@[simp] theorem eval_delta (s : Finset (Fin r)) (a : Fin r) : eval s (δ a) = bit s a := by
  simp [eval,δ]
@[simp] theorem eval_sub (s : Finset (Fin r)) (f g : Fin r → ℤ) :
    eval s (f-g) = eval s f - eval s g := by simp [eval,sub_mul,sum_sub_distrib]

theorem pure_mem (f : Fin n → Fin r → ℤ) :
    pureTable f ∈ L r n ↔ ∀ s, ∃ i, eval s (f i) = 0 := by
  change (∀ s, test s (pureTable f) = 0) ↔ _
  apply forall_congr'
  intro s
  have E : test s (pureTable f) = ∏ i, eval s (f i) := by
    unfold eval test pureTable
    rw [Fintype.prod_sum,sum_filter]
    apply sum_congr rfl
    intro u _
    rw [prod_mul_distrib]
    simp [letters,bit,Fintype.prod_ite_zero,image_subset_iff]
  simp [E,prod_eq_zero_iff]

def pair (v : Fin r → ℤ) : Prop :=
  (∃ a, v = δ a) ∨ (∃ a, v = -δ a) ∨ ∃ a b, v = δ a - δ b

def products (r n : ℕ) (P : (Fin r → ℤ) → Prop) : Submodule ℤ (Table r n) :=
  Submodule.span ℤ {c | c ∈ L r n ∧ ∃ f, (∀ i, P (f i)) ∧ c = pureTable f}
def Epair (r n : ℕ) := products r n pair
def Eall (r n : ℕ) := products r n (fun _ => True)

theorem pair_le : Epair r n ≤ Eall r n := by
  apply Submodule.span_mono
  rintro c ⟨hc,f,_,rfl⟩
  exact ⟨hc,f,fun _ => trivial,rfl⟩

theorem all_le : Eall r n ≤ L r n := Submodule.span_le.mpr fun _ h => h.1

abbrev Index (r n : ℕ) := {s : Finset (Fin r) // s.card = n}
abbrev Exterior (r n : ℕ) := Index r n → ℤ

theorem exterior_size : Fintype.card (Index r n) = r.choose n := by
  simp [Index,Fintype.card_finset_len]

def order (s : Index r n) : Fin n ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans s.property)).symm

def listing (s : Index r n) : Word r n := fun i => (order s i).val

theorem list_inj (s : Index r n) : Injective (listing s) :=
  fun _ _ he => (order s).injective (Subtype.ext he)

theorem list_letters (s : Index r n) (σ : Perm (Fin n)) :
    letters (listing s ∘ σ) = s.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (order s (σ i)).property
  · intro ha
    exact mem_image.mpr ⟨σ.symm ((order s).symm ⟨a,ha⟩),mem_univ _,by simp [listing]⟩

def pi : Table r n →ₗ[ℤ] Exterior r n where
  toFun c s := ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * c (listing s ∘ σ)
  map_add' := by intros; funext s; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a c
    funext s
    simp [mul_sum,mul_left_comm]

theorem pi_pure (f : Fin n → Fin r → ℤ) (s : Index r n) :
    pi (pureTable f) s = (of fun i j => f i (listing s j)).det := by
  rw [← det_transpose,det_apply']
  simp [pi,pureTable]

theorem pair_zero {f : Fin n → Fin r → ℤ} (hf : ∀ i, pair (f i))
    (hl : pureTable f ∈ L r n) (s : Index r n) : pi (pureTable f) s = 0 := by
  rw [pi_pure]
  by_contra hn
  let M : Matrix (Fin n) (Fin n) ℚ := of fun i j => (f i (listing s j) : ℚ)
  have D : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [show M = (Int.castRingHom ℚ).mapMatrix (of fun i j => f i (listing s j)) from rfl,
      ← RingHom.map_det]
    simpa using hn
  let v := M⁻¹ *ᵥ (fun _ => (1 : ℚ))
  have V : M *ᵥ v = fun _ => 1 := by rw [show v = _ from rfl,mulVec_mulVec,mul_nonsing_inv M D,one_mulVec]
  let g (a : Fin r) : ℚ := ∑ j, (δ a (listing s j) : ℚ) * v j
  let t := univ.filter (fun a => ⌊g a⌋ % 2 = 1)
  obtain ⟨i,hi⟩ := (pure_mem f).mp hl t
  have E : ∑ j, (f i (listing s j) : ℚ) * v j = 1 := congrFun V i
  rcases hf i with ⟨a,ha⟩|⟨a,ha⟩|⟨a,b,ha⟩
  · rw [ha] at hi E
    change g a = 1 at E
    norm_num [t,bit,E] at hi
  · rw [ha] at hi E
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib] at E
    have H : g a = -1 := neg_eq_iff_eq_neg.mp E
    have A : eval t (-δ a) = -bit t a := by simp [eval,δ]
    norm_num [A,t,bit,H] at hi
  · rw [ha] at hi E
    simp only [Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib] at E
    have H : g a = g b + 1 := (sub_eq_iff_eq_add'.mp E)
    simp [t,bit,H] at hi
    split_ifs at hi <;> omega

theorem pi_pair : Epair r n ≤ LinearMap.ker pi := by
  apply Submodule.span_le.mpr
  rintro c ⟨hc,f,hf,rfl⟩
  exact LinearMap.mem_ker.mpr (funext (pair_zero hf hc))

theorem block_atom (s : Finset (Fin r)) (u : Word r n) :
    block s (atom u) = if letters u = s then 1 else 0 := by
  simp [block,atom]

theorem diff_L {u v : Word r n} (he : letters u = letters v) :
    atom u - atom v ∈ L r n := by
  apply (mem_L _).mpr
  intro s
  change (∑ x with letters x = s, (atom u x - atom v x)) = 0
  rw [sum_sub_distrib]
  change block s (atom u) - block s (atom v) = 0
  rw [block_atom, block_atom, he,sub_self]

theorem tensor_sub (f : Fin n → Fin r → ℤ) (i : Fin n) (a b : Fin r → ℤ) :
    pureTable (update f i (a-b)) = pureTable (update f i a) - pureTable (update f i b) := by
  funext u
  have E (c) : pureTable (update f i c) u =
      c (u i) * ∏ j ∈ univ.erase i, f j (u j) := by
    unfold pureTable
    rw [← mul_prod_erase _ _ (mem_univ i),update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp [E,sub_mul]

theorem tensor_atom (u : Word r n) : pureTable (δ ∘ u) = atom u := by
  funext v
  simp [pureTable,δ,atom,Fintype.prod_ite_zero,← funext_iff]

theorem delta_update (u : Word r n) (i : Fin n) (a : Fin r) :
    update (δ ∘ u) i (δ a) = δ ∘ update u i a := by
  funext j
  by_cases he : j = i <;> simp [he]

def C (u : Word r n) := (Epair r n).mkQ (atom u)

theorem C_eq (u : Word r n) : (Epair r n).mkQ (atom u) = C u := rfl

theorem one_move {u v : Word r n} (i : Fin n) (he : letters u = letters v)
    (ho : ∀ j, j ≠ i → u j = v j) : C u = C v := by
  apply (Submodule.Quotient.eq _).mpr
  apply Submodule.subset_span
  refine ⟨diff_L he,update (δ ∘ u) i (δ (u i) - δ (v i)),?_,?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj,update_self]; exact Or.inr (Or.inr ⟨_,_,rfl⟩)
    rw [update_of_ne hj]
    exact Or.inl ⟨_,rfl⟩
  · have H : update u i (v i) = v := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      rw [update_of_ne hj,ho j hj]
    rw [tensor_sub,delta_update,delta_update,update_eq_self,H,tensor_atom,tensor_atom]

theorem replace_copy (u : Word r n) {i k : Fin n} (ne : k ≠ i) (eq : u k = u i)
    {a : Fin r} (ha : a ∈ letters u) :
    letters (update u i a) = letters u ∧ C (update u i a) = C u := by
  have H : letters (update u i a) = letters u := by
    apply Subset.antisymm
    · intro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      by_cases he : j = i
      · simpa [he] using ha
      rw [update_of_ne he]
      exact mem_image_of_mem u (mem_univ _)
    · intro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      by_cases he : j = i
      · exact mem_image.mpr ⟨k,mem_univ _,by rw [update_of_ne ne,eq,he]⟩
      exact mem_image.mpr ⟨j,mem_univ _,update_of_ne he _ _⟩
  exact ⟨H,one_move i H fun _ hj => update_of_ne hj _ _⟩

theorem perm_letters (u : Word r n) (σ : Perm (Fin n)) :
    letters (u ∘ σ) = letters u := by
  ext a
  simp only [letters,mem_image,mem_univ,true_and,Function.comp_apply]
  exact (σ.surjective.exists (p := fun j => u j = a)).symm

theorem swap_copy (u : Word r n) {i k : Fin n} (ne : k ≠ i) (eq : u k = u i)
    (j : Fin n) : C (u ∘ swap i j) = C u := by
  by_cases hij : i = j
  · simp [hij]
  have A := replace_copy u ne eq (mem_image_of_mem u (mem_univ j))
  refine Eq.trans (one_move j ((perm_letters _ _).trans A.1.symm) ?_) A.2
  intro l hl
  by_cases he : l = i
  · simp [he]
  simp [swap_apply_of_ne_of_ne he hl,he]

theorem swap_repeat (u : Word r n) (hu : ¬ Injective u) (i j : Fin n) :
    C (u ∘ swap i j) = C u := by
  unfold Injective at hu
  push Not at hu
  obtain ⟨a,b,eq,ne⟩ := hu
  by_cases ai : a = i
  · subst a; exact swap_copy u ne.symm eq.symm j
  by_cases aj : a = j
  · subst a; rw [swap_comm]; exact swap_copy u ne.symm eq.symm i
  have A := replace_copy u ne.symm eq.symm (mem_image_of_mem u (mem_univ i))
  have B := swap_copy (update u a (u i)) (i := i) ai
    (by rw [update_self,update_of_ne (Ne.symm ai)]) j
  refine Eq.trans (one_move a ?_ ?_) (B.trans A.2)
  · rw [perm_letters,perm_letters,A.1]
  · intro l hl
    have H : swap i j l ≠ a := by
      rw [swap_apply_def]; split_ifs <;> first | exact Ne.symm aj | exact Ne.symm ai | exact hl
    simp [H]

theorem repeated_class (u v : Word r n) (he : letters u = letters v)
    (hu : (letters u).card < n) : C u = C v := by
  let bad (x : Word r n) := univ.filter fun i => x i ≠ v i
  suffices ∀ k, ∀ x, (bad x).card = k → letters x = letters v → C x = C v from
    this _ u rfl he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk hx
    by_cases h : x = v
    · rw [h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    have step (y : Word r n) (hy : letters y = letters x) (cy : C y = C x)
        (fi : y i = v i) (good : ∀ j, x j = v j → y j = v j) : C x = C v := by
      apply cy.symm.trans
      apply ih _ _ y rfl (hy.trans hx)
      rw [← hk]
      apply card_lt_card
      constructor
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _,mt (good j) (mem_filter.mp hj).2⟩
      · intro h'
        exact (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ i,hi⟩))).2 fi
    by_cases dup : ∃ j, j ≠ i ∧ x j = x i
    · obtain ⟨j,hj,hji⟩ := dup
      have A := replace_copy x hj hji (show v i ∈ letters x by rw [hx]; exact mem_image_of_mem v (mem_univ _))
      apply step _ A.1 A.2 (update_self ..)
      intro l hl
      rw [update_of_ne (show l ≠ i from by rintro rfl; contradiction),hl]
    obtain ⟨j,_,hj⟩ := mem_image.mp (show x i ∈ letters v by rw [← hx]; exact mem_image_of_mem x (mem_univ _))
    have ji : j ≠ i := by rintro rfl; exact hi hj.symm
    have hj' : x j ≠ v j := fun e => dup ⟨j,ji,e.trans hj⟩
    have H : ¬ Injective x := by
      intro I
      rw [he,← hx,letters,card_image_of_injective _ I,card_univ,Fintype.card_fin] at hu
      omega
    have B := swap_repeat x H i j
    have D : ∀ l, x l = v l → (x ∘ swap i j) l = v l := by
      intro l hl
      rw [Function.comp_apply,swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; contradiction),hl]
    -- Place the unique letter at j, which was also mismatched.
    refine B.symm.trans (ih _ ?_ _ rfl ((perm_letters _ _).trans hx))
    rw [← hk]
    apply card_lt_card
    constructor
    · intro l hl
      exact mem_filter.mpr ⟨mem_univ _,mt (D l) (mem_filter.mp hl).2⟩
    · intro h'
      exact (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ j,hj'⟩))).2 (by simp [hj])

section Triple
variable (u : Word r n) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)

def put {α : Type} (x : Fin n → α) (i j k : Fin n) (a b c : α) :=
  update (update (update x i a) j b) k c

def triple (u : Word r n) (i j k : Fin n) (a b c : Fin r → ℤ) :=
  pureTable (put (δ ∘ u) i j k a b c)

include ij ik in
theorem sub_first (a b c d : Fin r → ℤ) :
    triple u i j k (a-b) c d = triple u i j k a c d - triple u i j k b c d := by
  unfold triple put
  simp only [update_comm ij,update_comm ik,tensor_sub]

include jk in
theorem sub_second (a b c d : Fin r → ℤ) :
    triple u i j k a (b-c) d = triple u i j k a b d - triple u i j k a c d := by
  unfold triple put
  simp only [update_comm jk,tensor_sub]

theorem sub_third (i j k : Fin n) (a b c d : Fin r → ℤ) :
    triple u i j k a b (c-d) = triple u i j k a b c - triple u i j k a b d :=
  tensor_sub _ _ _ _

theorem triple_atom (i j k : Fin n) (a b c : Fin r) :
    triple u i j k (δ a) (δ b) (δ c) = atom (put u i j k a b c) := by
  unfold triple put
  rw [delta_update,delta_update,delta_update,tensor_atom]

include ij ik jk
theorem dup_first (a b : Fin r) :
    C (put u i j k a b a) = C (put u i j k b b a) := by
  let v := put u i j k a b a
  have E := replace_copy v ik.symm (by simp [v,put,ij,ik]) (mem_image_of_mem v (mem_univ j))
  have A : update v i (v j) = put u i j k b b a := by
    simp [v,put,jk,update_comm ik.symm,update_comm ij.symm]
  rw [A] at E
  exact E.2.symm

theorem dup_second (a b : Fin r) :
    C (put u i j k a a b) = C (put u i j k a b b) := by
  let v := put u i j k a a b
  have E := replace_copy v ij (by simp [v,put,ij,ik,jk]) (mem_image_of_mem v (mem_univ k))
  have A : update v j (v k) = put u i j k a b b := by
    simp [v,put,update_comm jk.symm]
  rw [A] at E
  exact E.2.symm

theorem dup_third (a b : Fin r) :
    C (put u i j k a b b) = C (put u i j k a b a) := by
  let v := put u i j k a b b
  have E := replace_copy v jk (by simp [v,put,jk]) (mem_image_of_mem v (mem_univ i))
  have A : update v k (v i) = put u i j k a b a := by simp [v,put,ij,ik]
  rw [A] at E
  exact E.2.symm

theorem triangle (a b c : Fin r) :
    C (put u i j k a b c) = C (put u i j k b c a) := by
  let f := put (δ ∘ u) i j k (δ a - δ b) (δ b - δ c) (δ c - δ a)
  have A : pureTable f ∈ Epair r n := by
    apply Submodule.subset_span
    refine ⟨(pure_mem f).mpr ?_,f,?_,rfl⟩
    · intro s
      by_cases ab : bit s a = bit s b
      · exact ⟨i,by simp [f,put,ij,ik,ab]⟩
      by_cases bc : bit s b = bit s c
      · exact ⟨j,by simp [f,put,jk,bc]⟩
      have ca : bit s c = bit s a := by
        unfold bit at *
        split_ifs at * <;> omega
      exact ⟨k,by simp [f,put,ca]⟩
    · intro l
      simp only [f,put,update_apply]
      split_ifs <;> first | exact Or.inr (Or.inr ⟨_,_,rfl⟩) | exact Or.inl ⟨_,rfl⟩
  have H := (Submodule.Quotient.mk_eq_zero _).mpr A
  change (Epair r n).mkQ (triple u i j k (δ a - δ b) (δ b - δ c) (δ c - δ a)) = 0 at H
  simp only [sub_first u ij ik,sub_second u jk,sub_third,triple_atom,map_sub,C_eq] at H
  rw [dup_first u ij ik jk,dup_second u ij ik jk b c,dup_third u ij ik jk a c] at H
  exact sub_eq_zero.mp (by convert H using 1; abel)

theorem swap_adjacent : C (u ∘ swap i j) = C (u ∘ swap j k) := by
  have H := triangle u ij ik jk (u j) (u i) (u k)
  have A : put u i j k (u j) (u i) (u k) = u ∘ swap i j := by
    funext l
    by_cases li : l = i
    · simp [li,put,ij,ik]
    by_cases lj : l = j
    · simp [lj,put,jk]
    simp [put,swap_apply_of_ne_of_ne li lj,li,lj,update_apply]
    rintro rfl; rfl
  have B : put u i j k (u i) (u k) (u j) = u ∘ swap j k := by
    funext l
    by_cases lj : l = j
    · simp [lj,put,jk]
    by_cases lk : l = k
    · simp [lk,put]
    simp [put,swap_apply_of_ne_of_ne lj lk,lj,lk]
  rwa [A,B] at H
end Triple

theorem swap_any (u : Word r n) {i j a b : Fin n} (ij : i ≠ j) (ab : a ≠ b) :
    C (u ∘ swap i j) = C (u ∘ swap a b) := by
  have H (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) :
      C (u ∘ swap i j) = C (u ∘ swap j k) := by
    by_cases h : i = k
    · rw [h,swap_comm]
    exact swap_adjacent u ij h jk
  by_cases ja : j = a
  · subst j; exact H _ _ _ ij ab
  exact (H _ _ _ ij ja).trans (H _ _ _ ja ab)

theorem parity (u : Word r n) {a b : Fin n} (ab : a ≠ b) (σ : Perm (Fin n)) :
    C (u ∘ σ) = if Perm.sign σ = 1 then C u else C (u ∘ swap a b) := by
  have H : C (u ∘ σ) = (if Perm.sign σ = 1 then C u else C (u ∘ swap a b)) ∧
      C ((u ∘ σ) ∘ swap a b) = (if Perm.sign σ = 1 then C (u ∘ swap a b) else C u) := by
    induction σ using Perm.swap_induction_on' with
    | one => simp
    | mul_swap σ i j ne ih =>
      have A : C (u ∘ (σ * swap i j : Perm _)) = C ((u ∘ σ) ∘ swap a b) :=
        swap_any (u ∘ σ) ne ab
      have B : C ((u ∘ (σ * swap i j : Perm _)) ∘ swap a b) = C (u ∘ σ) := by
        rw [swap_any _ ab ne]
        simp [Function.comp_def]
      rw [A,B,ih.1,ih.2,map_mul,Perm.sign_swap ne]
      rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  exact H.1

theorem perm_block (s : Index r n) {M : Type} [AddCommMonoid M] (f : Word r n → M) :
    ∑ u with letters u = s.val, f u = ∑ σ : Perm (Fin n), f (listing s ∘ σ) := by
  symm
  apply sum_bij (fun (σ : Perm (Fin n)) _ => listing s ∘ σ)
  · intro σ _
    simp [list_letters]
  · intro σ _ τ _ he
    exact Equiv.ext fun i => list_inj s (congrFun he i)
  · intro u hu
    have H := (mem_filter.mp hu).2
    have I : Injective u := by
      suffices Set.InjOn u ↑(univ : Finset (Fin n)) from fun i j he => this (mem_univ i) (mem_univ j) he
      apply card_image_iff.mp
      change (letters u).card = _
      rw [H,s.property,card_univ,Fintype.card_fin]
    let g : Fin n → Fin n := fun i =>
      (order s).symm ⟨u i,by rw [← H]; exact mem_image_of_mem u (mem_univ i)⟩
    have G (i) : listing s (g i) = u i := by simp [listing,g]
    have J : Injective g := fun i j he => I (by rw [← G i,← G j,he])
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp J),mem_univ _,funext G⟩
  · intros; rfl

def plus (c : Table r n) (s : Index r n) :=
  ∑ σ : Perm (Fin n), if Perm.sign σ = 1 then c (listing s ∘ σ) else 0

theorem pi_twice {c : Table r n} (hc : c ∈ L r n) (s : Index r n) :
    pi c s = 2 * plus c s := by
  have H := (mem_L _).mp hc s.val
  unfold block at H
  rw [perm_block s] at H
  rw [← sub_zero (2 * _),← H]
  unfold plus
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  ring

def gap (s : Index r n) (a b : Fin n) :=
  atom (listing s) - atom (listing s ∘ swap a b)

theorem gap_L (s : Index r n) (a b : Fin n) : gap s a b ∈ L r n :=
  diff_L (perm_letters _ _).symm

theorem pi_atom (s t : Index r n) (σ : Perm (Fin n)) :
    pi (atom (listing s ∘ σ)) t = if s = t then (Perm.sign σ : ℤ) else 0 := by
  change ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) * atom _ _ = _
  by_cases he : s = t
  · subst t
    have I : Injective (fun τ : Perm (Fin n) => listing s ∘ τ) :=
      fun _ _ h => Equiv.ext fun i => list_inj s (congrFun h i)
    simp [atom,show ∀ τ : Perm (Fin n), listing s ∘ σ = listing s ∘ τ ↔ σ = τ from
      fun _ => I.eq_iff]
  simp only [he,↓reduceIte]
  apply sum_eq_zero
  intro τ _
  have H : listing s ∘ σ ≠ listing t ∘ τ := by
    intro h
    apply he
    exact Subtype.ext (by rw [← list_letters s σ,h,list_letters])
  simp [atom,H]

theorem pi_gap (s t : Index r n) {a b : Fin n} (ab : a ≠ b) :
    pi (gap s a b) t = if s = t then 2 else 0 := by
  have A := pi_atom s t 1
  simp at A
  rw [gap,map_sub,Pi.sub_apply,A,pi_atom,Perm.sign_swap ab]
  split <;> norm_num

theorem two_indices (hn : 2 ≤ n) : ∃ a b : Fin n, a ≠ b :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem block_zero {c : Table r n} (hc : c ∈ L r n) (hp : pi c = 0)
    (hn : 2 ≤ n) (t : Finset (Fin r)) :
    ∑ u with letters u = t, c u • C u = 0 := by
  have B := (mem_L _).mp hc t
  unfold block at B
  by_cases ht : t.card = n
  · let s : Index r n := ⟨t,ht⟩
    obtain ⟨a,b,ab⟩ := two_indices hn
    rw [perm_block s] at B ⊢
    have H : plus c s = 0 := by
      have A := pi_twice hc s
      rw [hp,Pi.zero_apply] at A
      omega
    let x := C (listing s)
    let y := C (listing s ∘ swap a b)
    have E (σ : Perm (Fin n)) : c (listing s ∘ σ) • C (listing s ∘ σ) =
        (if Perm.sign σ = 1 then c (listing s ∘ σ) else 0) • (x-y) +
        c (listing s ∘ σ) • y := by
      rw [parity _ ab]
      split <;> simp [x,y,smul_sub]
    simp_rw [E,sum_add_distrib,← sum_smul]
    unfold plus at H
    rw [H,B,zero_smul,zero_smul,zero_add]
  · by_cases he : ∃ u : Word r n, letters u = t
    · obtain ⟨u,hu⟩ := he
      have hlt : t.card < n := lt_of_le_of_ne (by rw [← hu]; simpa [letters] using
        (card_image_le (s := univ) (f := u))) ht
      rw [← show (∑ v with letters v = t, c v) • C u = 0 by rw [B,zero_smul],sum_smul]
      apply sum_congr rfl
      intro v hv
      have hv' := (mem_filter.mp hv).2
      rw [repeated_class v u (hv'.trans hu.symm) (hv' ▸ hlt)]
    · apply sum_eq_zero
      exact fun u hu => (he ⟨u,(mem_filter.mp hu).2⟩).elim

theorem kernel (hn : 2 ≤ n) : L r n ⊓ LinearMap.ker pi = Epair r n := by
  apply le_antisymm _ (le_inf (pair_le.trans all_le) pi_pair)
  intro c hc
  have A : c = ∑ u, c u • atom u := by
    funext x
    simp [Finset.sum_apply,atom]
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (Epair r n).mkQ c = 0
  rw [A,map_sum]
  simp only [map_smul,C_eq]
  rw [← sum_fiberwise univ letters]
  exact sum_eq_zero fun t _ => block_zero hc.1 (LinearMap.mem_ker.mp hc.2) hn t

def liftGap (a b : Fin n) (v : Exterior r n) := ∑ s, v s • gap s a b

theorem lift_mem (a b : Fin n) (v : Exterior r n) : liftGap a b v ∈ L r n :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (gap_L s a b)

theorem lift_pi {a b : Fin n} (ab : a ≠ b) (v : Exterior r n) :
    pi (liftGap a b v) = (2 : ℤ) • v := by
  funext t
  simp only [liftGap,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,pi_gap _ _ ab,smul_eq_mul]
  simp [mul_comm]

theorem image_L (hn : 2 ≤ n) (v : Exterior r n) :
    (∃ c ∈ L r n, pi c = v) ↔ ∃ z, v = (2 : ℤ) • z := by
  obtain ⟨a,b,ab⟩ := two_indices hn
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨plus c,funext (pi_twice hc)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,lift_mem a b z,lift_pi ab z⟩

def P (u : Word r n) (i j k : Fin n) :=
  put (δ ∘ u) i j k (δ (u i)) (δ (u j) - δ (u k)) (δ (u i) - δ (u j) - δ (u k))

theorem P_mem (u : Word r n) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    pureTable (P u i j k) ∈ Eall r n := by
  apply Submodule.subset_span
  refine ⟨(pure_mem _).mpr ?_,_,fun _ => trivial,rfl⟩
  intro s
  by_cases hi : bit s (u i) = 0
  · exact ⟨i,by simp [P,put,ij,ik,hi]⟩
  by_cases hj : bit s (u j) = bit s (u k)
  · exact ⟨j,by simp [P,put,jk,hj]⟩
  refine ⟨k,?_⟩
  simp only [P,put,update_self,eval_sub,eval_delta]
  unfold bit at *
  split_ifs at * <;> omega

theorem gap_all (s : Index r n) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    gap s j k ∈ Eall r n := by
  let u := listing s
  have H : (Epair r n).mkQ (pureTable (P u i j k)) = C (u ∘ swap j k) - C u := by
    change (Epair r n).mkQ (triple u i j k _ _ _) = _
    simp only [sub_second u jk,sub_third,triple_atom,map_sub,C_eq]
    rw [dup_third u ij ik jk (u i) (u j),dup_third u ij ik jk (u i) (u k)]
    have B : put u i j k (u i) (u k) (u j) = u ∘ swap j k := by
      funext l
      by_cases lj : l = j
      · simp [lj,put,jk]
      by_cases lk : l = k
      · simp [lk,put]
      simp [put,swap_apply_of_ne_of_ne lj lk,lj,lk]
    rw [B,show put u i j k (u i) (u j) (u k) = u by simp [put]]
    abel
  have A : gap s j k + pureTable (P u i j k) ∈ Epair r n := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (Epair r n).mkQ (_ + _) = 0
    rw [map_add,H,gap,map_sub,C_eq,C_eq]
    unfold u
    abel
  simpa using Submodule.sub_mem (Eall r n) (pair_le A) (P_mem u ij ik jk)

theorem all_eq (hn : 3 ≤ n) : Eall r n = L r n := by
  apply le_antisymm all_le
  intro c hc
  obtain ⟨j,k,jk⟩ := two_indices (show 2 ≤ n by omega)
  obtain ⟨i,ij,ik⟩ := Alpha5.spare hn j k
  let z := liftGap j k (plus c)
  have A : z ∈ Eall r n := Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (gap_all s ij ik jk)
  have B : c - z ∈ Epair r n := by
    rw [← kernel (by omega)]
    refine ⟨Submodule.sub_mem _ hc (all_le A),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,show pi z = _ from lift_pi jk (plus c)]
    exact sub_eq_zero.mpr (funext (pi_twice hc))
  simpa using Submodule.add_mem _ (pair_le B) A

theorem eval_one (a : Fin r) (v : Fin r → ℤ) : eval {a} v = v a := by
  simp [eval,bit]

theorem eval_two {a b : Fin r} (ne : a ≠ b) (v : Fin r → ℤ) :
    eval {a,b} v = v a + v b := by
  unfold eval bit
  rw [← sum_subset (subset_univ ({a,b} : Finset _))]
  · simp [ne,ne.symm]
  · intro x _ hx
    simp [hx]

theorem all_two : Eall r 2 = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro c ⟨hc,f,_,rfl⟩
  have H (s) : eval s (f 0) * eval s (f 1) = 0 := by
    obtain ⟨i,hi⟩ := (pure_mem f).mp hc s
    fin_cases i <;> simp_all
  change pureTable f = 0
  funext u
  simp only [pureTable,Fin.prod_univ_two,Pi.zero_apply]
  have A := H {u 0}
  have B := H {u 1}
  rw [eval_one,eval_one] at A B
  by_cases h : u 0 = u 1
  · rwa [← h]
  have D := H {u 0,u 1}
  rw [eval_two h,eval_two h] at D
  by_contra hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [(mul_eq_zero.mp A).resolve_left ha,(mul_eq_zero.mp B).resolve_right hb,
    add_zero,zero_add] at D
  contradiction

/-- The unnormalized integral alternator, one column per full support. -/
def alt (s : Index r n) : Table r n :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • atom (listing s ∘ σ)

def Alt : Exterior r n →ₗ[ℤ] Table r n where
  toFun v := ∑ s, v s • alt s
  map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_sum,smul_smul,smul_eq_mul,RingHom.id_apply]

def H (r n : ℕ) := LinearMap.range (Alt (r := r) (n := n))

theorem sign_sum (hn : 2 ≤ n) : ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) = 0 := by
  obtain ⟨i,j,ne⟩ := two_indices hn
  have E := Equiv.sum_comp (Equiv.mulLeft (swap i j)) (fun σ => (Perm.sign σ : ℤ))
  simp [Perm.sign_swap ne] at E
  omega

theorem alt_L (hn : 2 ≤ n) (s : Index r n) : alt s ∈ L r n := by
  apply (mem_L _).mpr
  intro t
  unfold block alt
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum,show ∀ σ : Perm (Fin n),
    (∑ u with letters u = t, atom (listing s ∘ σ) u) = if s.val = t then 1 else 0
    from fun σ => (block_atom t _).trans (by rw [list_letters])]
  rw [← sum_mul,sign_sum hn,zero_mul]

theorem H_le (hn : 2 ≤ n) : H r n ≤ L r n := by
  rintro _ ⟨v,rfl⟩
  change ∑ s, v s • alt s ∈ L r n
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (alt_L hn s)

theorem pi_alt (s t : Index r n) : pi (alt s) t = if s = t then (n.factorial : ℤ) else 0 := by
  simp only [alt,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,pi_atom,smul_eq_mul]
  have A (σ : Perm (Fin n)) : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  by_cases he : s = t <;> simp [he,A,Fintype.card_perm]

theorem pi_Alt (v : Exterior r n) : pi (Alt v) = (n.factorial : ℤ) • v := by
  funext t
  change pi (∑ s, v s • alt s) t = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,pi_alt,smul_eq_mul]
  simp [mul_comm]

theorem H_disjoint : Disjoint (H r n) (Epair r n) := by
  rw [disjoint_iff_inf_le]
  intro c hc
  obtain ⟨v,hv⟩ := hc.1
  have E := LinearMap.mem_ker.mp (pi_pair hc.2)
  rw [← hv,pi_Alt] at E
  have Z : v = 0 := by
    funext s
    have Hs := congrFun E s
    simpa [Nat.factorial_ne_zero] using Hs
  change c = 0
  rw [← hv,Z,map_zero]

def half : L r n →ₗ[ℤ] Exterior r n where
  toFun c := plus c.val
  map_add' := by
    intro x y
    funext s
    simp only [plus,Submodule.coe_add,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    split <;> simp
  map_smul' := by
    intro a x
    funext s
    simp only [plus,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro σ _
    split <;> simp

theorem half_surj (hn : 2 ≤ n) : Surjective (half (r := r) (n := n)) := by
  intro v
  obtain ⟨a,b,ab⟩ := two_indices hn
  refine ⟨⟨_,lift_mem a b v⟩,?_⟩
  funext s
  have E := congrFun (lift_pi ab v) s
  rw [pi_twice (lift_mem a b v),Pi.smul_apply,smul_eq_mul] at E
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) E

def residue : L r n →ₗ[ℤ] (Index r n → ZMod (n.factorial / 2)) where
  toFun x s := (half x s : ℤ)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem residue_surj (hn : 2 ≤ n) : Surjective (residue (r := r) (n := n)) := by
  intro v
  choose z hz using fun s => ZMod.intCast_surjective (v s)
  obtain ⟨c,hc⟩ := half_surj hn z
  exact ⟨c,funext fun s => by simp [residue,hc,hz]⟩

theorem residue_kernel (hn : 2 ≤ n) :
    (Epair r n ⊔ H r n).comap (L r n).subtype = LinearMap.ker residue := by
  have F : (n.factorial : ℤ) = 2 * ((n.factorial / 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_factorial (by decide) hn)).symm
  ext c
  rw [LinearMap.mem_ker,Submodule.mem_comap,Submodule.subtype_apply,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,⟨z,rfl⟩,he⟩
    funext s
    change ((plus c.val s : ℤ) : ZMod _) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨z s,?_⟩
    have A := pi_twice c.property s
    rw [← he,map_add,LinearMap.mem_ker.mp (pi_pair hx),zero_add,pi_Alt,Pi.smul_apply,
      smul_eq_mul,F,mul_assoc,he] at A
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) A.symm
  · intro he
    have D (s) : ((n.factorial / 2 : ℕ) : ℤ) ∣ plus c.val s :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he s)
    choose z hz using D
    refine ⟨c.val - Alt z,?_, Alt z,⟨z,rfl⟩,sub_add_cancel _ _⟩
    rw [← kernel hn]
    refine ⟨Submodule.sub_mem _ c.property (H_le hn ⟨z,rfl⟩),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,pi_Alt]
    apply sub_eq_zero.mpr
    funext s
    rw [pi_twice c.property,hz,Pi.smul_apply,smul_eq_mul,F,mul_assoc]

def torsionEquiv (hn : 2 ≤ n) :
    (L r n ⧸ (Epair r n ⊔ H r n).comap (L r n).subtype) ≃ₗ[ℤ]
      (Index r n → ZMod (n.factorial / 2)) :=
  (Submodule.quotEquivOfEq _ _ (residue_kernel hn)).trans
    (LinearMap.quotKerEquivOfSurjective residue (residue_surj hn))

/-- Vanishing through order n-1 for every shared channel. -/
def delayed (c : Table r n) := ∀ d < n, ∀ p : Fin (r+1) → ℝ, moment d p c = 0

theorem delayed_alt (s : Index r n) : delayed (alt s) := by
  intro d hd p
  funext b
  let f (i : Fin n) (y : Fin r) := (p y.succ - p 0) ^ ((b i).val+1)
  have E : moment d p (alt s) b = (of fun j i => f i (listing s j)).det := by
    simp only [moment,alt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,
      Int.cast_mul,sum_mul]
    rw [sum_comm,det_apply']
    simp [atom,f]
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := univ) (f := b) (by simpa using hd) (by intro i _; exact mem_univ _)
  rw [E,det_zero_of_column_eq ne (by intro l; simp [f,eq])]
  rfl

theorem H_delayed {c : Table r n} (hc : c ∈ H r n) : delayed c := by
  obtain ⟨v,rfl⟩ := hc
  intro d hd p
  funext b
  change moment d p (∑ s, v s • alt s) b = 0
  simp only [moment,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  simp_rw [mul_assoc,← mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (delayed_alt s d hd p) b)

theorem collapsed_sum {c : Table r n} (hc : delayed c) (x : Word r n)
    (g : Fin r → Fin r) (hg : (letters (g ∘ x)).card < n) :
    ∑ u with letters u ⊆ letters x ∧ g ∘ u = g ∘ x, c u = 0 := by
  let t := letters (g ∘ x)
  let v (a : Fin r) := (a.val : ℝ) + 1
  let p : Fin (r+1) → ℝ := Fin.cases 0 (fun y => if y ∈ letters x then v (g y) else 0)
  let F (y : Fin r) (b : Fin t.card) := (p y.succ - p 0) ^ (b.val+1)
  have I : Injective v := fun i j he => Fin.ext (by exact_mod_cast add_right_cancel he)
  have D (i : Fin n) : ∃ a : Fin t.card → ℝ, ∀ y : Fin r,
      ∑ b, F y b * a b = if y ∈ letters x ∧ g y = g (x i) then 1 else 0 := by
    obtain ⟨a,ha⟩ := interpolate t v I.injOn (g (x i))
      (mem_image_of_mem (g ∘ x) (mem_univ i))
    refine ⟨fun b => a b / v (g (x i)),fun y => ?_⟩
    by_cases hy : y ∈ letters x
    · have gy : g y ∈ t := by
        obtain ⟨j,_,rfl⟩ := mem_image.mp hy
        exact mem_image_of_mem (g ∘ x) (mem_univ j)
      simp only [F,p,Fin.cases_succ,Fin.cases_zero,hy,↓reduceIte,sub_zero,true_and,pow_succ]
      simp_rw [show ∀ b : Fin t.card, v (g y) ^ b.val * v (g y) * (a b / v (g (x i))) =
        v (g y) ^ b.val * a b * (v (g y) / v (g (x i))) from fun b => by ring,
        ← sum_mul,ha _ gy]
      split
      · rename_i he
        rw [he,div_self (by unfold v; positivity),one_mul]
      · simp
    · simp [F,p,hy]
  choose a ha using D
  have E : (∑ u, (c u : ℝ) * ∏ i, ∑ b, F (u i) b * a i b) = 0 := by
    simp_rw [Fintype.prod_sum,prod_mul_distrib,mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun (hc t.card hg p) b) _
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum,Int.cast_zero,← E,sum_filter]
  apply sum_congr rfl
  intro u _
  have K : (letters u ⊆ letters x ∧ g ∘ u = g ∘ x) ↔
      ∀ i, u i ∈ letters x ∧ g (u i) = g (x i) := by
    simp [letters,image_subset_iff,funext_iff,forall_and]
  simp only [ha,Fintype.prod_ite_zero,K,prod_const_one,mul_ite,mul_one,mul_zero]

theorem delayed_inj {c : Table r n} (hc : delayed c) {u : Word r n} (hu : c u ≠ 0) :
    Injective u := by
  by_contra hn
  have H : (letters u).card < n := by
    apply lt_of_le_of_ne (by simpa [letters] using (card_image_le (s := univ) (f := u)))
    intro he
    have I : Set.InjOn u ↑(univ : Finset (Fin n)) :=
      card_image_iff.mp (by simpa [letters] using he)
    exact hn fun i j h => I (mem_univ i) (mem_univ j) h
  have E := collapsed_sum hc u id (by simpa)
  rw [sum_eq_single_of_mem u (by simp)] at E
  · exact hu E
  · intro y hy ne; exact (ne (mem_filter.mp hy).2.2).elim

theorem delayed_skew {c : Table r n} (hc : delayed c) (x : Word r n)
    {i j : Fin n} (ne : i ≠ j) : c (x ∘ swap i j) = -c x := by
  by_cases hx : Injective x
  · let g := update (id : Fin r → Fin r) (x i) (x j)
    have G : g (x i) = g (x j) := by simp [g,hx.eq_iff,ne.symm]
    have K : (letters (g ∘ x)).card < n := by
      apply lt_of_le_of_ne (by simpa [letters] using (card_image_le (s := univ) (f := g ∘ x)))
      intro he
      have I : Set.InjOn (g ∘ x) ↑(univ : Finset (Fin n)) :=
        card_image_iff.mp (by simpa [letters] using he)
      exact ne (I (mem_univ i) (mem_univ j) G)
    have E := collapsed_sum hc x g K
    have H : x ≠ x ∘ swap i j := fun he => ne (hx (by simpa using congrFun he i))
    have T : g ∘ (x ∘ swap i j) = g ∘ x := funext (apply_swap_eq_self
      (show (g ∘ x) i = (g ∘ x) j from G))
    rw [← sum_subset (s₁ := {x,x ∘ swap i j}) (by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simp
      · rw [mem_singleton.mp hu]; simp [perm_letters,T]),sum_pair H] at E
    · omega
    intro y hy hne
    by_contra hcy
    have I := delayed_inj hc hcy
    have A (k) : g (y k) = g (x k) := congrFun (mem_filter.mp hy).2.2 k
    have B (k) (ki : k ≠ i) (kj : k ≠ j) : y k = x k := by
      have Ak := A k
      simp only [g,update_apply,id_eq,hx.eq_iff,ki,↓reduceIte] at Ak
      split at Ak
      · exact (kj (hx Ak.symm)).elim
      exact Ak
    have U : y i = x i ∨ y i = x j := by
      have Ai := A i
      simp [g,update_apply] at Ai
      tauto
    have V : y j = x i ∨ y j = x j := by
      have Aj := (A j).trans G.symm
      simp [g,update_apply] at Aj
      tauto
    apply hne
    rcases U with U|U
    · have V' := V.resolve_left fun he => ne (I (U.trans he.symm))
      apply mem_insert.mpr
      left
      funext k
      by_cases ki : k = i
      · simp [ki,U]
      by_cases kj : k = j
      · simp [kj,V']
      exact B k ki kj
    · have V' := V.resolve_right fun he => ne (I (U.trans he.symm))
      apply mem_insert_of_mem
      apply mem_singleton.mpr
      funext k
      by_cases ki : k = i
      · simp [ki,U]
      by_cases kj : k = j
      · simp [kj,V']
      simp [swap_apply_of_ne_of_ne ki kj,B k ki kj]
  · have A : c x = 0 := Classical.byContradiction fun h => hx (delayed_inj hc h)
    have B : c (x ∘ swap i j) = 0 := by
      by_contra h
      have I := (delayed_inj hc h).comp (swap i j).injective
      exact hx (by simpa [Function.comp_def] using I)
    simp [A,B]

theorem delayed_perm {c : Table r n} (hc : delayed c) (u : Word r n) (σ : Perm (Fin n)) :
    c (u ∘ σ) = (Perm.sign σ : ℤ) * c u := by
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ i j ne ih =>
    change c ((u ∘ σ) ∘ swap i j) = _
    rw [delayed_skew hc _ ne,ih,map_mul,Perm.sign_swap ne]
    simp

theorem delayed_iff (c : Table r n) : delayed c ↔ c ∈ H r n := by
  refine ⟨fun hc => ?_,H_delayed⟩
  refine ⟨fun s => c (listing s),?_⟩
  funext u
  change (∑ s : Index r n, c (listing s) • alt s) u = c u
  simp only [Finset.sum_apply,Pi.smul_apply,alt,smul_eq_mul,mul_sum,← mul_assoc]
  have F (s : Index r n) (σ : Perm (Fin n)) :
      c (listing s) * (Perm.sign σ : ℤ) = c (listing s ∘ σ) := by
    rw [delayed_perm hc,mul_comm]
  simp_rw [F]
  have B (s : Index r n) :
      ∑ σ : Perm (Fin n), c (listing s ∘ σ) * atom (listing s ∘ σ) u =
      if letters u = s.val then c u else 0 := by
    rw [← perm_block s (fun v => c v * atom v u)]
    simp [atom]
  simp_rw [B]
  by_cases he : (letters u).card = n
  · let t : Index r n := ⟨letters u,he⟩
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · simp [t]
    · intro s _ ne
      simp [show letters u ≠ s.val from fun h => ne (Subtype.ext h.symm)]
  · have Z : c u = 0 := by
      by_contra h
      exact he (by simp [letters,card_image_of_injective _ (delayed_inj hc h)])
    simp [Z]
end
end Alpha5.Lattice
