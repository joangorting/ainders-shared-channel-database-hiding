import Alpha5.MinSupport
import Mathlib.GroupTheory.Perm.Fin
namespace Alpha5
open Finset Function Equiv
noncomputable section
variable {m e r n q : ℕ}

theorem two_sum (f : Fin q → ℤ) (hf : ∑ a, f a = 0) {a b : Fin q}
    (ne : a ≠ b) (h : ∀ c, f c ≠ 0 → c = a ∨ c = b) : f b = - f a := by
  rw [← add_sum_erase _ _ (mem_univ a), sum_eq_single b] at hf
  · omega
  · intro c hc hcb
    by_contra hn
    exact hcb ((h c hn).resolve_left (mem_erase.mp hc).1)
  · simp [ne.symm]

def onSupport (m e : ℕ) (w : Table q (m+e)) := ∀ x, w x ≠ 0 → legal m e x

variable (h : m ≤ r)
def code (σ : Perm (Fin (m+1))) (y : Word (r+1) e) : Word (r+1) (m+e) :=
  Fin.append (fun i => Fin.castLE (Nat.succ_le_succ h) (σ i.castSucc)) y

theorem encode {x : Word (r+1) (m+e)} (hx : legal m e x) :
    ∃ σ y, x = code h σ (e := e) y := by
  let f (i : Fin m) : Fin (m+1) := ⟨_, hx.2.1 i⟩
  have I : Injective f := by
    intro i j he
    exact hx.1 (Fin.ext (congrArg (@Fin.val (m+1)) he))
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (s := univ.image f) (t := univ) (by simp [card_image_of_injective _ I])
  let g : Fin (m+1) → Fin (m+1) := Fin.lastCases a f
  have G : Injective g := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [g,I.eq_iff]
    · rename_i j
      exact fun he => (ha (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)).elim
    · rename_i i
      exact fun he => (ha (mem_image.mpr ⟨i,mem_univ _,he⟩)).elim
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp G), fun i => x (Fin.natAdd m i), ?_⟩
  funext i
  cases i using Fin.addCases <;> simp [code,g,f]

theorem head_step {w : ZeroLineSum (r+1) (m+e)} (hw : onSupport m e w.val)
    (σ : Perm (Fin (m+1))) (y : Word (r+1) e) (i : Fin m) :
    w.val (code h (σ * swap i.castSucc (Fin.last m)) y) = - w.val (code h σ y) := by
  let x := code h σ y
  let k := Fin.castAdd e i
  let b := Fin.castLE (Nat.succ_le_succ h) (σ (Fin.last m))
  have E : code h (σ * swap i.castSucc (Fin.last m)) y = update x k b := by
    funext j
    cases j using Fin.addCases with
    | right j => simp [x,code,k,update_of_ne (disjoint_pos j i)]
    | left j =>
      by_cases he : j = i
      · simp [he,x,k,code,b]
      simp [x,code,k,update_of_ne ((Fin.castAdd_injective m e).ne he),
        swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne he) (Fin.castSucc_ne_last j)]
  have ne : x k ≠ b := by simp [x,k,b,code,Fin.castSucc_ne_last]
  rw [E]
  have A := two_sum _ (w.property x k) ne
  rw [update_eq_self] at A
  apply A
  intro c hc
  have L := hw _ hc
  have B := L.2.1 i
  change (update x k c k).val < _ at B
  rw [update_self] at B
  obtain ⟨j,hj⟩ := σ.surjective ⟨c.val,B⟩
  have J : Fin.castLE (Nat.succ_le_succ h) (σ j) = c := by rw [hj]; rfl
  cases j using Fin.lastCases with
  | last => exact Or.inr J.symm
  | cast j =>
    by_cases he : j = i
    · left; simpa [he,x,k,code] using J.symm
    exfalso
    apply he
    apply L.1
    change update x k c (Fin.castAdd e j) = update x k c k
    rw [update_self,update_of_ne ((Fin.castAdd_injective m e).ne he)]
    simpa [x,code] using J

theorem sign_steps {w : ZeroLineSum (r+1) (m+e)} (hw : onSupport m e w.val)
    (σ : Perm (Fin (m+1))) (y : Word (r+1) e) :
    w.val (code h σ y) = (Perm.sign σ : ℤ) * w.val (code h 1 y) := by
  have S (τ : Perm (Fin (m+1))) (a : Fin (m+1)) (ha : a ≠ Fin.last m) :
      w.val (code h (τ * swap a (Fin.last m)) y) = - w.val (code h τ y) := by
    cases a using Fin.lastCases with
    | last => contradiction
    | cast i => exact head_step h hw τ y i
  induction σ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ a b ne ih =>
    suffices w.val (code h (τ * swap a b) y) = -w.val (code h τ y) by
      rw [this,ih,map_mul,Perm.sign_swap ne]; simp
    by_cases ha : a = Fin.last m
    · rw [ha,swap_comm]; exact S τ b (ha ▸ ne.symm)
    by_cases hb : b = Fin.last m
    · rw [hb]; exact S τ a ha
    rw [← swap_mul_swap_mul_swap hb ne.symm, swap_comm (Fin.last m) a,
      ← mul_assoc, ← mul_assoc, S _ _ ha, S _ _ hb, S _ _ ha]
    simp

theorem tail_step {w : ZeroLineSum (r+1) (m+e)} (hw : onSupport m e w.val)
    (y : Word (r+1) e) (i : Fin e) (hy : (y i).val < 2) :
    |w.val (code h 1 (update y i 0))| = |w.val (code h 1 y)| := by
  by_cases he : y i = 0
  · rw [← he,update_eq_self]
  let x := code h 1 y
  let k := Fin.natAdd m i
  have E : code h 1 (update y i 0) = update x k 0 := by
    funext j
    cases j using Fin.addCases with
    | left j => simp [x,k,code,update_of_ne (disjoint_pos i j).symm]
    | right j =>
      by_cases hj : j = i
      · simp [k,code,hj]
      simp [x,k,code,hj]
  have A := two_sum _ (w.property x k) (show x k ≠ 0 by simpa [k,x,code] using he)
  rw [update_eq_self] at A
  rw [E,A,abs_neg]
  intro c hc
  have H := (hw _ hc).2.2 i
  change (update x k c k).val < _ at H
  rw [update_self] at H
  simp only [x,k,code,Fin.append_right,Fin.ext_iff,Fin.val_zero]
  have : (y i).val ≠ 0 := fun h' => he (Fin.ext h')
  omega

theorem abs_constant {w : ZeroLineSum (r+1) (m+e)} (hw : onSupport m e w.val)
    {x : Word (r+1) (m+e)} (hx : legal m e x) :
    |w.val x| = |w.val (code h 1 0)| := by
  obtain ⟨σ,y,rfl⟩ := encode h hx
  have A : |w.val (code h σ y)| = |w.val (code h 1 y)| := by
    rw [sign_steps h hw σ y]
    rcases Int.units_eq_one_or (Perm.sign σ) with H|H <;> simp [H]
  rw [A]
  have B (s : Finset (Fin e)) :
      |w.val (code h 1 (fun i => if i ∈ s then 0 else y i))| = |w.val (code h 1 y)| := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [show (fun j => if j ∈ insert i s then 0 else y j) =
        update (fun j => if j ∈ s then 0 else y j) i 0 by
          funext j; by_cases he : j = i <;> simp [he],tail_step h hw,ih]
      simpa [hi,code] using hx.2.2 i
  simpa [Pi.zero_def] using (B univ).symm

variable (hm : 0 < m)
/-- Append the omitted letter to the first block. The resulting permutation
determines the sign, with one e₀ - e₁ factor per tail coordinate. -/
theorem ext_sign (σ : Perm (Fin (m+1))) (y : Word (r+1) e) :
    (w_ext hm h e).val (code h σ y) =
      (Perm.sign σ : ℤ) * ∏ i, -contrast (firstLetter hm h) (y i) := by
  have H : onSupport m e (w_ext hm h e).val := fun _ => ext_legal hm h e
  have E := sign_steps h H (finRotate (m+1)) y
  have R (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
    Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))
  have M : (Matrix.of fun j i : Fin m => contrast (Fin.castLE h j)
      ((Fin.castLE h i).succ)) = 1 := by
    ext j i
    simp [contrast,Matrix.one_apply,eq_comm]
  rw [ext_det,sign_finRotate] at E
  simp only [code,Fin.append_left,Fin.append_right,R,Fin.castLE_succ,M,Matrix.det_one,
    mul_one,Nat.add_sub_cancel,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,pow_add,
    mul_assoc] at E
  rw [sign_steps h H σ y]
  simp_rw [← neg_one_mul (contrast _ _),prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact congrArg ((Perm.sign σ : ℤ) * ·) (mul_left_cancel₀
    (show (-1 : ℤ)^m ≠ 0 by simp) E.symm)

theorem ext_unit {j : Word (r+1) (m+e)} (hj : (w_ext hm h e).val j = 1)
    (x : Word (r+1) (m+e)) :
    (w_ext hm h e).val x = 0 ∨ (w_ext hm h e).val x = 1 ∨ (w_ext hm h e).val x = -1 := by
  by_cases hx : (w_ext hm h e).val x = 0
  · exact Or.inl hx
  have H : onSupport m e (w_ext hm h e).val := fun _ => ext_legal hm h e
  have A := (abs_constant h H (H x hx)).trans
    (abs_constant h H (H j (by omega))).symm
  rw [hj,abs_one,abs_eq (by decide : (0 : ℤ) ≤ 1)] at A
  exact Or.inr A

theorem rigidity {j : Word (r+1) (m+e)} (hj : (w_ext hm h e).val j = 1)
    (w : ZeroLineSum (r+1) (m+e)) (hw : onSupport m e w.val) :
    w = w.val j • w_ext hm h e := by
  let D := w - w.val j • w_ext hm h e
  have H : onSupport m e D.val := by
    intro x hx
    by_contra he
    have A := mt (hw x) he
    have B := mt (ext_legal hm h e (x := x)) he
    simp [D,not_ne_iff.mp A,not_ne_iff.mp B] at hx
  have J : D.val j = 0 := by simp [D,hj]
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext x
  change D.val x = 0
  by_contra hx
  have A := (abs_constant h H (H x hx)).trans
    (abs_constant h H (ext_legal hm h e (x := j) (by omega))).symm
  simp [J,hx] at A

theorem spare (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by have := card_insert_le i {j}; simp at this; simpa using this.trans_lt hn)
  exact ⟨k,by simpa using hk⟩

theorem forced (hn : 3 ≤ m+e) (x : Word q (m+e))
    (H : ∀ i, ∃ a, legal m e (update x i a)) : legal m e x := by
  refine ⟨?_,?_,?_⟩
  · intro i j he
    obtain ⟨k,hi,hj⟩ := spare hn (Fin.castAdd e i) (Fin.castAdd e j)
    obtain ⟨a,ha⟩ := H k
    apply ha.1
    simpa [update_of_ne hi.symm,update_of_ne hj.symm] using he
  · intro i
    obtain ⟨k,hi,_⟩ := spare hn (Fin.castAdd e i) (Fin.castAdd e i)
    obtain ⟨a,ha⟩ := H k
    simpa [update_of_ne hi.symm] using ha.2.1 i
  · intro i
    obtain ⟨k,hi,_⟩ := spare hn (Fin.natAdd m i) (Fin.natAdd m i)
    obtain ⟨a,ha⟩ := H k
    simpa [update_of_ne hi.symm] using ha.2.2 i

def X (w : Table q n) (j : Word q n) (t : ℕ) : Table q n :=
  fun x => max (w x) 0 + if x = j then (t : ℤ) else 0
def Y (w : Table q n) (j : Word q n) (t : ℕ) := X (-w) j t

theorem XY (w : Table q n) (j : Word q n) (t : ℕ) : X w j t - Y w j t = w := by
  funext x
  simp [X,Y]

theorem opposite (w : ZeroLineSum q n) {x : Word q n} (hx : 0 < w.val x) (i : Fin n) :
    ∃ a, a ≠ x i ∧ w.val (update x i a) < 0 := by
  by_contra! h
  have E := w.property x i
  rw [← add_sum_erase _ _ (mem_univ (x i)),update_eq_self] at E
  have A : 0 ≤ ∑ a ∈ univ.erase (x i), w.val (update x i a) :=
    sum_nonneg fun a ha => h a (mem_erase.mp ha).1
  omega

theorem fiber (hn : 3 ≤ m+e) {j : Word (r+1) (m+e)} (hj : (w_ext hm h e).val j = 1)
    (t : ℕ) (T : Table (r+1) (m+e)) :
    ((∀ x, 0 ≤ T x) ∧ (X (w_ext hm h e).val j t - T) ∈ ZeroLineSum (r+1) (m+e)) ↔
      T = X (w_ext hm h e).val j t ∨ T = Y (w_ext hm h e).val j t := by
  let w := w_ext hm h e
  constructor
  · rintro ⟨ht,hd⟩
    let D : ZeroLineSum (r+1) (m+e) := ⟨X w.val j t - T,hd⟩
    have H : onSupport m e D.val := by
      intro x hx
      apply forced hn
      intro i
      by_contra! he
      have A (a) : X w.val j t (update x i a) = 0 := by
        have Z : w.val (update x i a) = 0 := by
          by_contra hz
          exact he a (ext_legal hm h e hz)
        have ne : update x i a ≠ j := fun eq => by rw [eq] at Z; exact one_ne_zero (hj.symm.trans Z)
        simp [X,Z,ne]
      have B := D.property x i
      change ∑ a, (X w.val j t (update x i a) - T (update x i a)) = 0 at B
      simp only [A,zero_sub,sum_neg_distrib,neg_eq_zero] at B
      have C := (sum_eq_zero_iff_of_nonneg (fun a _ => ht (update x i a))).mp B (x i) (mem_univ _)
      have F := A (x i)
      rw [update_eq_self] at C F
      exact hx (sub_eq_zero.mpr (F.trans C.symm))
    have R (x) : X w.val j t x - T x = D.val j * w.val x :=
      congrArg (fun z : ZeroLineSum (r+1) (m+e) => z.val x) (rigidity h hm hj D H)
    let i : Fin (m+e) := ⟨0,by omega⟩
    obtain ⟨a,ha,ha'⟩ := opposite w (x := j) (by rw [show w.val j = 1 from hj]; decide) i
    let y := update j i a
    obtain ⟨k,hk,_⟩ := spare hn i i
    obtain ⟨b,_,hb⟩ := opposite (-w) (x := y) (neg_pos.mpr ha') k
    let z := update y k b
    have ny : y ≠ j := fun he => ha (by simpa [y] using congrFun he i)
    have nz : z ≠ j := fun he => ha (by simpa [z,y,update_of_ne hk.symm] using congrFun he i)
    have A := R y
    have B := R z
    change w.val y < 0 at ha'
    change -w.val z < 0 at hb
    have UY : w.val y = -1 := by have := ext_unit h hm hj y; unfold w at *; omega
    have UZ : w.val z = 1 := by have := ext_unit h hm hj z; unfold w at *; omega
    simp [X,ny,UY] at A
    simp [X,nz,UZ] at B
    have C : D.val j = 0 ∨ D.val j = 1 := by have := ht y; have := ht z; omega
    rcases C with C|C
    · left; funext x; exact (sub_eq_zero.mp (by simpa [C] using R x)).symm
    · right; funext x
      have E := R x
      rw [C,one_mul] at E
      change T x = Y w.val j t x
      have F : X w.val j t x - Y w.val j t x = w.val x := congrFun (XY w.val j t) x
      omega
  · rintro (rfl|rfl)
    · exact ⟨fun x => by unfold X; split <;> omega, by simp⟩
    · exact ⟨fun x => by unfold Y X; split <;> omega, by rw [XY]; exact w.property⟩

def weightDen (T : Table q n) := ∏ x, (T x).toNat.factorial

theorem factorial_weight {j : Word (r+1) (m+e)} (hj : (w_ext hm h e).val j = 1) (t : ℕ) :
    weightDen (X (w_ext hm h e).val j t) = (t+1) * weightDen (Y (w_ext hm h e).val j t) := by
  unfold weightDen
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun x =>
    (Y (w_ext hm h e).val j t x).toNat.factorial) (mem_univ j)]
  have A : (X (w_ext hm h e).val j t j).toNat = t+1 := by simp [X,hj]; omega
  have B : (Y (w_ext hm h e).val j t j).toNat = t := by simp [Y,X,hj]
  rw [A,B,Nat.factorial_succ,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro x hx
  rcases ext_unit h hm hj x with H|H|H <;> norm_num [X,Y,(mem_erase.mp hx).1,H]
end
end Alpha5
