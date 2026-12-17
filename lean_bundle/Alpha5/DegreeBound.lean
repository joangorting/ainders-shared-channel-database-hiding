import Alpha5.Basic
namespace Alpha5
open Finset Function Matrix Equiv
noncomputable section
variable {r n d m e : ℕ}

theorem separate (c : Table r n) (x : Word r n) (hx : c x ≠ 0)
    (F : Fin n → Fin r → Fin d → ℝ)
    (h : ∀ i, ∃ a : Fin d → ℝ, ∀ u, c u ≠ 0 →
      ∑ b, F i (u i) b * a b = if u i = x i then 1 else 0) :
    (fun b : Word d n => ∑ u, (c u : ℝ) * ∏ i, F i (u i) (b i)) ≠ 0 := by
  choose a ha using h
  intro H
  have E : (c x : ℝ) = ∑ u, (c u : ℝ) * ∏ i, ∑ b, F i (u i) b * a i b := by
    rw [sum_eq_single x]
    · simp [ha _ x hx]
    · intro u _ hu
      by_cases hc : c u = 0
      · simp [hc]
      obtain ⟨i, hi⟩ := not_forall.mp (mt funext hu)
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [ha i u hc, hi]))
    · simp
  simp_rw [Fintype.prod_sum, prod_mul_distrib, mul_sum, ← mul_assoc] at E
  rw [sum_comm] at E
  have Z (b : Word d n) : ∑ u, (c u : ℝ) * ∏ i, F i (u i) (b i) = 0 := congrFun H b
  simp_rw [← sum_mul, Z, zero_mul, sum_const_zero] at E
  exact Int.cast_ne_zero.mpr hx E

theorem interpolate (s : Finset (Fin r)) (v : Fin r → ℝ) (hv : Set.InjOn v s)
    (x : Fin r) (hx : x ∈ s) :
    ∃ a : Fin s.card → ℝ, ∀ y ∈ s,
      ∑ b, v y ^ b.val * a b = if y = x then 1 else 0 := by
  let g := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let V := vandermonde (fun i => v (g.symm i).val)
  have D : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr
    fun i j h => g.symm.injective (Subtype.ext (hv (g.symm i).property (g.symm j).property h)))
  refine ⟨fun b => V⁻¹ b (g ⟨x,hx⟩), fun y hy => ?_⟩
  have E := congrArg (fun M : Matrix _ _ ℝ => M (g ⟨y,hy⟩) (g ⟨x,hx⟩)) (mul_nonsing_inv V D)
  simpa [mul_apply, V, vandermonde_apply, one_apply] using E

theorem sharp_upper (hr : 2 ≤ r) (hn : 2 ≤ n) (w : ZeroLineSum (r+1) n) (hw : w ≠ 0) :
    ∃ d, 1 ≤ d ∧ d ≤ min n r ∧ ∃ p : Fin (r+1) → ℝ,
      (∀ i, 0 < p i ∧ p i < 1) ∧ U d p w ≠ 0 := by
  have H : reduce w ≠ 0 := fun h => hw (reduce_injective (show reduce w = reduce 0 from h))
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext H)
  let s := univ.image x
  have hs : s.Nonempty := ⟨_, mem_image_of_mem x (mem_univ (⟨0, by omega⟩ : Fin n))⟩
  let v : Fin r → ℝ := fun i => (i.val + 1 : ℝ) / (2 * (r + 1 : ℝ))
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have vp (i) : 0 < v i := by unfold v; positivity
  have vl (i : Fin r) : v i < 1/2 := by
    have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    unfold v
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let p : Fin (r+1) → ℝ := Fin.cases (1/2) (fun i => if i ∈ s then 1/2 + v i else 1/2)
  refine ⟨s.card, card_pos.mpr hs, le_min (by simpa using (card_image_le (s := univ) (f := x)))
    (by simpa using s.card_le_univ), p, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => norm_num [p]
    | succ i =>
      simp only [p, Fin.cases_succ]
      split <;> constructor <;> linarith [vp i, vl i]
  · have inj : Injective v := by
      intro i j h
      have hh := (div_left_inj' (show (2 * (r + 1 : ℝ)) ≠ 0 by positivity)).mp h
      exact Fin.ext (by exact_mod_cast add_right_cancel hh)
    apply separate (reduce w) x hx (fun _ y b => (p y.succ - p 0) ^ (b.val + 1))
    intro i
    obtain ⟨a,ha⟩ := interpolate s v inj.injOn (x i) (mem_image_of_mem x (mem_univ i))
    refine ⟨fun b => a b / v (x i), fun u _ => ?_⟩
    by_cases h : u i ∈ s
    · simp only [p, Fin.cases_succ, Fin.cases_zero, h, ↓reduceIte, add_sub_cancel_left, pow_succ]
      simp_rw [show ∀ b, v (u i) ^ (b : Fin s.card).val * v (u i) * (a b / v (x i)) =
        v (u i) ^ b.val * a b * (v (u i) / v (x i)) from fun b => by ring,
        ← sum_mul, ha _ h]
      split
      · rename_i he
        rw [he, div_self (vp _).ne', one_mul]
      · simp
    · have ne : u i ≠ x i := fun he => h (he ▸ mem_image_of_mem x (mem_univ i))
      simp [p, h, ne]

section Witness
variable (hm : 0 < m) (h : m ≤ r) (e : ℕ)

def firstLetter : Fin r := ⟨0, hm.trans_le h⟩
include hm h in
theorem first_eq : firstLetter hm h = Fin.castLE h ⟨0,hm⟩ := rfl

def permWord (σ : Perm (Fin m)) : Word r (m+e) :=
  Fin.append (fun i => Fin.castLE h (σ i)) (fun _ => firstLetter hm h)

def extC : Table r (m+e) := fun u =>
  ∑ σ : Perm (Fin m), if permWord hm h e σ = u then
    (-1 : ℤ)^(m+e) * (Perm.sign σ : ℤ) else 0

def w_ext := expand (extC hm h e)

theorem ext_nonzero : w_ext hm h e ≠ 0 := by
  intro H
  have E := congrFun (show extC hm h e = 0 from
    (reduce_expand _).symm.trans (congrArg reduce H)) (permWord hm h e 1)
  have I : Injective (permWord hm h e) := by
    intro σ τ he
    apply Equiv.ext; intro i
    exact Fin.castLE_injective h (by simpa [permWord] using congrFun he (Fin.castAdd e i))
  simp [extC, I.eq_iff] at E

theorem ext_contract {R : Type} [CommRing R] (f : Fin (m+e) → Fin r → R) :
    (∑ u, (extC hm h e u : R) * ∏ i, f i (u i)) =
    (-1 : R)^(m+e) * (of fun j i : Fin m => f (Fin.castAdd e i) (Fin.castLE h j)).det *
      ∏ i : Fin e, f (Fin.natAdd m i) (firstLetter hm h) := by
  simp only [extC, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, det_apply', of_apply,
    mul_sum, sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_add]
  simp only [permWord, Fin.append_left, Fin.append_right]
  ring

theorem ext_low (p : Fin (r+1) → ℝ) (hd : d < m) : U d p (w_ext hm h e) = 0 := by
  funext b
  simp only [U, w_ext, reduce_expand, moment, Pi.zero_apply]
  rw [ext_contract hm h e (fun i y => (p y.succ - p 0) ^ ((b i).val+1))]
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := univ) (f := fun i : Fin m => b (Fin.castAdd e i))
    (by simpa using hd) (by intro i _; exact mem_univ _)
  rw [det_zero_of_column_eq ne (by intro k; simp [eq]), mul_zero, zero_mul]

theorem ext_high (p : Fin (r+1) → ℝ)
    (hp : Injective (p ∘ Fin.castLE (Nat.succ_le_succ h))) :
    U m p (w_ext hm h e) ≠ 0 := by
  let b : Word m (m+e) := Fin.append id (fun _ => ⟨0,hm⟩)
  let v : Fin m → ℝ := fun i => p (Fin.castLE h i).succ - p 0
  have nz (i) : v i ≠ 0 := sub_ne_zero.mpr (fun he =>
    Fin.succ_ne_zero i (hp (show (p ∘ Fin.castLE (Nat.succ_le_succ h)) i.succ =
      (p ∘ Fin.castLE (Nat.succ_le_succ h)) 0 from he)))
  have inj : Injective v := fun i j he => Fin.succ_injective _
    (hp (show (p ∘ Fin.castLE (Nat.succ_le_succ h)) i.succ =
      (p ∘ Fin.castLE (Nat.succ_le_succ h)) j.succ from sub_left_injective he))
  intro H
  have E := congrFun H b
  simp only [U, w_ext, reduce_expand, moment, Pi.zero_apply] at E
  rw [ext_contract hm h e (fun i y => (p y.succ - p 0) ^ ((b i).val+1))] at E
  have D := det_mul_column v (vandermonde v)
  simp only [vandermonde_apply] at D
  simp only [b, Fin.append_left, id_eq, Fin.append_right, Fin.val_mk, zero_add, pow_zero, mul_one,
    first_eq hm h, pow_succ', ← show ∀ i, v i = p (Fin.castLE h i).succ - p 0 from fun _ => rfl,
    D] at E
  exact (mul_ne_zero (mul_ne_zero (show (-1 : ℝ)^(m+e) ≠ 0 by simp) (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => nz i)
    (det_vandermonde_ne_zero_iff.mpr inj))) (prod_ne_zero_iff.mpr fun _ _ => nz ⟨0,hm⟩)) E
end Witness

namespace Fixed
def p : Fin 4 → ℝ := ![1/5,2/5,3/5,4/5]
def u : Fin 4 → ℤ := ![-1,3,-3,1]
def v : Fin 4 → ℤ := ![1,-1,0,0]
def w : ZeroLineSum 4 2 :=
  ⟨pureTable ![u,v] - pureTable ![v,u], Submodule.sub_mem _
    (pure_zero _ (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_four,u,v]))
    (pure_zero _ (by intro i; fin_cases i <;> norm_num [Fin.sum_univ_four,u,v]))⟩

theorem formula (b : Word d 2) :
    U d p w b =
      3 * ((2/5 : ℝ)^((b 0).val+1) * (1/5 : ℝ)^((b 1).val+1) -
      (1/5 : ℝ)^((b 0).val+1) * (2/5 : ℝ)^((b 1).val+1)) +
      (1/5 : ℝ)^((b 0).val+1) * (3/5 : ℝ)^((b 1).val+1) -
      (3/5 : ℝ)^((b 0).val+1) * (1/5 : ℝ)^((b 1).val+1) := by
  let g : (Fin 3 × Fin 3) ≃ Word 3 2 :=
    ⟨fun z => ![z.1,z.2], fun x => (x 0,x 1), by intro z; simp,
      by intro x; funext i; fin_cases i <;> simp⟩
  unfold U moment
  rw [← g.sum_comp]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, reduce, w, pureTable, Fin.prod_univ_two,
    g, u, v, p]
  ring

theorem counterexample : U 1 p w = 0 ∧ U 2 p w = 0 ∧ U 3 p w ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · funext b
    rw [formula]
    have h := Subsingleton.elim (b 0) (b 1)
    rw [h]
    norm_num
  · funext b
    rw [formula]
    generalize b 0 = i
    generalize b 1 = j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro H
    have E := congrFun H ![0,2]
    rw [formula] at E
    norm_num at E
end Fixed
end
end Alpha5
