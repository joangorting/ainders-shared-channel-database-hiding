import Alpha5.PaschObstruction
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factors

namespace Alpha5
open Finset Function Matrix
noncomputable section
variable {q n r d m e : ℕ}

structure ChannelR (q r : ℕ) where
  K : Fin q → Fin r → ℝ
  nonneg : ∀ i j, 0 ≤ K i j
  rows : ∀ i, ∑ j, K i j = 1

def interiorR (K : ChannelR q r) := ∀ i j, 0 < K.K i j

def rowMonomial (K : Fin q → Fin r → ℝ) (b : Word r d) (z : Fin q) := ∏ j, K z (b j)

def tensorR (d : ℕ) (K : ChannelR q r) (w : Table q n) (y : Fin d → Word r n) :=
  ∑ x, (w x : ℝ) * ∏ j, ∏ i, K.K (x i) (y j i)

theorem tensorR_iff (K : ChannelR q r) (w : Table q n) :
    tensorR d K w = 0 ↔ ∀ b : Fin n → Word r d,
      contract w (fun i => rowMonomial K.K (b i)) = 0 := by
  have E (y : Fin d → Word r n) :
      tensorR d K w y = contract w (fun i => rowMonomial K.K (fun j => y j i)) :=
    sum_congr rfl fun _ _ => by unfold rowMonomial; rw [prod_comm]
  constructor
  · intro h b
    exact (E (fun j i => b i j)).symm.trans (congrFun h _)
  · intro h
    funext y
    exact (E y).trans (h _)

theorem monomial_change (w : Table q n) (K L : Fin q → Fin r → ℝ)
    (a : Fin r → Fin r → ℝ) (ha : ∀ z j, L z j = ∑ k, K z k * a j k)
    (h : ∀ b : Fin n → Word r d, contract w (fun i => rowMonomial K (b i)) = 0)
    (b : Fin n → Word r d) : contract w (fun i => rowMonomial L (b i)) = 0 := by
  have E (i : Fin n) (z : Fin q) : rowMonomial L (b i) z =
      ∑ v : Word r d, rowMonomial K v z * ∏ j, a (b i j) (v j) := by
    simp only [rowMonomial, ha, Fintype.prod_sum, prod_mul_distrib]
  simp_rw [show ∀ i, rowMonomial L (b i) = _ from fun i => funext (E i)]
  exact contract_linear w (rowMonomial K) _ h

/-- Output zero pads a monomial of degree at most d in the other r-1 coordinates. -/
def padded (K : ChannelR q (r+1)) (z : Fin q) : Fin (r+1) → ℝ :=
  Fin.cases 1 (fun j => K.K z j.succ)

theorem tensorR_polynomial (K : ChannelR q (r+1)) (w : Table q n) :
    tensorR d K w = 0 ↔ ∀ b : Fin n → Word (r+1) d,
      contract w (fun i => rowMonomial (padded K) (b i)) = 0 := by
  rw [tensorR_iff]
  constructor
  · apply monomial_change w K.K (padded K)
      (Fin.cases (fun _ => 1) (fun j k => if k = j.succ then 1 else 0))
    intro z j
    cases j using Fin.cases <;> simp [padded, K.rows]
  · apply monomial_change w (padded K) K.K
      (Fin.cases (Fin.cases 1 (fun _ => -1)) (fun j k => if k = j.succ then 1 else 0))
    intro z j
    cases j using Fin.cases with
    | zero =>
      have h := K.rows z
      rw [Fin.sum_univ_succ] at h
      simp [Fin.sum_univ_succ, padded]
      linarith
    | succ j => simp [padded]

/-- Each slot may use an arbitrary linear combination of padded monomials. -/
theorem tensorR_polynomial_span (K : ChannelR q (r+1)) (w : Table q n) :
    tensorR d K w = 0 ↔ ∀ a : Fin n → Word (r+1) d → ℝ,
      contract w (fun i z => ∑ b, rowMonomial (padded K) b z * a i b) = 0 := by
  rw [tensorR_polynomial]
  constructor
  · exact fun h a => contract_linear w (rowMonomial (padded K)) a h
  · intro h b
    simpa using h (fun i v => if v = b i then 1 else 0)

def pattern (b : Word r d) : Sym (Fin r) d :=
  ⟨↑(List.ofFn b), by simp⟩

theorem pattern_surjective : Surjective (pattern (r := r) (d := d)) := by
  rintro ⟨s,hs⟩
  subst d
  let l := s.toList
  have H (l : List (Fin r)) : ∃ b : Word r l.length, (↑(List.ofFn b) : Multiset (Fin r)) = ↑l :=
    ⟨l.get, by rw [List.ofFn_get]⟩
  have h := H l
  have aux (k : ℕ) (hk : k = s.card) (h : ∃ b : Word r k, (↑(List.ofFn b) : Multiset (Fin r)) = s) : ∃ b, pattern b = (⟨s,rfl⟩ : Sym (Fin r) s.card) := by
    subst k
    obtain ⟨b,hb⟩ := h
    exact ⟨b, Sym.ext hb⟩
  apply aux l.length (Multiset.length_toList s)
  simpa only [l, Multiset.coe_toList] using h

theorem pattern_prod {M : Type} [CommMonoid M] (b : Word r d) (f : Fin r → M) :
    ((pattern b).val.map f).prod = ∏ j, f (b j) := by
  simp [pattern, Multiset.map_coe, List.map_ofFn, List.prod_ofFn, comp_def]

theorem pattern_count (hr : 1 ≤ r) :
    Fintype.card (Sym (Fin r) d) = (d+r-1).choose (r-1) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show r+d-1 = d+(r-1) by omega,
    show d+r-1 = d+(r-1) by omega, Nat.choose_symm_add]

theorem threshold_exists (q n : ℕ) (hr : 2 ≤ r) :
    ∃ d : ℕ, 1 ≤ d ∧ min n (q-1) < (d+r-1).choose (r-1) := by
  refine ⟨n+1, by omega, ?_⟩
  rw [show n+1+r-1 = n+1+(r-1) by omega, ← Nat.choose_symm_add]
  have h := Nat.choose_le_choose (n+1) (show n+1+1 ≤ n+1+(r-1) by omega)
  rw [Nat.choose_symm_add, Nat.choose_one_right] at h
  omega

def D_star (q n r : ℕ) := if h : 2 ≤ r then Nat.find (threshold_exists q n h) else 0

theorem D_star_spec (q n : ℕ) (hr : 2 ≤ r) :
    1 ≤ D_star q n r ∧ min n (q-1) < (D_star q n r+r-1).choose (r-1) := by
  rw [D_star, dite_eq_left hr]
  exact Nat.find_spec (threshold_exists q n hr)

theorem D_star_min (hr : 2 ≤ r) (hd : 1 ≤ d) (h : d < D_star q n r) :
    (d+r-1).choose (r-1) ≤ min n (q-1) := by
  rw [D_star, dite_eq_left hr] at h
  exact le_of_not_gt fun H => Nat.find_min (threshold_exists q n hr) h ⟨hd,H⟩

/-- The nonconstant padded monomials index at most N-1 distinct columns. -/
theorem extR_low (hm : 0 < m) (h : m ≤ q) (e : ℕ) (K : ChannelR (q+1) (r+1))
    (hd : (d+r).choose r ≤ m) : tensorR d K (w_ext hm h e).val = 0 := by
  classical
  apply (tensorR_polynomial _ _).mpr
  intro b
  rw [contract_reduce, w_ext, reduce_expand]
  let f (i : Fin (m+e)) (z : Fin q) :=
    rowMonomial (padded K) (b i) z.succ - rowMonomial (padded K) (b i) 0
  rw [ext_contract hm h e f]
  let B (i : Fin m) := pattern (b (Fin.castAdd e i))
  have E (u v : Word (r+1) d) (he : pattern u = pattern v) (z : Fin (q+1)) :
      rowMonomial (padded K) u z = rowMonomial (padded K) v z := by
    unfold rowMonomial
    rw [← pattern_prod u (padded K z), ← pattern_prod v (padded K z), he]
  let c : Word (r+1) d := fun _ => 0
  by_cases hz : ∃ i, B i = pattern c
  · obtain ⟨i,hi⟩ := hz
    rw [det_eq_zero_of_column_eq_zero i, mul_zero, zero_mul]
    intro k
    simp only [of_apply, f, E _ c hi]
    simp [rowMonomial,c,padded]
  push Not at hz
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := univ) (t := univ.erase (pattern c)) (f := B)
    (by rw [card_erase_of_mem (mem_univ _), card_univ, pattern_count (by omega),
          card_univ, Fintype.card_fin]; simp only [Nat.add_succ_sub_one,Nat.succ_sub_one]; omega)
    (fun i _ => mem_erase.mpr ⟨hz i,mem_univ _⟩)
  rw [det_zero_of_column_eq ne, mul_zero, zero_mul]
  intro k
  simp only [of_apply, f, E _ _ eq]

def primeLabel (i : Fin r) := Nat.nth Nat.Prime i.val

theorem primeLabel_inj : Injective (primeLabel (r := r)) :=
  fun _ _ h => Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)

theorem prime_code (u v : Word r d)
    (he : (∏ j, primeLabel (u j)) = ∏ j, primeLabel (v j)) : pattern u = pattern v := by
  have H (b : Word r d) : ((pattern b).val.map primeLabel) =
      (↑(∏ j, primeLabel (b j)).primeFactorsList : Multiset ℕ) := by
    simp only [pattern, Multiset.map_coe, Multiset.coe_eq_coe]
    apply Nat.primeFactorsList_unique
    · rw [List.map_ofFn, List.prod_ofFn]; rfl
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact Nat.prime_nth_prime _
  apply Sym.ext
  apply Multiset.map_injective primeLabel_inj
  exact (H u).trans (by rw [he]; exact (H v).symm)

def normalizer (r k : ℕ) := ∑ j : Fin r, (primeLabel j : ℝ)^k

theorem label_pos (j : Fin r) : 0 < (primeLabel j : ℝ) := by
  exact_mod_cast (Nat.prime_nth_prime j.val).pos

theorem normalizer_pos (hr : 0 < r) (k : ℕ) : 0 < normalizer r k :=
  sum_pos (fun j _ => pow_pos (label_pos j) _) ⟨⟨0,hr⟩,mem_univ _⟩

/-- At row k use normalized kth powers of distinct primes. -/
def primeChannel (hr : 0 < r) (k : Fin q → ℕ) : ChannelR q r where
  K z j := (primeLabel j : ℝ)^(k z) / normalizer r (k z)
  nonneg z j := (div_pos (pow_pos (label_pos j) _) (normalizer_pos hr _)).le
  rows z := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (normalizer_pos hr _).ne'

theorem prime_interior (hr : 0 < r) (k : Fin q → ℕ) : interiorR (primeChannel hr k) :=
  fun _ j => div_pos (pow_pos (label_pos j) _) (normalizer_pos hr _)

/-- Homogeneous monomials evaluate to a Vandermonde matrix up to column scaling. -/
theorem prime_interpolation (hr : 0 < r) (hd : m ≤ Fintype.card (Sym (Fin r) d))
    (k : Fin q → Fin m) :
    ∃ B : Fin m → Word r d, ∀ i : Fin m, ∃ a : Fin m → ℝ, ∀ z,
      (∑ j, rowMonomial (primeChannel hr (fun z => (k z).val)).K (B j) z * a j) =
        if k z = i then 1 else 0 := by
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Sym (Fin r) d) by simpa)
  choose B hB using fun j => pattern_surjective (g j)
  let v (j : Fin m) : ℝ := ↑(∏ l, primeLabel (B j l))
  have hv : Injective v := by
    intro i j he
    apply g.injective
    rw [← hB, ← hB]
    apply prime_code
    exact Nat.cast_injective (R := ℝ) he
  let V := vandermonde v
  have D : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨B, fun i => ⟨fun j => V⁻¹ i j * normalizer r i.val ^ d, fun z => ?_⟩⟩
  have E := congrArg (fun M : Matrix _ _ ℝ => M i (k z)) (nonsing_inv_mul V D)
  simp only [mul_apply, V, vandermonde_apply, one_apply] at E
  have A (j : Fin m) :
      rowMonomial (primeChannel hr (fun z => (k z).val)).K (B j) z *
        (V⁻¹ i j * normalizer r i.val ^ d) =
      (V⁻¹ i j * v j ^ (k z).val) * (normalizer r i.val ^ d / normalizer r (k z).val ^ d) := by
    simp only [rowMonomial,primeChannel,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin,prod_pow,v,Nat.cast_prod]
    ring
  simp_rw [A, ← sum_mul]
  unfold V
  rw [E]
  by_cases he : k z = i
  · rw [he, div_self (pow_ne_zero _ (normalizer_pos hr _).ne')]
    simp
  simp [he,Ne.symm he]

theorem tensorR_upper (hr : 0 < r) (hd : min n q < Fintype.card (Sym (Fin r) d))
    (w : ZeroLineSum (q+1) n) (hw : w ≠ 0) :
    ∃ K : ChannelR (q+1) r, interiorR K ∧ tensorR d K w.val ≠ 0 := by
  have H : reduce w ≠ 0 := fun h => hw (reduce_injective (show reduce w = reduce 0 from h))
  obtain ⟨x,hx⟩ := not_forall.mp (mt funext H)
  let s := univ.image x
  have hs : s.card ≤ min n q := le_min (by simpa using (card_image_le (s := univ) (f := x)))
    (by simpa using s.card_le_univ)
  let g := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let u (i : Fin n) := (g ⟨x i,mem_image_of_mem x (mem_univ i)⟩).succ
  let k : Fin (q+1) → Fin (s.card+1) :=
    Fin.cases 0 (fun j => if hj : j ∈ s then (g ⟨j,hj⟩).succ else 0)
  have he (i : Fin n) (z : Fin (q+1)) : k z = u i ↔ z = (x i).succ := by
    cases z using Fin.cases with
    | zero => simp [k,u,Ne.symm (Fin.succ_ne_zero _)]
    | succ j =>
      by_cases hj : j ∈ s
      · simp [k,u,hj,g.injective.eq_iff]
      have hne : j ≠ x i := fun h => hj (h ▸ mem_image_of_mem x (mem_univ i))
      simp [k,u,hj,hne,Ne.symm (Fin.succ_ne_zero _)]
  let K := primeChannel hr (fun z => (k z).val)
  obtain ⟨B,hB⟩ := prime_interpolation hr (Nat.succ_le_of_lt (hs.trans_lt hd)) k
  choose a ha using fun i => hB (u i)
  refine ⟨K,prime_interior _ _,fun h => ?_⟩
  have C := contract_linear w.val (fun j => rowMonomial K.K (B j)) a
    (fun b => (tensorR_iff _ _).mp h (fun i => B (b i)))
  have A (i : Fin n) (z : Fin (q+1)) :
      (∑ j, rowMonomial K.K (B j) z * a i j) = if z = (x i).succ then 1 else 0 := by
    simpa only [he] using ha i z
  simp_rw [A] at C
  unfold contract at C
  rw [sum_eq_single (Fin.succ ∘ x)] at C
  · simp [comp_def] at C
    exact hx C
  · intro y _ hy
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext hy)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ite_eq_right hi))
  · simp

theorem rary_upper (hr : 2 ≤ r) (hq : 3 ≤ q) (w : ZeroLineSum q n) (hw : w ≠ 0) :
    ∃ K : ChannelR q r, interiorR K ∧ tensorR (D_star q n r) K w.val ≠ 0 := by
  cases q with
  | zero => omega
  | succ q =>
    apply tensorR_upper (by omega) _ w hw
    rw [pattern_count (by omega)]
    exact (D_star_spec (q+1) n hr).2

theorem rary_sharp (hr : 2 ≤ r) (hq : 2 ≤ q) (hm : 0 < m) (h : m ≤ q)
    (e : ℕ) (he : min (m+e) q = m) :
    (∀ d, 1 ≤ d → d < D_star (q+1) (m+e) r → ∀ K : ChannelR (q+1) r,
      tensorR d K (w_ext hm h e).val = 0) ∧
    ∃ K : ChannelR (q+1) r, interiorR K ∧
      tensorR (D_star (q+1) (m+e) r) K (w_ext hm h e).val ≠ 0 := by
  refine ⟨?_,rary_upper hr (by omega) _ (ext_nonzero hm h e)⟩
  intro d hd hl K
  have H := D_star_min hr hd hl
  cases r with
  | zero => omega
  | succ r =>
    apply extR_low
    simpa [he] using H

/-- One table realizes the entire lower range and is detected at the threshold. -/
theorem rary_witness (hq : 3 ≤ q) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ∃ w : ZeroLineSum q n, w ≠ 0 ∧
      (∀ d, 1 ≤ d → d < D_star q n r → ∀ K : ChannelR q r, tensorR d K w.val = 0) ∧
      ∃ K : ChannelR q r, interiorR K ∧ tensorR (D_star q n r) K w.val ≠ 0 := by
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨m,he⟩ : ∃ m, min n q = m := ⟨_,rfl⟩
    have hm : 0 < m := by omega
    have h : m ≤ q := by omega
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    exact ⟨w_ext hm h e,ext_nonzero hm h e,rary_sharp hr (by omega) hm h e he⟩

end
end Alpha5
