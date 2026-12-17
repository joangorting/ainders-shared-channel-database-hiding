import Alpha5.MinSupport

namespace Alpha5
open Finset Function Equiv
noncomputable section
variable {r n d : ℕ} (t : Finset (Fin n))

def act (u : Word r n) (σ : Perm ↥t) : Word r n := u ∘ Perm.ofSubtype σ

/-- Antisymmetrize a pure tensor of integral contrasts in exactly the slots t. -/
def alternatingContrast (u : Word r n) : Table (r+1) n :=
  ∑ σ : Perm ↥t, (Perm.sign σ : ℤ) • basisTable (act t u σ)

def contrastSpan (r n d : ℕ) : Submodule ℤ (Table (r+1) n) :=
  Submodule.span ℤ {w | ∃ t : Finset (Fin n), t.card = d ∧
    ∃ u : Word r n, Set.InjOn u ↑t ∧ w = alternatingContrast t u}

theorem alt_zero (u : Word r n) : alternatingContrast t u ∈ ZeroLineSum (r+1) n :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (basis_zero _)

theorem alt_skew (u : Word r n) : skew t (alternatingContrast t u) := by
  intro i hi j hj ne x
  let a : ↥t := ⟨i,hi⟩
  let b : ↥t := ⟨j,hj⟩
  have ab : a ≠ b := fun he => ne (congrArg Subtype.val he)
  have B (σ : Perm ↥t) :
      basisTable (act t u σ) (x ∘ swap i j) = basisTable (act t u (σ * swap a b)) x := by
    unfold basisTable pureTable
    rw [← Equiv.prod_comp (swap i j) (fun l => contrast (act t u σ l) ((x ∘ swap i j) l))]
    simp [act,Perm.ofSubtype_swap_eq,a,b]
  simp only [alternatingContrast,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,B]
  rw [← Equiv.sum_comp (Equiv.mulRight (swap a b))
    (fun σ : Perm ↥t => (Perm.sign σ : ℤ) * basisTable (act t u σ) x)]
  simp [Perm.sign_swap ab]

theorem skew_act {c : Table r n} (hs : skew t c) (u : Word r n) (σ : Perm ↥t) :
    c (act t u σ) = (Perm.sign σ : ℤ) * c u := by
  induction σ using Perm.swap_induction_on' with
  | one => simp [act]
  | mul_swap σ a b ne ih =>
    have E : act t u (σ * swap a b) = act t u σ ∘ swap a.val b.val := by
      unfold act
      rw [map_mul,Perm.ofSubtype_swap_eq]
      rfl
    rw [E,hs _ a.property _ b.property (fun e => ne (Subtype.ext e)),ih,map_mul,Perm.sign_swap ne]
    simp

theorem alt_reduced {u : Word r n} (hu : Set.InjOn u ↑t) :
    alternatingContrast t u (Fin.succ ∘ u) = 1 := by
  have I : Injective (act t u) := by
    intro σ τ he
    apply Equiv.ext
    intro a
    have H := congrFun he a.val
    simp only [act,comp_apply,Perm.ofSubtype_apply_of_mem _ a.property] at H
    exact Subtype.ext (hu (σ a).property (τ a).property H)
  have A (σ : Perm ↥t) : act t u σ = u ↔ σ = 1 := by
    rw [← I.eq_iff]
    simp [act]
  simp [alternatingContrast,Finset.sum_apply,basisTable,pureTable,contrast,Fintype.prod_ite_zero,
    ← funext_iff,A,eq_comm (a := u)]

theorem alt_off {u v : Word r n} (hv : ∀ σ, v ≠ act t u σ) :
    alternatingContrast t u (Fin.succ ∘ v) = 0 := by
  simp [alternatingContrast,Finset.sum_apply,basisTable,pureTable,contrast,Fintype.prod_ite_zero,
    ← funext_iff,hv]

theorem skew_span (ht : t.card = d) {w : ZeroLineSum (r+1) n} (hs : skew t w.val) :
    w.val ∈ contrastSpan r n d := by
  suffices ∀ k, ∀ z : ZeroLineSum (r+1) n, skew t z.val → (supp (reduce z)).card = k →
      z.val ∈ contrastSpan r n d from this _ w hs rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz hk
    by_cases h : reduce z = 0
    · have he : z = 0 := reduce_injective (show reduce z = reduce 0 from h)
      simp [he]
    obtain ⟨u,hu⟩ := not_forall.mp (mt funext h)
    have nz : z.val (Fin.succ ∘ u) ≠ 0 := hu
    have I : Set.InjOn u ↑t := by
      intro i hi j hj he
      by_contra ne
      have A := hz i hi j hj ne (Fin.succ ∘ u)
      rw [show (Fin.succ ∘ u) ∘ swap i j = Fin.succ ∘ u from funext
        (apply_swap_eq_self (show (Fin.succ ∘ u) i = (Fin.succ ∘ u) j from congrArg Fin.succ he))] at A
      omega
    let a : ZeroLineSum (r+1) n := ⟨alternatingContrast t u,alt_zero t u⟩
    let y := z - reduce z u • a
    have Y (v) : reduce y v = reduce z v - reduce z u * alternatingContrast t u (Fin.succ ∘ v) := rfl
    have sy : skew t y.val := by
      intro i hi j hj ne x
      simp [y,a,hz i hi j hj ne,alt_skew t u i hi j hj ne]
      ring
    have hy : (supp (reduce y)).card < k := by
      rw [← hk]
      apply card_lt_card
      constructor
      · intro v hv
        have H := (mem_filter.mp hv).2
        rw [Y] at H
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases he : ∃ σ, v = act t u σ
        · obtain ⟨σ,rfl⟩ := he
          have sk : skew t (reduce z) := fun i hi j hj ne v => hz i hi j hj ne (Fin.succ ∘ v)
          rw [skew_act t sk]
          exact mul_ne_zero (Units.ne_zero _) hu
        · rw [alt_off t (not_exists.mp he),mul_zero,sub_zero] at H
          exact H
      · intro sub
        have H := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u,hu⟩))).2
        rw [Y,alt_reduced t I,mul_one,sub_self] at H
        contradiction
    have ha : a.val ∈ contrastSpan r n d := Submodule.subset_span ⟨t,ht,u,I,rfl⟩
    have A := Submodule.add_mem _ (ih _ hy y sy rfl) (Submodule.smul_mem _ (reduce z u) ha)
    simpa [y] using A

theorem Z_eq_contrastSpan : Z (r+1) n d = contrastSpan r n d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨hl,t,_,ht,hs⟩
    obtain ⟨s,hst,hc⟩ := exists_subset_card_eq ht
    let z : ZeroLineSum (r+1) n := ⟨w,fun x i => hl i (mem_univ _) x⟩
    exact skew_span s hc (w := z) fun i hi j hj => hs i (hst hi) j (hst hj)
  · apply Submodule.span_le.mpr
    rintro w ⟨t,ht,u,_,rfl⟩
    exact Submodule.subset_span ⟨fun i _ x => alt_zero t u x i,t,subset_univ _,ht.ge,alt_skew t u⟩
end
end Alpha5
