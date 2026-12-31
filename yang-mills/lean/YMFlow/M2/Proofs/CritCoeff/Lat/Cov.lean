module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Ob
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Taylor.Taylor10

/-!
# Periodic extension

`CovL LZ LT`: the lattice `LZ` covers the lattice `LT`, and the terms of the action correspond to each other. Then the
gradient of the action commutes with the pull back of fields (`grad_per`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

/-! ## Pull back -/

section Pull

variable {ι κ V : Type} [NormedAddCommGroup V]

theorem memℓp_pull (π : ι → κ) (y : lp (fun _ : κ => V) ∞) : Memℓp (fun i => y (π i)) ∞ :=
  Lib.Resolvent.memℓp_of_bound fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero y (π i)

/-- The pull back of bounded fields. -/
def pull (𝕜 : Type) [NormedField 𝕜] [NormedSpace 𝕜 V] (π : ι → κ) : lp (fun _ : κ => V) ∞ →L[𝕜] lp (fun _ : ι => V) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun i => y (π i), memℓp_pull π y⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun y => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg y) fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero y (π i)

theorem pull_apply (𝕜 : Type) [NormedField 𝕜] [NormedSpace 𝕜 V] (π : ι → κ) (y : lp (fun _ : κ => V) ∞) (i : ι) :
    pull 𝕜 π y i = y (π i) := rfl

theorem norm_pull_le (𝕜 : Type) [NormedField 𝕜] [NormedSpace 𝕜 V] (π : ι → κ) (y : lp (fun _ : κ => V) ∞) :
    ‖pull 𝕜 π y‖ ≤ ‖y‖ :=
  lp.norm_le_of_forall_le (norm_nonneg y) fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero y (π i)

end Pull

/-! ## Sums over the terms at a link -/

section Match

variable {P P' Q : Type}

theorem one_match {p : P → Prop} {p' : P' → Prop} [DecidablePred p] [DecidablePred p'] {g : P → ℝ} {g' : P' → ℝ} (hp : ∀ x x', p x → p x' → x = x')
    (hp' : ∀ x x', p' x → p' x' → x = x') (hex : (∃ x, p x) ↔ ∃ x, p' x) (heq : ∀ x x', p x → p' x' → g x = g' x') :
    ∑' x, (if p x then g x else 0) = ∑' x, if p' x then g' x else 0 := by
  by_cases h : ∃ x, p x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨x', hx'⟩ := hex.1 ⟨x, hx⟩
    rw [tsum_eq_single x fun y hy => if_neg fun h => hy (hp _ _ h hx),
      tsum_eq_single x' fun y hy => if_neg fun h => hy (hp' _ _ h hx'), if_pos hx, if_pos hx', heq x x' hx hx']
  · have h' : ¬ ∃ x, p' x := fun h1 => h (hex.2 h1)
    push Not at h h'
    simp only [h, h', if_false, tsum_zero]

theorem summable_one {p : P → Prop} [DecidablePred p] (g : P → ℝ) (hp : ∀ x x', p x → p x' → x = x') :
    Summable fun x => if p x then g x else 0 := by
  refine summable_of_hasFiniteSupport ((Set.Subsingleton.finite fun x hx x' hx' => ?_))
  refine hp x x' ?_ ?_
  · by_contra h; exact hx (if_neg h)
  · by_contra h; exact hx' (if_neg h)

/-- Two sums over terms which correspond to each other. -/
theorem match_sum {σ : Q → Type} [∀ q, Fintype (σ q)] {p : ∀ q, σ q → P → Prop} {p' : ∀ q, σ q → P' → Prop}
    [∀ q s, DecidablePred (p q s)] [∀ q s, DecidablePred (p' q s)]
    {g : ∀ q, σ q → P → ℝ} {g' : ∀ q, σ q → P' → ℝ}
    (hp : ∀ q s x x', p q s x → p q s x' → x = x') (hp' : ∀ q s x x', p' q s x → p' q s x' → x = x')
    (hex : ∀ q s, (∃ x, p q s x) ↔ ∃ x, p' q s x) (heq : ∀ q s x x', p q s x → p' q s x' → g q s x = g' q s x')
    (h1 : Summable fun t : P × Q => ∑ s, if p t.2 s t.1 then g t.2 s t.1 else 0)
    (h2 : Summable fun t : P' × Q => ∑ s, if p' t.2 s t.1 then g' t.2 s t.1 else 0) :
    ∑' t : P × Q, (∑ s, if p t.2 s t.1 then g t.2 s t.1 else 0) =
      ∑' t : P' × Q, ∑ s, if p' t.2 s t.1 then g' t.2 s t.1 else 0 := by
  have e1 := ((Equiv.prodComm Q P).tsum_eq fun t : P × Q => ∑ s, if p t.2 s t.1 then g t.2 s t.1 else 0).symm
  have e2 := ((Equiv.prodComm Q P').tsum_eq fun t : P' × Q => ∑ s, if p' t.2 s t.1 then g' t.2 s t.1 else 0).symm
  have s1 := (Equiv.prodComm Q P).summable_iff.2 h1
  have s2 := (Equiv.prodComm Q P').summable_iff.2 h2
  rw [e1, e2]
  refine (s1.tsum_prod).trans (Eq.trans ?_ (s2.tsum_prod).symm)
  refine tsum_congr fun q => ?_
  change ∑' x, (∑ s, if p q s x then g q s x else 0) = ∑' x, ∑ s, if p' q s x then g' q s x else 0
  rw [Summable.tsum_finsetSum fun s _ => summable_one (g q s) (hp q s),
    Summable.tsum_finsetSum fun s _ => summable_one (g' q s) (hp' q s)]
  exact Finset.sum_congr rfl fun s _ => one_match (hp q s) (hp' q s) (hex q s) (heq q s)

end Match

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc R' Rc' : Type} [CommRing R] [CommRing Rc] [CommRing R'] [CommRing Rc']
  {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-- `LZ` covers `LT`. -/
structure CovL (LZ : Lib.Critical.Lat R Rc) (LT : Lib.Critical.Lat R' Rc') where
  /-- The projection of the fine links. -/
  pf : Link R → Link R'
  /-- The projection of the coarse links. -/
  pc : Link Rc → Link Rc'
  tree : ∀ e, LZ.tree e ↔ LT.tree (pf e)
  exW : ∀ e₁ e, (∃ x, LZ.rdW x e₁ = e) ↔ ∃ x', LT.rdW x' e₁ = pf e
  eqW : ∀ e₁ x x', pf (LZ.rdW x e₁) = LT.rdW x' e₁ → ∀ e₂, pf (LZ.rdW x e₂) = LT.rdW x' e₂
  exQ : ∀ i e₁ e, (∃ y, LZ.rdQ (y, i) e₁ = e) ↔ ∃ y', LT.rdQ (y', i) e₁ = pf e
  eqQ : ∀ i e₁ y y', pf (LZ.rdQ (y, i) e₁) = LT.rdQ (y', i) e₁ → pc (y, i) = (y', i) ∧
    ∀ e₂, pf (LZ.rdQ (y, i) e₂) = LT.rdQ (y', i) e₂

section Grad

variable {L : Lib.Critical.Lat R Rc} [DecidableEq R]

theorem rdF_single {S : Finset (Link ℤ)} (rd : Link ℤ → Link R) (e : L.Fr) (X : Lie N) :
    (L.rdF rd (lp.single ∞ e X) : S → Lie N) =
      ∑ s : S, if rd s.1 = e.1 then (Pi.single s X : S → Lie N) else 0 := by
  funext s
  rw [L.rdF_apply, Finset.sum_apply]
  have h1 : ∀ s' : S, (if rd s'.1 = e.1 then (Pi.single s' X : S → Lie N) else 0) s =
      if s' = s then (if rd s.1 = e.1 then X else 0) else 0 := fun s' => by
    by_cases hs : s' = s
    · subst hs
      rw [if_pos rfl]
      split_ifs
      · exact Pi.single_eq_same _ _
      · rfl
    · rw [if_neg hs]
      split_ifs
      · exact Pi.single_eq_of_ne (Ne.symm hs) _
      · rfl
  rw [Finset.sum_congr rfl fun s' _ => h1 s', Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ _)]
  by_cases h2 : rd s.1 = e.1
  · rw [if_pos h2, h2, L.extF_free _ e]
    exact Pi.single_eq_same _ _
  · rw [if_neg h2]
    by_cases ht : L.tree (rd s.1)
    · exact L.extF_tree _ ht
    · rw [L.extF_free _ ⟨_, ht⟩]
      exact Pi.single_eq_of_ne (fun h3 => h2 (congrArg Subtype.val h3)) _

/-- The derivative of a term of the action at a link. -/
theorem fd_inl (p : Pt R × Finset (Link ℤ)) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (e : L.Fr) (X : Lie N) :
    fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ (.inl p)) z (Lib.Critical.ιe (L.YP N) e X) = ∑ s : p.2, if L.rdW p.1 s.1 = e.1 then
      fderiv ℝ (Lib.Critical.FW (W.a p.2) p.2) (L.prS p.2 (L.rdW p.1) z) (Pi.single s X, 0) else 0 := by
  have h1 : ‖L.prS p.2 (L.rdW p.1) z‖ ≤ c₁ / 8 :=
    (L.norm_prS_apply_le _ _ z).trans ((mem_ball_zero_iff.1 hz).le.trans D.ρ_le)
  have h2 := (Lib.Critical.FW_jets h D.KJ_nonneg D.hKJ (W.smooth p.2) h1 1).1.differentiableAt (by simp)
  rw [Lib.Critical.latFam_τ_inl, fderiv_comp z h2 (L.prS p.2 (L.rdW p.1)).differentiableAt, ContinuousLinearMap.fderiv]
  change fderiv ℝ (Lib.Critical.FW (W.a p.2) p.2) (L.prS p.2 (L.rdW p.1) z) (L.prS p.2 (L.rdW p.1) (Lib.Critical.ιe (L.YP N) e X)) = _
  have h3 : L.prS p.2 (L.rdW p.1) (Lib.Critical.ιe (L.YP N) e X) = ∑ s : p.2, if L.rdW p.1 s.1 = e.1 then
      ((Pi.single s X, 0) : Lib.Critical.PS N p.2) else 0 := by
    rw [L.prS_apply, Lib.Critical.ιe_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine (rdF_single _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
      split_ifs <;> rfl
    · rw [Prod.snd_sum]
      change L.rdF (L.rdW p.1) 0 = _
      rw [map_zero]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      split_ifs <;> rfl
  rw [h3, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

theorem fd_inr (f : Link Rc) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (e : L.Fr) (X : Lie N) :
    fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ (.inr f)) z (Lib.Critical.ιe (L.YP N) e X) = ∑ s : Lib.Taylor.XB K, if L.rdQ f s.1 = e.1 then
      fderiv ℝ (Lib.Critical.FQ K f.2) (L.prQ (Lib.Taylor.XB K) f z) ((Pi.single s X, 0), 0) else 0 := by
  have h1 : ‖L.prQ (Lib.Taylor.XB K) f z‖ ≤ D.ρ := (L.norm_prQ_apply_le _ _ z).trans (mem_ball_zero_iff.1 hz).le
  have h2 := (D.hCQ f.2 _ h1).1.differentiableAt (by simp)
  rw [Lib.Critical.latFam_τ_inr, fderiv_comp z h2 (L.prQ (Lib.Taylor.XB K) f).differentiableAt, ContinuousLinearMap.fderiv]
  change fderiv ℝ (Lib.Critical.FQ K f.2) (L.prQ (Lib.Taylor.XB K) f z) (L.prQ (Lib.Taylor.XB K) f (Lib.Critical.ιe (L.YP N) e X)) = _
  have h3 : L.prQ (Lib.Taylor.XB K) f (Lib.Critical.ιe (L.YP N) e X) = ∑ s : Lib.Taylor.XB K, if L.rdQ f s.1 = e.1 then
      (((Pi.single s X, 0), 0) : Lib.Critical.PS N (Lib.Taylor.XB K) × Lie N) else 0 := by
    rw [L.prQ_apply, L.prS_apply, Lib.Critical.ιe_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rw [Prod.fst_sum, Prod.fst_sum]
      refine (rdF_single _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
      split_ifs <;> rfl
    · rw [Prod.fst_sum, Prod.snd_sum]
      change L.rdF (L.rdQ f) 0 = _
      rw [map_zero]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      split_ifs <;> rfl
    · rw [Prod.snd_sum]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      split_ifs <;> rfl
  rw [h3, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

/-- The gradient as the sum of two sums over terms. -/
theorem inner_gradAt {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (e : L.Fr) (X : Lie N) :
    Summable (fun t => fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t) z (Lib.Critical.ιe (L.YP N) e X)) ∧
    inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).gradAt e z) X =
      ∑' t, fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t) z (Lib.Critical.ιe (L.YP N) e X) := by
  have hT := Lib.Critical.latFam_good K W D L
  have h1 := (hT.summable_inner_gterm hz e).hasSum.mapL (innerSL ℝ X)
  have h2 : ∀ t, innerSL ℝ X ((Lib.Critical.latFam K W D.KJ D.CQ L).gterm e t z) =
      fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t) z (Lib.Critical.ιe (L.YP N) e X) := fun t => by
    rw [innerSL_apply_apply, real_inner_comm, Lib.Critical.LocalFam.inner_gterm]
  simp only [h2] at h1
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_eq, innerSL_apply_apply, real_inner_comm]
  rfl

end Grad

end YMFlow.M2.Proofs.CritCoeff
