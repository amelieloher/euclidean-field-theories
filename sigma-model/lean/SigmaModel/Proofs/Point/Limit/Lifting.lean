module

public import SigmaModel.Proofs.Point.Limit.FreeSquare
public import SigmaModel.Proofs.Point.FreeHeat.Pullback
public import SigmaModel.Proofs.Model.Closable.PlaneGibbs
public import SigmaModel.Proofs.Point.Limit.UniformPairing

/-! Bounded scalar lifts of a fixed square and convergence of their pairings, L7458–L7463. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.PointLimit

open Bg FreeHeat

/-- Parameters of a fixed square in a periodic plane limit. -/
structure SquareData where
  n : ℕ
  hn : 3 ≤ n
  β : ℝ
  hβ : 0 < β
  μ : Measure (Config (Site 0 0) n)
  probability : IsProbabilityMeasure μ
  limit : IsPlaneLimit β μ
  o : Site 0 0
  m : ℕ

namespace SquareData

variable (D : SquareData)

local instance : IsProbabilityMeasure D.μ := D.probability

@[expose] def I : Finset (Site 0 0) := square D.o D.m
@[expose] noncomputable def ν : Measure (Config D.I D.n) := rangeFreeLaw D.β D.I
@[expose] noncomputable def c : ℝ := Real.exp (32 * D.β * D.m)
@[expose] noncomputable def μR (R : ℕ) :=
  torusLaw D.β (R + 3) (R + 3) D.n

instance νProb : IsProbabilityMeasure D.ν := free_probability (by have := D.hn; omega) _ _
instance μRProb (R : ℕ) : IsProbabilityMeasure (D.μR R) :=
  isProbabilityMeasure_torusLaw (by have := D.hn; omega) _ _ _

theorem c_pos : 0 < D.c := Real.exp_pos _

theorem gibbs : IsGibbsLaw D.β D.μ :=
  PlaneGibbs.proof _ D.hn _ D.hβ _ D.limit

theorem gibbsR (R : ℕ) : IsGibbsLaw D.β (D.μR R) :=
  TorusDisintegration.proof D.n (by have := D.hn; omega) D.β _ _

@[expose] def readR (R : ℕ) (q : Config (Site (R + 3) (R + 3)) D.n) : Config D.I D.n :=
  fun x => q (toTorus (R + 3) x)

theorem readR_measurable (R : ℕ) : Measurable (D.readR R) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem map_le : D.μ.map D.I.restrict ≤ ENNReal.ofReal D.c • D.ν :=
  (marginal_comparison (by have := D.hn; omega) D.hβ.le D.μ D.gibbs D.o D.m).1

@[expose] def IR (R : ℕ) := square (toTorus (R + 3) D.o) D.m

theorem eq_image (R : ℕ) : D.I.image (toTorus (R + 3)) = D.IR R :=
  square_image _ _ _

@[expose] def Good (R : ℕ) : Prop :=
  Set.InjOn (toTorus (R + 3)) (neighbourPatch D.I : Set (Site 0 0))

theorem eventually_good : ∀ᶠ R in atTop, D.Good R :=
  eventually_injOn_toTorus _

@[expose] noncomputable def equivR {R : ℕ} (h : D.Good R) : D.I ≃ D.IR R :=
  squareEquiv D.o D.m (R + 3) h

theorem equivR_apply {R : ℕ} (h : D.Good R) (x : D.I) :
    (D.equivR h x : Site (R + 3) (R + 3)) = toTorus (R + 3) x :=
  squareEquiv_apply _ _ _ h x

theorem preservingR {R : ℕ} (h : D.Good R) :
    MeasurePreserving (configEquiv (D.equivR h)) D.ν (rangeFreeLaw D.β (D.IR R)) :=
  square_free_relabel (by have := D.hn; omega) D.β D.o D.m (R + 3) h

theorem readR_eq {R : ℕ} (h : D.Good R) :
    D.readR R = (configEquiv (D.equivR h)).symm ∘ (D.IR R).restrict := by
  funext q x
  have hh := congrFun ((configEquiv (n := D.n) (D.equivR h)).apply_symm_apply
    ((D.IR R).restrict q)) (D.equivR h x)
  rw [configEquiv_apply, Equiv.symm_apply_apply] at hh
  simpa only [Finset.restrict, equivR_apply, readR, Function.comp_apply] using hh.symm

theorem mapR_le {R : ℕ} (h : D.Good R) :
    (D.μR R).map (D.readR R) ≤ ENNReal.ofReal D.c • D.ν := by
  have hν := D.preservingR h
  have hν' := hν.symm (configEquiv (D.equivR h))
  have hcomp := (marginal_comparison (by have := D.hn; omega) D.hβ.le
    (D.μR R) (D.gibbsR R) (toTorus (R + 3) D.o) D.m).1
  rw [D.readR_eq h, ← Measure.map_map hν'.measurable (Finset.measurable_restrict _)]
  have hm : ((D.μR R).map (D.IR R).restrict).map (configEquiv (D.equivR h)).symm ≤
      (ENNReal.ofReal D.c • rangeFreeLaw D.β (D.IR R)).map
        (configEquiv (D.equivR h)).symm := Measure.map_mono hcomp hν'.measurable
  rw [Measure.map_smul _ hν'.measurable.aemeasurable, hν'.map_eq] at hm
  exact hm

noncomputable def lift : FunL2 D.ν →L[ℂ] FunL2 D.μ :=
  pullLp (Finset.measurable_restrict _) ENNReal.ofReal_ne_top D.map_le

open Classical in
noncomputable def liftR (R : ℕ) : FunL2 D.ν →L[ℂ] FunL2 (D.μR R) :=
  if h : D.Good R then
    pullLp (D.readR_measurable R) ENNReal.ofReal_ne_top (D.mapR_le h)
  else 0

theorem lift_ae (f : FunL2 D.ν) : D.lift f =ᵐ[D.μ] fun q => f (D.I.restrict q) :=
  pullLp_ae _ _ _ _

theorem liftR_ae {R : ℕ} (h : D.Good R) (f : FunL2 D.ν) :
    D.liftR R f =ᵐ[D.μR R] fun q => f (D.readR R q) := by
  classical
  rw [liftR, dite_eq_left h]
  exact pullLp_ae _ _ _ _

theorem lift_norm : ‖D.lift‖ ≤ Real.sqrt D.c :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f =>
    pullLp_norm_le _ D.c_pos.le _ f

theorem liftR_norm (R : ℕ) : ‖D.liftR R‖ ≤ Real.sqrt D.c := by
  classical
  by_cases h : D.Good R
  · rw [liftR, dite_eq_left h]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f =>
      pullLp_norm_le _ D.c_pos.le _ f
  · simp [liftR, h, Real.sqrt_nonneg]

private theorem test_integral_tendsto (H : C(Config D.I D.n, ℂ)) :
    Tendsto (fun R => ∫ q, H (D.readR R q) ∂D.μR R) atTop
      (𝓝 (∫ q, H (D.I.restrict q) ∂D.μ)) := by
  have hcontR (R : ℕ) : Continuous (fun q => H (D.readR R q)) :=
    H.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have hcont : Continuous (fun q : Config (Site 0 0) D.n => H (D.I.restrict q)) :=
    H.continuous.comp (continuous_pi fun x : D.I => continuous_apply (x : Site 0 0))
  have hiR (R : ℕ) : Integrable (fun q => H (D.readR R q)) (D.μR R) :=
    (hcontR R).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun q => H (D.I.restrict q)) D.μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Hr : C(Config D.I D.n, ℝ) := ⟨fun q => (H q).re,
    Complex.continuous_re.comp H.continuous⟩
  let Hi : C(Config D.I D.n, ℝ) := ⟨fun q => (H q).im,
    Complex.continuous_im.comp H.continuous⟩
  have hr := D.limit D.I Hr
  have him := D.limit D.I Hi
  change Tendsto (fun R => ∫ q, (H (D.readR R q)).re ∂D.μR R) atTop
    (𝓝 (∫ q, (H (D.I.restrict q)).re ∂D.μ)) at hr
  change Tendsto (fun R => ∫ q, (H (D.readR R q)).im ∂D.μR R) atTop
    (𝓝 (∫ q, (H (D.I.restrict q)).im ∂D.μ)) at him
  have hrR (R : ℕ) : (∫ q, (H (D.readR R q)).re ∂D.μR R) =
      (∫ q, H (D.readR R q) ∂D.μR R).re := integral_re (𝕜 := ℂ) (hiR R)
  have hr0 : (∫ q, (H (D.I.restrict q)).re ∂D.μ) =
      (∫ q, H (D.I.restrict q) ∂D.μ).re := integral_re (𝕜 := ℂ) hi
  have hiR' (R : ℕ) : (∫ q, (H (D.readR R q)).im ∂D.μR R) =
      (∫ q, H (D.readR R q) ∂D.μR R).im := integral_im (𝕜 := ℂ) (hiR R)
  have hi0 : (∫ q, (H (D.I.restrict q)).im ∂D.μ) =
      (∫ q, H (D.I.restrict q) ∂D.μ).im := integral_im (𝕜 := ℂ) hi
  simp_rw [hrR, hr0] at hr
  simp_rw [hiR', hi0] at him
  have hr' := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hi' := Complex.continuous_ofReal.continuousAt.tendsto.comp him
  simpa only [Function.comp_apply, Complex.re_add_im] using hr'.add (hi'.mul_const Complex.I)

private theorem pair_continuous (F G : C(Config D.I D.n, ℂ)) :
    Tendsto (fun R => ⟪D.liftR R (ContinuousMap.toLp 2 D.ν ℂ G),
      D.liftR R (ContinuousMap.toLp 2 D.ν ℂ F)⟫_ℂ) atTop
      (𝓝 ⟪D.lift (ContinuousMap.toLp 2 D.ν ℂ G),
        D.lift (ContinuousMap.toLp 2 D.ν ℂ F)⟫_ℂ) := by
  let H : C(Config D.I D.n, ℂ) := ⟨fun q => star (G q) * F q,
    (continuous_star.comp G.continuous).mul F.continuous⟩
  have eq_ae {α : Type} [MeasurableSpace α] {μ : Measure α}
      (r : α → Config D.I D.n) (hr : Measure.QuasiMeasurePreserving r μ D.ν)
      (f g : Lp ℂ 2 μ) (hf : f =ᵐ[μ] fun q => (ContinuousMap.toLp 2 D.ν ℂ F) (r q))
      (hg : g =ᵐ[μ] fun q => (ContinuousMap.toLp 2 D.ν ℂ G) (r q)) :
      ⟪g, f⟫_ℂ = ∫ q, H (r q) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf, hg,
      hr.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) D.ν F),
      hr.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) D.ν G)] with q h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    simp only [RCLike.inner_apply', starRingEnd_apply, H]
    rfl
  have hp : Measure.QuasiMeasurePreserving D.I.restrict D.μ D.ν :=
    ⟨Finset.measurable_restrict _, Measure.absolutelyContinuous_of_le_smul D.map_le⟩
  rw [eq_ae D.I.restrict hp _ _ (D.lift_ae _) (D.lift_ae _)]
  apply (D.test_integral_tendsto H).congr'
  filter_upwards [D.eventually_good] with R h
  have hR : Measure.QuasiMeasurePreserving (D.readR R) (D.μR R) D.ν :=
    ⟨D.readR_measurable R, Measure.absolutelyContinuous_of_le_smul (D.mapR_le h)⟩
  exact (eq_ae (D.readR R) hR _ _ (D.liftR_ae h _) (D.liftR_ae h _)).symm

private noncomputable def B : FunL2 D.ν →L[ℂ] FunL2 D.ν :=
  D.lift.adjoint.comp D.lift

private noncomputable def BR (R : ℕ) : FunL2 D.ν →L[ℂ] FunL2 D.ν :=
  (D.liftR R).adjoint.comp (D.liftR R)

private theorem norm_adjoint_comp {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : E →L[ℂ] H) {c : ℝ} (hc : 0 ≤ c) (hL : ‖L‖ ≤ Real.sqrt c) :
    ‖L.adjoint.comp L‖ ≤ c := by
  calc
    _ ≤ ‖L.adjoint‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖L‖ * ‖L‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ Real.sqrt c * Real.sqrt c := by gcongr
    _ = c := Real.mul_self_sqrt hc

private theorem pair_eq (f g : FunL2 D.ν) :
    ⟪g, D.B f⟫_ℂ = ⟪D.lift g, D.lift f⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

private theorem pairR_eq (R : ℕ) (f g : FunL2 D.ν) :
    ⟪g, D.BR R f⟫_ℂ = ⟪D.liftR R g, D.liftR R f⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem pairing_limit (f g : FunL2 D.ν) :
    Tendsto (fun R => ⟪D.liftR R g, D.liftR R f⟫_ℂ) atTop
      (𝓝 ⟪D.lift g, D.lift f⟫_ℂ) := by
  simp_rw [← D.pairR_eq, ← D.pair_eq]
  apply pairing_tendsto_of_dense (ContinuousMap.toLp 2 D.ν ℂ)
    (ContinuousMap.toLp_denseRange ℂ D.ν ℂ (by simp)) D.BR D.B D.c D.c_pos
  · exact .of_forall fun R => norm_adjoint_comp _ D.c_pos.le (D.liftR_norm R)
  · exact norm_adjoint_comp _ D.c_pos.le D.lift_norm
  · intro a b
    simpa only [D.pairR_eq, D.pair_eq] using D.pair_continuous b a

theorem pairing_uniform (g : FunL2 D.ν) (S : Set (FunL2 D.ν)) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ f ∈ S,
      ‖⟪D.liftR R g, D.liftR R f⟫_ℂ - ⟪D.lift g, D.lift f⟫_ℂ‖ ≤ ε := by
  simp_rw [← D.pairR_eq, ← D.pair_eq]
  apply pairing_uniform_of_compact D.BR D.B D.c D.c_pos
    (.of_forall fun R => norm_adjoint_comp _ D.c_pos.le (D.liftR_norm R))
    (norm_adjoint_comp _ D.c_pos.le D.lift_norm) g S hS _ ε hε
  intro f
  simpa only [D.pairR_eq, D.pair_eq] using D.pairing_limit f g

/-- Lift through the torus square by the measure-preserving coordinate relabeling. -/
theorem liftR_ae_torus {R : ℕ} (h : D.Good R)
    (f : FunL2 (rangeFreeLaw (n := D.n) D.β (D.IR R))) :
    D.liftR R (lpPull (configEquiv (D.equivR h)) (D.preservingR h) f) =ᵐ[D.μR R]
      fun q => f ((D.IR R).restrict q) := by
  refine (D.liftR_ae h _).trans ?_
  have hR : Measure.QuasiMeasurePreserving (D.readR R) (D.μR R) D.ν :=
    ⟨D.readR_measurable R, Measure.absolutelyContinuous_of_le_smul (D.mapR_le h)⟩
  filter_upwards [hR.ae_eq_comp (lpPull_ae (configEquiv (D.equivR h))
    (D.preservingR h) f)] with q hq
  simp only [Function.comp_apply] at hq
  rw [hq, D.readR_eq h, Function.comp_apply, MeasurableEquiv.apply_symm_apply]

end SquareData

end SigmaModel.PointLimit



