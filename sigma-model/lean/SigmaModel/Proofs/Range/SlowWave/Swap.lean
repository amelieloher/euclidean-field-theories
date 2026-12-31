module

public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Intertwining
public import SigmaModel.Proofs.Point.Limit.Relabel

/-!
# The heat semigroup commutes with an exchange of two spin coordinates (L149–L154)

The exchange of two coordinates of `ℝ^n` acts on every spin at once. It preserves the gradient graph, so
the resolvent and the heat semigroup commute with it. So all components of the spin have the same correlations.
-/

public section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace SigmaModel.SlowWave

open Bg.Spectrum (IsFormCalculus resolventSymbol)

variable {ι : Type*} {n : ℕ}

/-- The orthogonal map which exchanges the coordinates `a` and `b`. -/
noncomputable def swapIso (a b : Fin n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)

theorem swapIso_apply (a b : Fin n) (v : Amb n) (i : Fin n) :
    swapIso a b v i = v (Equiv.swap a b i) := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem swapIso_single (a b i : Fin n) :
    swapIso a b (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (Equiv.swap a b i) 1 := by
  ext j
  rw [swapIso_apply]
  simp only [PiLp.single_apply]
  congr 1
  rw [eq_iff_iff]
  exact Equiv.swap_apply_eq_iff

theorem rotConfig_swap_apply (a b : Fin n) (q : Config ι n) (x : ι) (i : Fin n) :
    (rotConfig (swapIso a b) q x : Amb n) i = (q x : Amb n) (Equiv.swap a b i) :=
  swapIso_apply a b _ i

theorem rotConfig_swap_involutive (a b : Fin n) :
    Function.Involutive (rotConfig (ι := ι) (swapIso a b)) := by
  intro q
  funext x
  apply Subtype.ext
  ext i
  rw [rotConfig_swap_apply, rotConfig_swap_apply, Equiv.swap_apply_self]

/-- The exchange of coordinates on configurations. -/
noncomputable def configSwap (a b : Fin n) : Config ι n ≃ᵐ Config ι n where
  toEquiv := (rotConfig_swap_involutive a b).toPerm
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun x => Measurable.subtype_mk ?_
    exact (swapIso a b).continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply x))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun x => Measurable.subtype_mk ?_
    exact (swapIso a b).continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply x))

theorem configSwap_apply (a b : Fin n) (q : Config ι n) :
    configSwap a b q = rotConfig (swapIso a b) q := by
  rfl

/-- The complex form of the exchange, on the values of one-forms. -/
private noncomputable def formSwap (a b : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap a b)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem formSwap_apply (a b : Fin n) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    formSwap a b v i = v (Equiv.swap a b i) := by
  change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap a b) v i = _
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

private theorem formSwap_inner (a b : Fin n) (v w : EuclideanSpace ℂ (Fin n)) :
    ⟪formSwap a b v, formSwap a b w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap a b)).inner_map_map v w

/-! ### Local functions -/

private noncomputable def swapLocal (a b : Fin n) (F : LocalFun ι n) : LocalFun ι n where
  sites := F.sites
  toFun u := F.toFun fun x => swapIso a b (u x)
  smooth := F.smooth.comp (contDiff_pi.mpr fun x =>
    (swapIso a b).toContinuousLinearEquiv.contDiff.comp (contDiff_apply ℝ (Amb n) x))

private theorem swapLocal_ambGrad (a b : Fin n) (F : LocalFun ι n) (q : Config ι n) (x : ι)
    (i : Fin n) :
    (swapLocal a b F).ambGrad q x i =
      F.ambGrad (rotConfig (swapIso a b) q) x (Equiv.swap a b i) := by
  classical
  by_cases hx : x ∈ F.sites
  · let L : (F.sites → Amb n) →L[ℝ] (F.sites → Amb n) :=
      ContinuousLinearMap.pi fun y =>
        (swapIso a b).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj y)
    rw [LocalFun.ambGrad, dite_eq_left (show x ∈ (swapLocal a b F).sites from hx),
      LocalFun.ambGrad, dite_eq_left hx]
    change fderiv ℝ (F.toFun ∘ L) (fun y : F.sites => (q y : Amb n))
      (Pi.single ⟨x, hx⟩ (EuclideanSpace.single i (1 : ℝ))) = _
    rw [fderiv_comp _ (F.smooth.differentiable (by simp) _) L.differentiableAt,
      ContinuousLinearMap.comp_apply, L.fderiv]
    congr 1
    funext y
    change swapIso a b ((Pi.single (M := fun _ => Amb n) (⟨x, hx⟩ : F.sites)
      (EuclideanSpace.single i (1 : ℝ))) y) = _
    by_cases hy : y = ⟨x, hx⟩
    · subst hy
      rw [Pi.single_eq_same, Pi.single_eq_same, swapIso_single]
    · rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy, map_zero]
  · rw [LocalFun.ambGrad, dite_eq_right (show x ∉ (swapLocal a b F).sites from hx),
      LocalFun.ambGrad, dite_eq_right hx]

private theorem swapLocal_grad (a b : Fin n) (F : LocalFun ι n) (q : Config ι n) (x : ι) :
    (swapLocal a b F).grad q x = formSwap a b (F.grad (rotConfig (swapIso a b) q) x) := by
  ext i
  rw [formSwap_apply]
  change (swapLocal a b F).ambGrad q x i - ((q x : Amb n) i : ℂ) *
      ∑ j, ((q x : Amb n) j : ℂ) * (swapLocal a b F).ambGrad q x j =
    F.ambGrad (rotConfig (swapIso a b) q) x (Equiv.swap a b i) -
      ((rotConfig (swapIso a b) q x : Amb n) (Equiv.swap a b i) : ℂ) *
      ∑ j, ((rotConfig (swapIso a b) q x : Amb n) j : ℂ) *
        F.ambGrad (rotConfig (swapIso a b) q) x j
  rw [swapLocal_ambGrad, rotConfig_swap_apply, Equiv.swap_apply_self]
  congr 2
  rw [← Equiv.sum_comp (Equiv.swap a b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [swapLocal_ambGrad, rotConfig_swap_apply, Equiv.swap_apply_self]

/-! ### The graph and the semigroup -/

section Operators

variable [Fintype ι] [MeasurableSpace ι]
variable {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

private noncomputable def pairEquiv (a b : Fin n) : Config ι n × ι ≃ᵐ Config ι n × ι :=
  (configSwap a b).prodCongr (MeasurableEquiv.refl ι)

omit [Fintype ι] in
private theorem pairEquiv_apply (a b : Fin n) (z : Config ι n × ι) :
    pairEquiv a b z = (rotConfig (swapIso a b) z.1, z.2) := by
  rfl

private theorem pair_preserving (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    MeasurePreserving (pairEquiv a b) (μ.prod (Measure.count : Measure ι))
      (μ.prod Measure.count) :=
  h.prod (MeasurePreserving.id _)

/-- Composition of a square integrable function with the exchange. -/
noncomputable def funSwap (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    FunL2 μ →L[ℂ] FunL2 μ :=
  (PointLimit.lpPull (configSwap a b) h).toContinuousLinearEquiv.toContinuousLinearMap

omit [Fintype ι] [MeasurableSpace ι] [IsFiniteMeasure μ] in
theorem funSwap_ae (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) (f : FunL2 μ) :
    funSwap a b h f =ᵐ[μ] fun q => f (rotConfig (swapIso a b) q) :=
  PointLimit.lpPull_ae (configSwap a b) h f

omit [Fintype ι] [MeasurableSpace ι] [IsFiniteMeasure μ] in
theorem funSwap_inner (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (f g : FunL2 μ) : ⟪funSwap a b h f, funSwap a b h g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (PointLimit.lpPull (configSwap a b) h).inner_map_map f g

private noncomputable def gradSwap (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    FormL2 μ →L[ℂ] FormL2 μ :=
  (formSwap a b).compLpL 2 (μ.prod Measure.count) ∘L
    (PointLimit.lpPull (pairEquiv a b)
      (pair_preserving a b h)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem gradSwap_ae (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (f : FormL2 μ) :
    gradSwap a b h f =ᵐ[μ.prod Measure.count]
      fun z => formSwap a b (f (rotConfig (swapIso a b) z.1, z.2)) := by
  let P := PointLimit.lpPull (E := EuclideanSpace ℂ (Fin n)) (pairEquiv a b)
    (pair_preserving a b h)
  filter_upwards [(formSwap a b).coeFn_compLpL (P f),
    PointLimit.lpPull_ae (pairEquiv a b) (pair_preserving a b h) f] with z h₁ h₂
  change (formSwap a b).compLpL 2 (μ.prod Measure.count) (P f) z = _
  rw [h₁, h₂, pairEquiv_apply]

private theorem gradSwap_inner (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (f g : FormL2 μ) : ⟪gradSwap a b h f, gradSwap a b h g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let P := PointLimit.lpPull (E := EuclideanSpace ℂ (Fin n)) (pairEquiv a b)
    (pair_preserving a b h)
  refine Eq.trans ?_ (P.inner_map_map f g)
  change ⟪(formSwap a b).compLpL 2 (μ.prod Measure.count) (P f),
    (formSwap a b).compLpL 2 (μ.prod Measure.count) (P g)⟫_ℂ = _
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(formSwap a b).coeFn_compLpL (P f),
    (formSwap a b).coeFn_compLpL (P g)] with z h₁ h₂
  rw [h₁, h₂, formSwap_inner]

private noncomputable def graphSwap (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    WithLp 2 (FunL2 μ × FormL2 μ) →L[ℂ] WithLp 2 (FunL2 μ × FormL2 μ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).symm.toContinuousLinearMap ∘L
    ((funSwap a b h).prodMap (gradSwap a b h)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).toContinuousLinearMap

private theorem graphSwap_fst (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (p : WithLp 2 (FunL2 μ × FormL2 μ)) : (graphSwap a b h p).fst = funSwap a b h p.fst := rfl

private theorem graphSwap_snd (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (p : WithLp 2 (FunL2 μ × FormL2 μ)) : (graphSwap a b h p).snd = gradSwap a b h p.snd := rfl

private theorem graphSwap_inner (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (p q : WithLp 2 (FunL2 μ × FormL2 μ)) :
    ⟪graphSwap a b h p, graphSwap a b h q⟫_ℂ = ⟪p, q⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪funSwap a b h p.fst, funSwap a b h q.fst⟫_ℂ +
    ⟪gradSwap a b h p.snd, gradSwap a b h q.snd⟫_ℂ = _
  rw [funSwap_inner, gradSwap_inner]
  rfl

omit [Fintype ι] [MeasurableSpace ι] [IsFiniteMeasure μ] in
theorem funSwap_involutive (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    Function.Involutive (funSwap a b h) := by
  intro f
  apply Lp.ext
  filter_upwards [funSwap_ae a b h (funSwap a b h f),
    (funSwap_ae a b h f).comp_tendsto h.quasiMeasurePreserving.tendsto_ae] with q h₁ h₂
  change funSwap a b h f (rotConfig (swapIso a b) q) =
    f (rotConfig (swapIso a b) (rotConfig (swapIso a b) q)) at h₂
  rw [h₁, h₂, rotConfig_swap_involutive a b q]

private theorem gradSwap_involutive (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    Function.Involutive (gradSwap a b h) := by
  intro f
  apply Lp.ext
  filter_upwards [gradSwap_ae a b h (gradSwap a b h f), (gradSwap_ae a b h f).comp_tendsto
    (pair_preserving a b h).quasiMeasurePreserving.tendsto_ae] with z h₁ h₂
  change gradSwap a b h f (rotConfig (swapIso a b) z.1, z.2) =
    formSwap a b (f (rotConfig (swapIso a b) (rotConfig (swapIso a b) z.1), z.2)) at h₂
  rw [h₁, h₂, rotConfig_swap_involutive a b z.1]
  ext i
  rw [formSwap_apply, formSwap_apply, Equiv.swap_apply_self]

private theorem graphSwap_involutive (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ) :
    Function.Involutive (graphSwap a b h) := by
  intro p
  apply WithLp.ofLp_injective
  exact Prod.ext (funSwap_involutive a b h p.fst) (gradSwap_involutive a b h p.snd)

private theorem graphSwap_mem (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    {p : WithLp 2 (FunL2 μ × FormL2 μ)} (hp : p ∈ gradGraph μ) :
    graphSwap a b h p ∈ gradGraph μ := by
  let M := (gradGraph μ).comap (graphSwap a b h).toLinearMap
  have hM : IsClosed (M : Set (WithLp 2 (FunL2 μ × FormL2 μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (graphSwap a b h).continuous
  suffices gradGraph μ ≤ M from this hp
  apply Submodule.topologicalClosure_minimal _ _ hM
  apply Submodule.span_le.mpr
  rintro p ⟨F, hf, hd⟩
  change graphSwap a b h p ∈ gradGraph μ
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨swapLocal a b F, ?_, ?_⟩
  · rw [graphSwap_fst]
    filter_upwards [funSwap_ae a b h p.fst,
      hf.comp_tendsto h.quasiMeasurePreserving.tendsto_ae] with q h₁ h₂
    exact h₁.trans h₂
  · rw [graphSwap_snd]
    filter_upwards [gradSwap_ae a b h p.snd, hd.comp_tendsto
      (pair_preserving a b h).quasiMeasurePreserving.tendsto_ae] with z h₁ h₂
    change p.snd (rotConfig (swapIso a b) z.1, z.2) =
      F.grad (rotConfig (swapIso a b) z.1) z.2 at h₂
    rw [h₁, h₂, swapLocal_grad]

private theorem resolvent_swap (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (f : FunL2 μ) :
    graphResolvent (gradGraph μ) (funSwap a b h f) =
      funSwap a b h (graphResolvent (gradGraph μ) f) := by
  let v := inlL2 (FunL2 μ) (FormL2 μ) f
  let p := (gradGraph μ).starProjection v
  have hproj : (gradGraph μ).starProjection (graphSwap a b h v) = graphSwap a b h p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (graphSwap_mem a b h (Submodule.starProjection_apply_mem _ _))
    intro w hw
    have horth : ⟪v - p, graphSwap a b h w⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (graphSwap_mem a b h hw)
        ((gradGraph μ).sub_starProjection_mem_orthogonal v)
    calc
      ⟪graphSwap a b h v - graphSwap a b h p, w⟫_ℂ =
          ⟪graphSwap a b h (v - p), graphSwap a b h (graphSwap a b h w)⟫_ℂ := by
        rw [map_sub, graphSwap_involutive]
      _ = 0 := by rw [graphSwap_inner, horth]
  have hv : graphSwap a b h v = inlL2 (FunL2 μ) (FormL2 μ) (funSwap a b h f) := by
    change WithLp.toLp 2 (funSwap a b h f, gradSwap a b h 0) =
      WithLp.toLp 2 (funSwap a b h f, 0)
    rw [map_zero]
  rw [hv] at hproj
  exact congrArg WithLp.fst hproj

private noncomputable def swapRelation (a b : Fin n)
    (h : MeasurePreserving (configSwap a b) μ μ) :
    Submodule ℝ (WithLp 2 (FunL2 μ × FunL2 μ)) where
  carrier := {p | funSwap a b h p.fst = p.snd}
  zero_mem' := map_zero _
  add_mem' {p q} hp hq := by
    change funSwap a b h p.fst = p.snd at hp
    change funSwap a b h q.fst = q.snd at hq
    change funSwap a b h (p.fst + q.fst) = p.snd + q.snd
    rw [map_add, hp, hq]
  smul_mem' c p hp := by
    change funSwap a b h p.fst = p.snd at hp
    change funSwap a b h (c • p.fst) = c • p.snd
    have h₁ : (c : ℂ) • p.fst = c • p.fst := Complex.coe_smul c p.fst
    have h₂ : (c : ℂ) • p.snd = c • p.snd := Complex.coe_smul c p.snd
    rw [← h₁, ← h₂, map_smul, hp]

/-- If the law is invariant under the exchange of the coordinates `a, b`, its heat semigroup commutes with
this exchange. -/
theorem heat_swap (a b : Fin n) (h : MeasurePreserving (configSwap a b) μ μ)
    (hG : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (t : ℝ) (f : FunL2 μ) :
    heat μ t (funSwap a b h f) = funSwap a b h (heat μ t f) := by
  obtain ⟨P, hP, hR, hheat⟩ := ModelHeatCalculus.proof μ hG
  have hclosed : IsClosed (swapRelation a b h : Set (WithLp 2 (FunL2 μ × FunL2 μ))) :=
    isClosed_eq ((funSwap a b h).continuous.comp
      (WithLp.fstL 2 ℝ (FunL2 μ) (FunL2 μ)).continuous)
      (WithLp.sndL 2 ℝ (FunL2 μ) (FunL2 μ)).continuous
  have hmaps (x y : FunL2 μ) (hxy : WithLp.toLp 2 (x, y) ∈ swapRelation a b h) :
      WithLp.toLp 2 (P (resolventSymbol 1) x, P (resolventSymbol 1) y) ∈
        swapRelation a b h := by
    change funSwap a b h x = y at hxy
    change funSwap a b h (P (resolventSymbol 1) x) = P (resolventSymbol 1) y
    rw [← hR, ← resolvent_swap, hxy]
  let m (r : ℝ≥0) : ℝ := Real.exp (-max t 0 * (r : ℝ))
  have hm : Measurable m := by
    unfold m
    fun_prop
  have hb : ∃ C : ℝ, ∀ r, |m r| ≤ C :=
    ⟨1, fun r => by
      simpa only [Bg.Spectrum.heatSymbol, Complex.norm_real, Real.norm_eq_abs, m] using
        Bg.HeatCalculus.heatSymbol_bound t r⟩
  have hh := Bg.SpectrumIntertwining.proof (FunL2 μ) (FunL2 μ) P P hP.calculus hP.calculus
    (swapRelation a b h) hclosed hmaps m hm hb f (funSwap a b h f) rfl
  rw [hheat]
  exact Eq.symm hh

end Operators

end SigmaModel.SlowWave
