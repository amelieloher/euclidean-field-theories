module

public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Oper.Uniqueness.Intertwining
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# ModelHeatReal

Conjugation preserves the gradient graph of L213–L225. The resolvent and heat
operators therefore preserve real functions, as needed for the pairing at L462.
-/

public section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace NNReal

namespace SigmaModel

open Bg.Spectrum (IsFormCalculus resolventSymbol)

universe u

private noncomputable def scalarConj : ℂ →SL[starRingEnd ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' := map_mul _
  cont := Complex.continuous_conj

private noncomputable def vectorConj {n : ℕ} :
    EuclideanSpace ℂ (Fin n) →SL[starRingEnd ℂ] EuclideanSpace ℂ (Fin n) where
  toFun := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin n => Complex.conjLIE)
  map_add' x y := by
    ext i
    exact map_add conj (x i) (y i)
  map_smul' c x := by
    ext i
    exact map_mul conj c (x i)
  cont := (LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Fin n => Complex.conjLIE)).continuous

variable {ι : Type u} {n : ℕ}

private noncomputable def conjLocal (F : LocalFun ι n) : LocalFun ι n where
  sites := F.sites
  toFun := Complex.conjCLE ∘ F.toFun
  smooth := Complex.conjCLE.toContinuousLinearMap.contDiff.comp F.smooth

private theorem conjLocal_ambGrad (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) :
    (conjLocal F).ambGrad q x i = conj (F.ambGrad q x i) := by
  classical
  by_cases hx : x ∈ F.sites
  · let K := Complex.conjCLE.toContinuousLinearMap
    have hF := F.smooth.differentiable (by simp)
    unfold LocalFun.ambGrad
    rw [dite_eq_left (show x ∈ (conjLocal F).sites from hx), dite_eq_left hx]
    let a : F.sites → Amb n := fun y => (q y : Amb n)
    let v : F.sites → Amb n := Pi.single ⟨x, hx⟩ (EuclideanSpace.single i (1 : ℝ))
    change fderiv ℝ (K ∘ F.toFun) a v = conj (fderiv ℝ F.toFun a v)
    rw [fderiv_comp a K.differentiableAt (hF a), K.fderiv]
    rfl
  · simp [LocalFun.ambGrad, conjLocal, hx]

private theorem conjLocal_grad (F : LocalFun ι n) (q : Config ι n) (x : ι) :
    (conjLocal F).grad q x = vectorConj (F.grad q x) := by
  ext i
  change (conjLocal F).ambGrad q x i -
      ((q x : Amb n) i : ℂ) * ∑ j, ((q x : Amb n) j : ℂ) * (conjLocal F).ambGrad q x j =
    conj (F.ambGrad q x i - ((q x : Amb n) i : ℂ) *
      ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j)
  simp only [conjLocal_ambGrad, map_sub, map_mul, map_sum, Complex.conj_ofReal]

private theorem vectorConj_involutive :
    Function.Involutive (vectorConj (n := n)) := by
  intro x
  ext i
  exact Complex.conj_conj (x i)

private theorem vectorConj_inner (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪vectorConj x, vectorConj y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul]
  rfl

section LiftConjugation

variable {α E : Type*} [MeasurableSpace α] {ν : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : E →SL[starRingEnd ℂ] E)

private theorem lpConj_involutive (hJ : Function.Involutive J) :
    Function.Involutive (J.compLpL 2 ν) := by
  intro f
  apply Lp.ext
  filter_upwards [J.coeFn_compLpL (J.compLpL 2 ν f), J.coeFn_compLpL f] with a ha hb
  rw [ha, hb, hJ]

private theorem lpConj_inner (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = conj ⟪x, y⟫_ℂ)
    (f g : Lp E 2 ν) :
    ⟪J.compLpL 2 ν f, J.compLpL 2 ν g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [J.coeFn_compLpL f, J.coeFn_compLpL g] with a ha hb
  rw [ha, hb, hJ]

end LiftConjugation

variable [MeasurableSpace ι] {μ : Measure (Config ι n)}

private noncomputable def funConj (μ : Measure (Config ι n)) :
    FunL2 μ →SL[starRingEnd ℂ] FunL2 μ :=
  scalarConj.compLpL 2 μ

private noncomputable def formConj (μ : Measure (Config ι n)) :
    FormL2 μ →SL[starRingEnd ℂ] FormL2 μ :=
  vectorConj.compLpL 2 (μ.prod Measure.count)

private noncomputable def graphConj (μ : Measure (Config ι n)) :
    WithLp 2 (FunL2 μ × FormL2 μ) →SL[starRingEnd ℂ] WithLp 2 (FunL2 μ × FormL2 μ) where
  toFun p := WithLp.toLp 2 (funConj μ p.fst, formConj μ p.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_add (funConj μ) x.fst y.fst) (map_add (formConj μ) x.snd y.snd)
  map_smul' c p := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_smulₛₗ (funConj μ) c p.fst) (map_smulₛₗ (formConj μ) c p.snd)
  cont := by
    change Continuous fun p : WithLp 2 (FunL2 μ × FormL2 μ) =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (FunL2 μ) (FormL2 μ)).symm
        (funConj μ p.fst, formConj μ p.snd)
    have hfst := (WithLp.fstL 2 ℝ (FunL2 μ) (FormL2 μ)).continuous
    have hsnd := (WithLp.sndL 2 ℝ (FunL2 μ) (FormL2 μ)).continuous
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (FunL2 μ) (FormL2 μ)).symm.continuous.comp
      (((funConj μ).continuous.comp hfst).prodMk ((formConj μ).continuous.comp hsnd))

private theorem graphConj_mem_of_localFun (p : WithLp 2 (FunL2 μ × FormL2 μ))
    (F : LocalFun ι n) (hf : p.fst =ᵐ[μ] F.val)
    (hd : p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2) :
    graphConj μ p ∈ gradGraph μ := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨conjLocal F, ?_, ?_⟩
  · change funConj μ p.fst =ᵐ[μ] (conjLocal F).val
    filter_upwards [scalarConj.coeFn_compLpL p.fst, hf] with q hq hF
    rw [funConj, hq, hF]
    rfl
  · change formConj μ p.snd =ᵐ[μ.prod Measure.count] fun z => (conjLocal F).grad z.1 z.2
    filter_upwards [vectorConj.coeFn_compLpL p.snd, hd] with z hz hF
    rw [formConj, hz, hF, conjLocal_grad]

private theorem graphConj_mem {p : WithLp 2 (FunL2 μ × FormL2 μ)} (hp : p ∈ gradGraph μ) :
    graphConj μ p ∈ gradGraph μ := by
  let S : Set (WithLp 2 (FunL2 μ × FormL2 μ)) :=
    {p | ∃ F : LocalFun ι n, p.fst =ᵐ[μ] F.val ∧
      p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2}
  have hspan : Submodule.span ℂ S ≤ (gradGraph μ).comap (graphConj μ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro p ⟨F, hf, hd⟩
    exact graphConj_mem_of_localFun p F hf hd
  have hm : Set.MapsTo (graphConj μ) (Submodule.span ℂ S : Set _) (gradGraph μ : Set _) :=
    fun _ hx => hspan hx
  have hclosed : IsClosed (gradGraph μ : Set (WithLp 2 (FunL2 μ × FormL2 μ))) := by
    unfold gradGraph
    exact Submodule.isClosed_topologicalClosure _
  have hcl := hm.closure (graphConj μ).continuous hp
  rw [hclosed.closure_eq] at hcl
  exact hcl

private theorem graphConj_involutive : Function.Involutive (graphConj μ) := by
  intro p
  apply WithLp.ofLp_injective
  exact Prod.ext (lpConj_involutive scalarConj Complex.conj_conj p.fst)
    (lpConj_involutive vectorConj vectorConj_involutive p.snd)

omit [MeasurableSpace ι] in
private theorem funConj_inner (f g : FunL2 μ) :
    ⟪funConj μ f, funConj μ g⟫_ℂ = conj ⟪f, g⟫_ℂ :=
  lpConj_inner scalarConj (fun x y => by
    change conj y * conj (conj x) = conj (y * conj x)
    exact (map_mul conj y (conj x)).symm) f g

private theorem graphConj_inner (p q : WithLp 2 (FunL2 μ × FormL2 μ)) :
    ⟪graphConj μ p, graphConj μ q⟫_ℂ = conj ⟪p, q⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, map_add]
  change ⟪funConj μ p.fst, funConj μ q.fst⟫_ℂ + ⟪formConj μ p.snd, formConj μ q.snd⟫_ℂ =
    conj ⟪p.fst, q.fst⟫_ℂ + conj ⟪p.snd, q.snd⟫_ℂ
  rw [funConj_inner, formConj, lpConj_inner vectorConj vectorConj_inner]

private theorem resolvent_funConj (f : FunL2 μ) :
    graphResolvent (gradGraph μ) (funConj μ f) =
      funConj μ (graphResolvent (gradGraph μ) f) := by
  let v := inlL2 (FunL2 μ) (FormL2 μ) f
  let p := (gradGraph μ).starProjection v
  have hproj : (gradGraph μ).starProjection (graphConj μ v) = graphConj μ p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (graphConj_mem (Submodule.starProjection_apply_mem _ _))
    intro w hw
    have horth : ⟪v - p, graphConj μ w⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (graphConj_mem hw)
        ((gradGraph μ).sub_starProjection_mem_orthogonal v)
    calc
      ⟪graphConj μ v - graphConj μ p, w⟫_ℂ =
          ⟪graphConj μ (v - p), graphConj μ (graphConj μ w)⟫_ℂ := by
        rw [map_sub, graphConj_involutive]
      _ = 0 := by rw [graphConj_inner, horth, map_zero]
  have hv : graphConj μ v = inlL2 (FunL2 μ) (FormL2 μ) (funConj μ f) := by
    change WithLp.toLp 2 (funConj μ f, formConj μ 0) = WithLp.toLp 2 (funConj μ f, 0)
    rw [map_zero]
  rw [hv] at hproj
  exact congrArg WithLp.fst hproj

private noncomputable def realFirst (μ : Measure (Config ι n)) :
    Submodule ℝ (WithLp 2 (FunL2 μ × FunL2 μ)) where
  carrier := {p | funConj μ p.fst = p.fst}
  zero_mem' := map_zero _
  add_mem' {p q} hp hq := by
    change funConj μ p.fst = p.fst at hp
    change funConj μ q.fst = q.fst at hq
    change funConj μ (p.fst + q.fst) = p.fst + q.fst
    rw [map_add, hp, hq]
  smul_mem' c p hp := by
    change funConj μ p.fst = p.fst at hp
    change funConj μ (c • p.fst) = c • p.fst
    have hc : (c : ℂ) • p.fst = c • p.fst := Complex.coe_smul c p.fst
    rw [← hc, map_smulₛₗ, Complex.conj_ofReal, hp]

omit [MeasurableSpace ι] in
private theorem realFirst_closed :
    IsClosed (realFirst μ : Set (WithLp 2 (FunL2 μ × FunL2 μ))) :=
  isClosed_eq ((funConj μ).continuous.comp (WithLp.fstL 2 ℝ (FunL2 μ) (FunL2 μ)).continuous)
    (WithLp.fstL 2 ℝ (FunL2 μ) (FunL2 μ)).continuous

private theorem heat_funConj_fixed (hG : Bg.Spectrum.IsClosedGraph (gradGraph μ))
    (t : ℝ) (f : FunL2 μ) (hf : funConj μ f = f) :
    funConj μ (heat μ t f) = heat μ t f := by
  obtain ⟨P, hP, hR, hheat⟩ := ModelHeatCalculus.proof μ hG
  have hmaps (x y : FunL2 μ) (hxy : WithLp.toLp 2 (x, y) ∈ realFirst μ) :
      WithLp.toLp 2 (P (resolventSymbol 1) x, P (resolventSymbol 1) y) ∈ realFirst μ := by
    change funConj μ x = x at hxy
    change funConj μ (P (resolventSymbol 1) x) = P (resolventSymbol 1) x
    rw [← hR, ← resolvent_funConj, hxy]
  let m (r : ℝ≥0) : ℝ := Real.exp (-max t 0 * (r : ℝ))
  have hm : Measurable m := by
    unfold m
    fun_prop
  have hb : ∃ C : ℝ, ∀ r, |m r| ≤ C :=
    ⟨1, fun r => by
      simpa only [Bg.Spectrum.heatSymbol, Complex.norm_real, Real.norm_eq_abs, m] using
        Bg.HeatCalculus.heatSymbol_bound t r⟩
  have h := Bg.SpectrumIntertwining.proof (FunL2 μ) (FunL2 μ) P P hP.calculus hP.calculus
    (realFirst μ) realFirst_closed hmaps m hm hb f 0 hf
  rw [hheat]
  exact h

omit [MeasurableSpace ι] in
private theorem funConj_eq_self_iff (f : FunL2 μ) :
    funConj μ f = f ↔ ∀ᵐ q ∂μ, (f q).im = 0 := by
  have hcoe := scalarConj.coeFn_compLpL f
  change (funConj μ f : Config ι n → ℂ) =ᵐ[μ] fun q => conj (f q) at hcoe
  constructor
  · intro hf
    rw [hf] at hcoe
    exact hcoe.mono fun q hq => Complex.conj_eq_iff_im.mp hq.symm
  · intro hf
    apply Lp.ext
    exact hcoe.trans (hf.mono fun q hq => Complex.conj_eq_iff_im.mpr hq)

theorem ModelHeatReal.proof : ModelHeatReal.Stmt := by
  intro ι _ _ _ n μ _ hG t f hf
  exact (funConj_eq_self_iff _).mp
    (heat_funConj_fixed hG t f ((funConj_eq_self_iff f).mpr hf))

end SigmaModel
