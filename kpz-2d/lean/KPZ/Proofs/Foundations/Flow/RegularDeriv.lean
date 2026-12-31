module

public import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Noise.UniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Differentiating regular white noise along smooth families

The locally uniform convergence of the white-noise expansion also applies to the
joint family of points and derivative directions. On compact sets of points and
unit directions this gives convergence of the derivatives in operator norm.
The proof uses the expansion from `KPZ.Proofs.Foundations.Noise.UniformConvergence`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {e : ℕ → NoiseSpace l}

private theorem ae_series_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hξ : IsRegularWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hd : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    {g : E → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun N a => Noise.seriesPartial e (ξ ∘ e) N (g a) ω)
      (fun a => ξ (g a) ω) atTop := by
  let L : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  have hG := hg.comp L.contDiff
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense (Fin (Module.finrank ℝ E) → ℝ)
  let : Countable S := hSc.to_subtype
  have heq := ae_all_iff.2 fun a : S =>
    Noise.seriesVersion_ae_eq_of_hasSum hξ.toIsWhiteNoise (Noise.orthogonal_of_orthonormal_nonzero he)
      (Noise.hasSum_inner_smul_of_dense he hd (g (L a)))
  filter_upwards [Noise.ae_tendstoLocallyUniformly_seriesPartial hξ.toIsWhiteNoise he hG,
    hξ.continuous_smooth _ (g ∘ L) hG, heq] with ω hlu hcont heqω
  have hsum (N : ℕ) : Continuous fun a => Noise.seriesPartial e (ξ ∘ e) N (g (L a)) ω := by
    unfold Noise.seriesPartial
    exact continuous_finsetSum _ fun i _ =>
      ((innerSL ℝ (e i)).continuous.comp hG.continuous).mul continuous_const
  have hevery : (fun a => Noise.seriesVersion e (ξ ∘ e) (g (L a)) ω) = fun a => ξ (g (L a)) ω :=
    Continuous.ext_on hSd (hlu.continuous (Eventually.of_forall hsum).frequently) hcont
      (fun a ha => heqω ⟨a, ha⟩)
  simp only [Function.comp_apply, hevery] at hlu
  apply tendstoLocallyUniformly_iff_forall_isCompact.2
  intro K hK
  have h := tendstoLocallyUniformly_iff_forall_isCompact.1 hlu (L.symm '' K)
    (hK.image L.symm.continuous)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with N hN a ha
  simpa only [L.apply_symm_apply] using hN (L.symm a) (mem_image_of_mem L.symm ha)

private noncomputable def fromCoordinates {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

private theorem fromCoordinates_eval {n : ℕ} (A : (Fin n → ℝ) →L[ℝ] ℝ) :
    fromCoordinates (fun i => A (Pi.single i 1)) = A := by
  classical
  ext x
  have hx : ∑ i : Fin n, x i • Pi.single i (1 : ℝ) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [fromCoordinates, mul_comm]

private theorem ae_hasFDerivAt_noise {n : ℕ} (hξ : IsRegularWhiteNoise l ξ P)
    {g : (Fin n → ℝ) → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, ∀ a, ∃ D : (Fin n → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun x => ξ (g x) ω) D a ∧ ∀ u, D u = ξ (fderiv ℝ g a u) ω := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace l) := Lp.SecondCountableTopology
  obtain ⟨e, he, hd⟩ := Noise.exists_dense_orthonormal_nonzero (H := NoiseSpace l)
  have hg' := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hG : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ g p.1 p.2) :=
    (hg'.comp contDiff_fst).clm_apply contDiff_snd
  filter_upwards [ae_series_along hξ he hd hg, ae_series_along hξ he hd hG] with ω h₀ h₁
  let L (N : ℕ) : NoiseSpace l →L[ℝ] ℝ :=
    ∑ i ∈ Finset.range N, ξ (e i) ω • innerSL ℝ (e i)
  have hL (N : ℕ) (h : NoiseSpace l) : L N h = Noise.seriesPartial e (ξ ∘ e) N h ω := by
    simp [L, Noise.seriesPartial, mul_comm]
  let D (a : Fin n → ℝ) := fromCoordinates (fun i => ξ (fderiv ℝ g a (Pi.single i 1)) ω)
  let Dn (N : ℕ) (a : Fin n → ℝ) := (L N).comp (fderiv ℝ g a)
  have hD (a u) : D a u = ξ (fderiv ℝ g a u) ω := by
    have hu := h₁.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (a, u))
    have hi (i : Fin n) := h₁.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (a, Pi.single i 1))
    have hsum := tendsto_finsetSum Finset.univ fun i _ => (hi i).mul
      (tendsto_const_nhds (x := u i))
    apply tendsto_nhds_unique _ hu
    have hDn (N : ℕ) :
        (∑ i, Noise.seriesPartial e (ξ ∘ e) N (fderiv ℝ g a (Pi.single i 1)) ω * u i) =
          Noise.seriesPartial e (ξ ∘ e) N (fderiv ℝ g a u) ω := by
      have hcoord := congrArg (fun A : (Fin n → ℝ) →L[ℝ] ℝ => A u)
        (fromCoordinates_eval (Dn N a))
      simpa only [fromCoordinates, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Dn, ContinuousLinearMap.comp_apply, hL] using hcoord
    simpa only [Prod.fst, Prod.snd, hDn, fromCoordinates, D, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul] using hsum
  have hconv : TendstoLocallyUniformly Dn D atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.2
    intro K hK
    have h := tendstoLocallyUniformly_iff_forall_isCompact.1 h₁
      (K ×ˢ Metric.closedBall 0 1) (hK.prod (isCompact_closedBall _ _))
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (by positivity)] with N hN a ha
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    have hmem : (a, u) ∈ K ×ˢ Metric.closedBall 0 1 :=
      ⟨ha, by rw [Metric.mem_closedBall, dist_zero_right, hu]⟩
    simpa only [sub_apply, hD, Dn, ContinuousLinearMap.comp_apply, hL,
      dist_eq_norm] using (hN (a, u) hmem).le
  intro a
  refine ⟨D a, ?_, hD a⟩
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    hconv.tendstoLocallyUniformlyOn (f := fun N a => L N (g a)) _ _ (mem_univ a)
  · intro N x _
    exact (L N).hasFDerivAt.comp x ((hg.differentiable (by simp)) x).hasFDerivAt
  · intro x _
    simpa only [hL] using h₀.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)

private theorem ae_contDiff_noise_nat (k : ℕ) (hξ : IsRegularWhiteNoise l ξ P)
    {n : ℕ} {g : (Fin n → ℝ) → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, ContDiff ℝ k (fun a => ξ (g a) ω) := by
  induction k generalizing g with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using hξ.continuous_smooth n g hg
  | succ k ih =>
    have hg' := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hpartial (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun a => fderiv ℝ g a (Pi.single i 1)) :=
      hg'.clm_apply contDiff_const
    filter_upwards [ae_hasFDerivAt_noise hξ hg, ae_all_iff.2 fun i => ih (hpartial i)]
      with ω hder hpartialω
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hdiff a := (hder a).choose_spec.1
    refine ⟨fun a => (hdiff a).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ (fun a => ξ (g a) ω) =
        fun a => fromCoordinates (fun i => ξ (fderiv ℝ g a (Pi.single i 1)) ω) := by
      funext a
      rw [(hdiff a).fderiv]
      have hc (i : Fin n) := (hder a).choose_spec.2 (Pi.single i 1)
      rw [← show (fun i => (hder a).choose (Pi.single i 1)) =
          (fun i => ξ (fderiv ℝ g a (Pi.single i 1)) ω) from funext hc]
      exact (fromCoordinates_eval _).symm
    rw [heq]
    exact ContDiff.sum fun i _ => (hpartialω i).smul_const _

/-- Almost surely a smooth family can be differentiated inside regular white noise. -/
public theorem regularDeriv : RegularDeriv.Stmt := by
  intro l Ω _ P _ ξ hξ n g hg
  filter_upwards [ae_all_iff.2 fun k => ae_contDiff_noise_nat k hξ hg, ae_hasFDerivAt_noise hξ hg]
    with ω hs hD
  refine ⟨contDiff_infty.2 hs, fun a u => ?_⟩
  obtain ⟨D, hD, hfu⟩ := hD a
  rw [hD.fderiv, hfu]

end KPZ.Foundations
