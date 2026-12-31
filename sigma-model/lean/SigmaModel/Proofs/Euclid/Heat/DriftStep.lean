module

public import SigmaModel.Proofs.Euclid.Heat.Taylor
public import SigmaModel.Proofs.Euclid.Heat.PathBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The deterministic drift correction in a small heat step, P2:L2570, L2616.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SigmaModel.EuclidHeatTools

open EuclidFlowTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem scaled_drift_tendsto {γ b : ℝ} {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hN : N.IsBrownian b) (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (ξ : N.Ω) (z : EuclidCoords ι d) :
    Tendsto (fun h : ℝ => h⁻¹ • (X ξ z h - (z+N.path ξ h))) (𝓝[>] 0)
      (𝓝 (-euclidGrad W z)) := by
  let g s := euclidGrad W (X ξ z s)
  have hg : Continuous g := (contDiff_grad hW.2.1).continuous.comp (hX.2 ξ z).1
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 0) hg.stronglyMeasurable.stronglyMeasurableAtFilter
    hg.continuousAt).neg
  have he := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Set.Ici 0))
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext; simp
  rw [hset] at he
  change Tendsto (fun h => slope (fun u => -(∫ s in 0..u, g s)) 0 h)
    (𝓝[>] 0) (𝓝 (-g 0)) at he
  simp only [slope_def_module, sub_zero, intervalIntegral.integral_same, neg_zero,
    g, initial_value hN hX ξ z] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [(hX.2 ξ z).2 h hh.le]
  congr 1
  abel

private theorem drift_quotient_tendsto {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hN : N.IsBrownian b) (hW : EuclidPotential W γ) (hX : X.IsSolution N W)
    (hf : Bg.HasPolynomialJets f) (ξ : N.Ω) (z : EuclidCoords ι d) :
    Tendsto (fun h : ℝ => (f (X ξ z h) - f (z+N.path ξ h))/h) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f z (-euclidGrad W z))) := by
  let A h := X ξ z h
  let B h := z+N.path ξ h
  choose c hc he using fun h => scalar_mean_value (hf.1.differentiable (by simp)) (B h) (A h)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 z) := by
    have h := (hX.2 ξ z).1.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)
    change Tendsto A (𝓝[>] 0) (𝓝 (X ξ z 0)) at h
    rwa [initial_value hN hX ξ z] at h
  have hB : Tendsto B (𝓝[>] 0) (𝓝 z) := by
    have h := (continuous_const.add (hN.2.2.1 ξ).1 : Continuous B).continuousAt
      (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)
    change Tendsto B (𝓝[>] 0) (𝓝 (z + N.path ξ 0)) at h
    rwa [(hN.2.2.1 ξ).2, add_zero] at h
  have hv : Tendsto (fun h => c h • (A h-B h)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun h => ‖A h-B h‖) (fun h => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (hc h).1.le]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc h).2.le (norm_nonneg (A h-B h))
    · simpa only [sub_self, norm_zero] using (hA.sub hB).norm
  have hp : Tendsto (fun h => B h+c h • (A h-B h)) (𝓝[>] 0) (𝓝 z) := by
    simpa only [add_zero] using hB.add hv
  have hD : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by simp)
  have hD' : Tendsto (fun h => fderiv ℝ f (B h+c h • (A h-B h))) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f z)) := (hD.continuousAt (x := z)).tendsto.comp hp
  have hEval : Continuous (fun p : (EuclidCoords ι d →L[ℝ] ℝ) × EuclidCoords ι d =>
      p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have ht := hEval.continuousAt.tendsto.comp
    (hD'.prodMk_nhds (scaled_drift_tendsto hN hW hX ξ z))
  apply ht.congr'
  filter_upwards [] with h
  change fderiv ℝ f (B h+c h • (A h-B h)) (h⁻¹ • (A h-B h)) =
    (f (A h) - f (B h))/h
  rw [map_smul, smul_eq_mul, he h]
  ring

private theorem grad_norm_le (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) :
    ‖euclidGrad W z‖ ≤ ‖iteratedFDeriv ℝ 1 W z‖ := by
  rw [norm_iteratedFDeriv_one]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro c
  simpa [euclidGrad, Bg.coordDeriv, Pi.norm_single] using
    (fderiv ℝ W z).le_opNorm (Pi.single c (1 : ℝ))

private theorem drift_displacement_bound {W : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N} {h : ℝ} (hh : 0 ≤ h)
    (hX : X.IsSolution N W)
    (ξ : N.Ω) (z : EuclidCoords ι d) {D : ℝ}
    (hD : ∀ t ∈ Icc 0 h, ‖euclidGrad W (X ξ z t)‖ ≤ D) :
    ‖X ξ z h - (z+N.path ξ h)‖ ≤ D*h := by
  rw [(hX.2 ξ z).2 h hh]
  rw [show z+N.path ξ h - (∫ u in 0..h, euclidGrad W (X ξ z u)) -
      (z+N.path ξ h) = -(∫ u in 0..h, euclidGrad W (X ξ z u)) by abel, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans_eq ?_
  · intro u hu
    rw [uIoc_of_le hh] at hu
    exact hD u (Ioc_subset_Icc_self hu)
  · rw [sub_zero, abs_of_nonneg hh]

omit [DecidableEq ι] in
private theorem norm_convex_combination_le {x y : EuclidCoords ι d} {c R : ℝ}
    (hc : c ∈ Icc 0 1) (hx : 1+‖x‖ ≤ R) (hy : 1+‖y‖ ≤ R) :
    1+‖x+c • (y-x)‖ ≤ R := by
  have he : x+c • (y-x) = (1-c) • x+c • y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [he]
  have h := norm_add_le ((1-c) • x) (c • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc.2),
    Real.norm_of_nonneg hc.1] at h
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hc.2),
    mul_le_mul_of_nonneg_left hy hc.1]

private theorem drift_pointwise_bound {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N} (B : FlowBounds X 1)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f)
    {C D : ℝ} {k l : ℕ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCf : ∀ z, ‖iteratedFDeriv ℝ 1 f z‖ ≤ C*(1+‖z‖)^k)
    (hDw : ∀ z, ‖iteratedFDeriv ℝ 1 W z‖ ≤ D*(1+‖z‖)^l)
    (ξ : N.Ω) (z : EuclidCoords ι d) {h : ℝ} (hh : h ∈ Ioc 0 1) :
    ‖(f (X ξ z h)-f (z+N.path ξ h))/h‖ ≤
      C*D*(B.A * ((1+‖z‖)*(1+B.m ξ))^B.k)^(k+l) := by
  let R := B.A * ((1+‖z‖)*(1+B.m ξ))^B.k
  have hR : 0 ≤ R := by dsimp [R]; positivity [B.A_one, B.nonneg ξ]
  have hXh := B.flow_bound ξ z h ⟨hh.1.le,hh.2⟩
  have hYh := B.noise_bound ξ z h ⟨hh.1.le,hh.2⟩
  have hdelta := drift_displacement_bound hh.1.le hX ξ z (D := D*R^l)
    (fun t ht => (grad_norm_le W _).trans ((hDw _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (B.flow_bound ξ z t ⟨ht.1,ht.2.trans hh.2⟩) _) hD)))
  obtain ⟨c,hc,he⟩ := scalar_mean_value (hf.1.differentiable (by simp))
    (z+N.path ξ h) (X ξ z h)
  rw [he, norm_div, Real.norm_of_nonneg hh.1.le, div_le_iff₀ hh.1]
  have hP := norm_convex_combination_le (Ioo_subset_Icc_self hc) hYh hXh
  calc
    _ ≤ ‖fderiv ℝ f (z+N.path ξ h+c • (X ξ z h-(z+N.path ξ h)))‖ *
          ‖X ξ z h-(z+N.path ξ h)‖ := (fderiv ℝ f _).le_opNorm _
    _ ≤ (C*R^k) * (D*R^l*h) := by
      gcongr
      · rw [← norm_iteratedFDeriv_one]
        exact (hCf _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hP _) hC)
    _ = _ := by rw [pow_add]; ring

/-- The drift contribution to the small-time difference quotient. -/
theorem drift_step {γ b : ℝ} {W f : EuclidCoords ι d → ℝ}
    {N : EuclidNoise ι d} {X : EuclidFlow N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (hf : Bg.HasPolynomialJets f) :
    letI := N.space
    let Q := fun z h => ∫ ξ, (f (X ξ z h) - f (z+N.path ξ h))/h ∂N.law
    (∀ z, Tendsto (Q z) (𝓝[>] 0) (𝓝 (fderiv ℝ f z (-euclidGrad W z)))) ∧
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z h, h ∈ Ioc 0 1 →
      ‖Q z h‖ ≤ C*(1+‖z‖)^k := by
  let _ := N.space
  have _ := hN.1
  obtain ⟨B⟩ := flow_bounds hb hN hW hX (T := 1) zero_le_one
  obtain ⟨C,k,hC,hCf⟩ := hf.2 1
  obtain ⟨D,l,hD,hDw⟩ := hW.2.1.2 1
  let q := B.k*(k+l)
  let A := C*D*B.A^(k+l)
  have hA : 0 ≤ A := by dsimp [A]; positivity [B.A_one]
  have hbound (z : EuclidCoords ι d) (h : ℝ) (hh : h ∈ Ioc 0 1) (ξ : N.Ω) :
      ‖(f (X ξ z h) - f (z+N.path ξ h))/h‖ ≤
        A*(1+‖z‖)^q*(1+B.m ξ)^q := by
    refine (drift_pointwise_bound B hX hf hC hD hCf hDw ξ z hh).trans_eq ?_
    dsimp [A,q]
    rw [mul_pow, ← pow_mul, mul_pow]
    ring
  have hm (z : EuclidCoords ι d) (h : ℝ) :
      Measurable (fun ξ => (f (X ξ z h)-f (z+N.path ξ h))/h) := by
    have h1 : Measurable (fun ξ => f (X ξ z h)) := hf.1.continuous.measurable.comp (hX.1.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
    have h2 : Measurable (fun ξ => f (z+N.path ξ h)) := hf.1.continuous.measurable.comp
      (measurable_const.add (noise_eval_measurable hN h))
    exact (h1.sub h2).div_const _
  have hi z h (hh : h ∈ Ioc 0 1) :
      Integrable (fun ξ => (f (X ξ z h)-f (z+N.path ξ h))/h) N.law :=
    ((B.moments q).const_mul (A*(1+‖z‖)^q)).mono' (hm z h).aestronglyMeasurable
      (ae_of_all _ (hbound z h hh))
  refine ⟨fun z => ?_, ?_⟩
  · have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
    have hl := tendsto_integral_filter_of_dominated_convergence
      (μ := N.law) (F := fun h ξ => (f (X ξ z h)-f (z+N.path ξ h))/h)
      (f := fun _ => fderiv ℝ f z (-euclidGrad W z))
      (fun ξ => A*(1+‖z‖)^q*(1+B.m ξ)^q)
      (Eventually.of_forall fun h => (hm z h).aestronglyMeasurable)
      (he.mono fun h hh => ae_of_all _ (hbound z h hh))
      ((B.moments q).const_mul _) (ae_of_all _ fun ξ => drift_quotient_tendsto hN hW hX hf ξ z)
    simpa only [integral_const, probReal_univ, one_smul] using hl
  · let J := ∫ ξ, (1+B.m ξ)^q ∂N.law
    have hJ : 0 ≤ J := integral_nonneg fun ξ => by positivity [B.nonneg ξ]
    refine ⟨A*J,q,mul_nonneg hA hJ,fun z h hh => ?_⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ ξ, A*(1+‖z‖)^q*(1+B.m ξ)^q ∂N.law :=
        integral_mono (hi z h hh).norm ((B.moments q).const_mul _) (hbound z h hh)
      _ = _ := by rw [integral_const_mul]; change A*(1+‖z‖)^q*J = _; ring

end SigmaModel.EuclidHeatTools
