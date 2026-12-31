module

public import SigmaModel.Proofs.Lift.JointDivergence.Source
public import SigmaModel.Proofs.Lift.JointDivergence.Linear
public import SigmaModel.Proofs.Lift.JointDivergence.Frame
public import SigmaModel.Proofs.Lift.FlatScore.Proof
public import SigmaModel.Proofs.Tools.Jet.Conversions

/-!
# Prepared common-coordinate data for LiftJointDivergence
L3883–L3888 and L4052–L4056. Clip the output outside the comparison box;
on a neighbourhood of the box this is the identity.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open Filter Set Metric

namespace SigmaModel.LiftJointDivergenceProof

open Bg LiftInverseSource LiftUncutSmoothProof
open LiftFlatScore (radius scale Coarse)
noncomputable section

variable {n L : ℕ} [NeZero L]

abbrev OutputBox (D : LiftStepData n L) :=
  {w : D.OutputCoord → ℝ | ‖w‖ ≤ Real.log D.strength ^ 45}

private theorem slice_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {r : ℕ}
    {w : E} {z : F} {B : ℝ} (hf : LiftFlatScore.JetAt r f (w,z) B) :
    LiftFlatScore.JetAt r (fun z => f (w,z)) z B := by
  let L := ContinuousLinearMap.inr ℝ E F
  have h := LiftFlatScore.JetAt.affine L (w,0) (by simpa [L] using hf :
    LiftFlatScore.JetAt r f ((w,0) + L z) B)
  rw [max_eq_left (ContinuousLinearMap.norm_inr_le_one ..), one_pow, mul_one] at h
  simpa [L] using h

private theorem output_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {r : ℕ}
    {w : E} {B : ℝ} (hf : LiftFlatScore.JetAt r f (w,0) B) :
    LiftFlatScore.JetAt r (fun w => f (w,0)) w B := by
  let L := ContinuousLinearMap.inl ℝ E F
  have h := LiftFlatScore.JetAt.affine L 0
    (by simpa [L] using hf : LiftFlatScore.JetAt r f (0 + L w) B)
  rw [max_eq_left (ContinuousLinearMap.norm_inl_le_one ..), one_pow, mul_one] at h
  simpa [L] using h

private theorem score_smooth {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    (W : (Y → ℝ) × (I → ℝ) → ℝ) (hW : ContDiff ℝ (⊤ : ENat) W) (i : I) :
    ContDiff ℝ (⊤ : ENat) (fun p : (Y → ℝ) × (I → ℝ) => coordDeriv i (fun z => W (p.1,z)) p.2) := by
  let L := ContinuousLinearMap.inr ℝ (Y → ℝ) (I → ℝ)
  have he (p : (Y → ℝ) × (I → ℝ)) : coordDeriv i (fun z => W (p.1,z)) p.2 =
      fderiv ℝ W p (0, Pi.single i 1) := by
    have hI : HasFDerivAt (fun z : I → ℝ => (p.1,z)) L p.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := (hW.differentiable (by simp) p).hasFDerivAt.comp p.2 hI
    rw [coordDeriv]
    change fderiv ℝ (W ∘ fun z => (p.1,z)) p.2 (Pi.single i 1) = _
    rw [h.fderiv]
    rfl
  simp_rw [he]
  exact (hW.fderiv_right (by simp)).clm_apply contDiff_const

/-- Fixed chart parameters and all the uniform bounds needed by the scalar inverse. -/
structure Prepared (D : LiftStepData n L) (e : Sph n) (α : LiftLabel (Coarse D) n)
    (c C B : ℝ) (d E : ℕ) where
  H : (D.OutputCoord → ℝ) → Matrix D.InputCoord D.InputCoord ℝ
  linear : (D.OutputCoord → ℝ) → D.InputCoord → ℝ
  W : D.CommonCoords → ℝ
  f : D.CommonCoords → ℝ
  H_eq : ∀ w ∈ OutputBox D, H w = commonPrecision D.chart e w
  linear_eq : ∀ w ∈ OutputBox D, linear w = commonLinear D.chart e w
  W_eq : ∀ w ∈ OutputBox D, ∀ z, W (w,z) = commonPerturbation D e (w,z)
  f_eq : ∀ w ∈ OutputBox D, ∀ z, f (w,z) =
    commonUncentered D e α (w,z) - commonUncentered D e α (w,0)
  H_smooth : ContDiff ℝ (⊤ : ENat) H
  linear_smooth : ContDiff ℝ (⊤ : ENat) linear
  W_smooth : ContDiff ℝ (⊤ : ENat) W
  f_smooth : ContDiff ℝ (⊤ : ENat) f
  data : ∀ w ∈ OutputBox D, LiftInverseData c C B D.strength 80 d (H w) (linear w)
    (fun z => W (w,z))
  H_jet : ∀ w ∈ OutputBox D, LiftFlatScore.JetAt 4 H w (B * Real.log D.strength ^ d)
  linear_jet : ∀ w ∈ OutputBox D, LiftFlatScore.JetAt 4 linear w (B * Real.log D.strength ^ d)
  score_jet : ∀ i (p : D.CommonCoords), p.1 ∈ OutputBox D →
    LiftFlatScore.JetAt 4 (fun p => coordDeriv i (fun z => W (p.1,z)) p.2) p
      (B * D.strength⁻¹ * Real.log D.strength ^ d)
  f_poly : ∀ w ∈ OutputBox D, HasPolynomialJets (fun z => f (w,z))
  f_jet : ∀ p : D.CommonCoords, p.1 ∈ OutputBox D →
    LiftFlatScore.JetAt 4 f p (B * D.strength ^ E)
  source0_jet : LiftJetLe 1 (OutputBox D) (B * D.strength ^ E)
    (fun w => commonUncentered D e α (w,0))
  parent_W_poly : ∀ w ∈ OutputBox D, HasPolynomialJets
    (D.chart.perturbation (D.chart.outputAt e w))
  parent_f_poly : ∀ w ∈ OutputBox D, HasPolynomialJets
    (fun z => D.uncutSource (D.chart.outputAt e w) α z -
      D.uncutSource (D.chart.outputAt e w) α 0)

private theorem strip_lt_radius {s : ℝ} (hs : 3 ≤ s) : s ^ 45 + 2 < s ^ 60 := by
  have h1 : 1 ≤ s := by linarith
  have h2 : 3 ≤ s ^ 15 := (by linarith : 3 ≤ s).trans
    (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ (15 : ℕ) by decide))
  rw [show (60 : ℕ) = 45 + 15 by decide, pow_add]
  have h3 : 3 ≤ s ^ 45 := hs.trans (by
    simpa using (pow_le_pow_right₀ h1 (show 1 ≤ (45 : ℕ) by decide)))
  nlinarith

omit [NeZero L] in
theorem ready_scales {D : LiftStepData n L} (h : ChartReady D) :
    |scale D| * 2 < 1 / 2 ∧ |spinNoise D.strength| * n * radius D < 1 := by
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hsc : 0 ≤ scale D := mul_nonneg hg (by unfold radius; positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [abs_of_nonneg hsc, abs_of_nonneg hg]
  have hscale := h.scale_small
  have hN : 0 < (8 * (n+2 : ℝ)) := by positivity
  have he : scale D * (8 * (n+2 : ℝ)) < 1 :=
    (lt_div_iff₀ hN).mp (by rw [one_div]; exact hscale)
  constructor
  · nlinarith [mul_nonneg hsc hn]
  · rw [mul_right_comm, ← scale]
    nlinarith [mul_nonneg hsc hn]

private theorem prepared_of_bounds (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel (Coarse D) n) (c C B : ℝ) (d E : ℕ) (hready : ChartReady D)
    (hcard : (Fintype.card D.InputCoord : ℝ) ≤ B * Real.log D.strength ^ 80)
    (hlin : ∀ w ∈ OutputBox D,
      MatrixInSpectralInterval c C (commonPrecision D.chart e w) ∧
      LiftFlatScore.JetAt 4 (commonPrecision D.chart e) w (B * Real.log D.strength ^ d) ∧
      LiftFlatScore.JetAt 4 (commonLinear D.chart e) w (B * Real.log D.strength ^ d) ∧
      ‖liftGaussianMean (liftGaussianCov (Real.log D.strength) C
        (commonPrecision D.chart e w)) (commonLinear D.chart e w)‖ ≤
        B * Real.log D.strength ^ 45)
    (hscore : ∀ i, LiftJetLe 4 {p : D.CommonCoords | p.1 ∈ OutputBox D}
      (B * D.strength⁻¹ * Real.log D.strength ^ d)
      (fun p => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2))
    (hsrc : ∀ p : D.CommonCoords, p.1 ∈ OutputBox D →
      LiftFlatScore.JetAt 4 (commonUncentered D e α) p (B * D.strength ^ E / 2))
    (F : JointRead D → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (htrace : ∀ q V, F (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    Nonempty (Prepared D e α c C B d E) := by
  classical
  let s := Real.log D.strength
  have hs := hready.hs
  have hs' : 0 < s := by linarith
  have ⟨hsmall,hgeom⟩ := ready_scales hready
  have hr : 0 < s ^ 45 := by positivity
  let χ := parameterClip (I := D.OutputCoord) (s ^ 45) hr
  have hχ : ContDiff ℝ (⊤ : ENat) χ := parameterClip_smooth _ _
  have hχeq (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      χ =ᶠ[nhds w] id := parameterClip_eventually_eq _ _ w hw
  have hχdom (w : D.OutputCoord → ℝ) : ‖χ w‖ < radius D :=
    (parameterClip_norm _ _ w).trans_lt (strip_lt_radius hready.log_ge)
  let H := fun w => commonPrecision D.chart e (χ w)
  let linear := fun w => commonLinear D.chart e (χ w)
  let W := fun p : D.CommonCoords => commonPerturbation D e (χ p.1,p.2)
  let f := fun p : D.CommonCoords => commonUncentered D e α (χ p.1,p.2) -
    commonUncentered D e α (χ p.1,0)
  have hH : ContDiff ℝ (⊤ : ENat) H := contDiff_iff_contDiffAt.mpr fun w =>
    (commonPrecision_smooth_at D.chart e
      (outputDomain_of_norm D.chart e (hχdom w).le hgeom)).comp w hχ.contDiffAt
  have hl : ContDiff ℝ (⊤ : ENat) linear := contDiff_iff_contDiffAt.mpr fun w =>
    (commonLinear_smooth_at D.chart e
      (outputDomain_of_norm D.chart e (hχdom w).le hgeom)).comp w hχ.contDiffAt
  have hmap : ContDiff ℝ (⊤ : ENat) (fun p : D.CommonCoords => (χ p.1,p.2)) :=
    (hχ.comp contDiff_fst).prodMk contDiff_snd
  have hW : ContDiff ℝ (⊤ : ENat) W := contDiff_iff_contDiffAt.mpr fun p =>
    (commonPerturbation_smooth_at D e hs' (by linarith) hgeom
      (hχdom p.1) F hF htrace).comp p hmap.contDiffAt
  have hmap₀ : ContDiff ℝ (⊤ : ENat)
      (fun p : D.CommonCoords => (χ p.1,(0 : D.InputCoord → ℝ))) :=
    (hχ.comp contDiff_fst).prodMk contDiff_const
  have hf : ContDiff ℝ (⊤ : ENat) f := contDiff_iff_contDiffAt.mpr fun p =>
    ((commonUncentered_smooth_at D e α (χ p.1,p.2) hs' (by linarith) hgeom
      (hχdom p.1) F hF htrace).comp p hmap.contDiffAt).sub
    ((commonUncentered_smooth_at D e α (χ p.1,0) hs' (by linarith) hgeom
      (hχdom p.1) F hF htrace).comp p hmap₀.contDiffAt)
  have hH_eq w hw : H w = commonPrecision D.chart e w :=
    congrArg (commonPrecision D.chart e) ((hχeq w hw).eq_of_nhds)
  have hl_eq w hw : linear w = commonLinear D.chart e w :=
    congrArg (commonLinear D.chart e) ((hχeq w hw).eq_of_nhds)
  have hW_eq (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) (z : D.InputCoord → ℝ) :
      W (w,z) = commonPerturbation D e (w,z) := by
    dsimp only [W]
    rw [show χ w = w from (hχeq w hw).eq_of_nhds]
  have hf_eq (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) (z : D.InputCoord → ℝ) :
      f (w,z) = commonUncentered D e α (w,z) - commonUncentered D e α (w,0) := by
    dsimp only [f]
    rw [show χ w = w from (hχeq w hw).eq_of_nhds]
  have hHj w hw := (hlin w hw).2.1.congr
    ((hχeq w hw).fun_comp (commonPrecision D.chart e))
  have hlj w hw := (hlin w hw).2.2.1.congr
    ((hχeq w hw).fun_comp (commonLinear D.chart e))
  have hscorej (i : D.InputCoord) (p : D.CommonCoords) (hp : p.1 ∈ OutputBox D) :
      LiftFlatScore.JetAt 4 (fun p => coordDeriv i (fun z => W (p.1,z)) p.2) p
        (B * D.strength⁻¹ * s ^ d) := by
    have he : (fun q : D.CommonCoords => coordDeriv i (fun z => W (q.1,z)) q.2) =ᶠ[nhds p]
        (fun q => coordDeriv i (fun z => commonPerturbation D e (q.1,z)) q.2) := by
      filter_upwards [continuous_fst.continuousAt.eventually (hχeq p.1 hp)] with q hq
      change χ q.1 = q.1 at hq
      dsimp only [W]
      rw [hq]
    exact ⟨(score_smooth W hW i).contDiffAt.of_le (by simp), fun j hj => by
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (hscore i).2 j hj p hp⟩
  have hnoise : spinNoise D.strength * (2 * (s ^ 3) ^ 20) < 1 := by
    have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
    rw [← pow_mul, show (3*20 : ℕ) = 60 by decide, mul_left_comm, ← radius,
      mul_comm 2, ← scale]
    have hsc : 0 ≤ scale D := mul_nonneg hg (by unfold radius; positivity)
    rw [abs_of_nonneg hsc] at hsmall
    linarith
  have hWp (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      HasPolynomialJets (D.chart.perturbation (D.chart.outputAt e w)) :=
    LiftUncut.perturbation_jets D.chart _ (by unfold spinNoise; positivity) hs hnoise F hF htrace
  have hfp (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      HasPolynomialJets (fun z => D.uncutSource (D.chart.outputAt e w) α z -
        D.uncutSource (D.chart.outputAt e w) α 0) :=
    LiftUncut.source_jets D _ (Pi.single α 1)
      (by unfold spinNoise; positivity) hs hnoise F hF htrace
  have hWpoly (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      HasPolynomialJets (fun z => W (w,z)) := by
    let R := D.chart.commonFrame e (D.chart.outputAt e w)
    have he : (fun z => W (w,z)) =
        (D.chart.perturbation (D.chart.outputAt e w)) ∘ R.mulVecLin.toContinuousLinearMap := by
      funext z
      rw [hW_eq w hw]
      rfl
    rw [he]
    exact LiftVectorPatchTools.jets_comp_linear _ (hWp w hw)
  have hfpoly (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      HasPolynomialJets (fun z => f (w,z)) := by
    let R := D.chart.commonFrame e (D.chart.outputAt e w)
    have he : (fun z => f (w,z)) =
        (fun z => D.uncutSource (D.chart.outputAt e w) α z -
          D.uncutSource (D.chart.outputAt e w) α 0) ∘ R.mulVecLin.toContinuousLinearMap := by
      funext z
      rw [hf_eq w hw]
      simp [commonUncentered, R, Matrix.mulVec_zero]
    rw [he]
    exact LiftVectorPatchTools.jets_comp_linear _ (hfp w hw)
  have hFj (p : D.CommonCoords) (hp : p.1 ∈ OutputBox D) :
      LiftFlatScore.JetAt 4 f p (B * D.strength ^ E) := by
    let L := (ContinuousLinearMap.inl ℝ (D.OutputCoord → ℝ) (D.InputCoord → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (D.OutputCoord → ℝ) (D.InputCoord → ℝ))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      change max ‖p.1‖ ‖(0 : D.InputCoord → ℝ)‖ ≤ _
      simp [Prod.norm_def]
    have h0 := LiftFlatScore.JetAt.affine L 0 (by simpa [L] using hsrc (p.1,0) hp :
      LiftFlatScore.JetAt 4 (commonUncentered D e α) (0 + L p) _)
    rw [max_eq_left hL, one_pow, mul_one] at h0
    have hh := (hsrc p hp).sub h0
    refine (hh.congr ?_).mono (by ring_nf; exact le_rfl)
    filter_upwards [continuous_fst.continuousAt.eventually (hχeq p.1 hp)] with q hq
    change χ q.1 = q.1 at hq
    simp [f, L, hq]
  refine ⟨{
    H := H
    linear := linear
    W := W
    f := f
    H_eq := hH_eq
    linear_eq := hl_eq
    W_eq := hW_eq
    f_eq := hf_eq
    H_smooth := hH
    linear_smooth := hl
    W_smooth := hW
    f_smooth := hf
    H_jet := hHj
    linear_jet := hlj
    score_jet := hscorej
    f_poly := hfpoly
    f_jet := hFj
    parent_W_poly := hWp
    parent_f_poly := hfp
    data := ?_
    source0_jet := ?_ }⟩
  · intro w hw
    refine ⟨?_, hcard, ?_, hWpoly w hw, fun i => ?_⟩
    · rw [hH_eq w hw]
      exact (hlin w hw).1
    · rw [hH_eq w hw, hl_eq w hw]
      exact (hlin w hw).2.2.2
    · exact Tools.jetAt_to_liftJetLe fun z _ => slice_jet (hscorej i (w,z) hw)
  · exact Tools.jetAt_to_liftJetLe fun w hw => by
      have h := output_jet (hsrc (w,0) hw)
      refine ⟨h.smooth.of_le (by norm_num), fun j hj => (h.norm_le j (by omega)).trans ?_⟩
      linarith [h.nonneg]

/-- Prepare the scalar inverse data using structural strength and logarithmic budgets,
with the threshold chosen after the local remainder. -/
theorem prepare (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ) (d : ℕ → ℕ)
    (c C : ℝ) (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) (hBpoly : 0 < Bpoly)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ B : ℝ, ∃ d₀ E : ℕ, 1 ≤ B ∧ ∀ Cjet : ℕ → ℝ, ∃ b₀ : ℝ,
      Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength →
        D.IsLocal φ A F σpoly Bpoly d Cjet →
        (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
        ChartReady D ∧ (n : ℝ) ≤ Real.log D.strength ∧
        ∀ e α, Nonempty (Prepared D e α c C B d₀ E) := by
  obtain ⟨B, T, hB, hT, hlinear⟩ := common_linear_data n hn φ A F L hL c C hc hcC
  obtain ⟨d₁, hscore⟩ := LiftFlatScore.proof n hn φ A F L hL σpoly Bpoly d hσ hBpoly
  obtain ⟨E, hsource⟩ := commonUncentered_jets n L 4 hn φ A F σpoly Bpoly d
  let d₀ := max 45 (d₁+1)
  refine ⟨B, d₀, E+1, hB, fun Cjet => ?_⟩
  obtain ⟨K₁,T₁,hK₁,hT₁,hscore'⟩ := hscore Cjet
  obtain ⟨K₂,hK₂,hsource'⟩ := hsource Cjet
  obtain ⟨T₂,hT₂,hnoise⟩ := SpinLinearBounds.eventual_noise_log_pow_small 60
    (ε := (16 * (n+2 : ℝ))⁻¹) (by positivity)
  let b₀ := max T (max T₁ (max T₂ (max (Real.exp (max 3 (max n K₁))) (2*K₂))))
  have hb₀ : Real.exp 1 < b₀ := hT.trans_le (le_max_left _ _)
  refine ⟨b₀,hb₀,?_⟩
  intro D hb hlocal hspec
  let s := Real.log D.strength
  have hbpos : 0 < D.strength := (Real.exp_pos 1).trans (hb₀.trans_le hb)
  have hT' : T ≤ D.strength := (le_max_left _ _).trans hb
  have hT₁' : T₁ ≤ D.strength := ((le_max_left _ _).trans (le_max_right T _)).trans hb
  have hT₂' : T₂ ≤ D.strength := ((le_max_left _ _).trans
    ((le_max_right T₁ _).trans (le_max_right T _))).trans hb
  have hexp : Real.exp (max 3 (max n K₁)) ≤ D.strength := by
    exact ((le_max_left _ _).trans ((le_max_right T₂ _).trans
      ((le_max_right T₁ _).trans (le_max_right T _)))).trans hb
  have hlog := (Real.le_log_iff_exp_le hbpos).mpr hexp
  have hs3 : 3 ≤ s := (le_max_left _ _).trans hlog
  have hs : 1 ≤ s := by linarith
  have hn' : (n : ℝ) ≤ s := ((le_max_left _ _).trans (le_max_right 3 _)).trans hlog
  have hK₁' : K₁ ≤ s := ((le_max_right _ _).trans (le_max_right 3 _)).trans hlog
  have hbK₂ : 2 * K₂ ≤ D.strength := by
    exact ((le_max_right _ _).trans ((le_max_right T₂ _).trans
      ((le_max_right T₁ _).trans (le_max_right T _)))).trans hb
  have hready : ChartReady D := by
    refine ⟨hbpos,hs3,?_⟩
    refine (hnoise D.strength hT₂').2.trans_lt ?_
    apply inv_strictAnti₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hready,hn',?_⟩
  intro e α
  obtain ⟨hcard, hlin⟩ := hlinear D hT' hlocal.1 hlocal.2.1 hlocal.2.2.1
    hlocal.2.2.2.1 hspec
  have hpow : B * s ^ 45 ≤ B * s ^ d₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_left _ _)) (by linarith)
  have hlin' (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
      MatrixInSpectralInterval c C (commonPrecision D.chart e w) ∧
      LiftFlatScore.JetAt 4 (commonPrecision D.chart e) w (B * s ^ d₀) ∧
      LiftFlatScore.JetAt 4 (commonLinear D.chart e) w (B * s ^ d₀) ∧
      ‖liftGaussianMean (liftGaussianCov s C (commonPrecision D.chart e w))
        (commonLinear D.chart e w)‖ ≤ B * s ^ 45 := by
    have h := hlin e w hw
    exact ⟨h.1, h.2.1.mono hpow, h.2.2.1.mono hpow, h.2.2.2⟩
  have hS := hscore' D hT₁' hlocal e
  have hsmall : K₁ * D.strength⁻¹ * s ^ d₁ ≤ B * D.strength⁻¹ * s ^ d₀ := by
    calc
      _ ≤ s * D.strength⁻¹ * s ^ d₁ := by gcongr
      _ = D.strength⁻¹ * s ^ (d₁+1) := by rw [pow_succ]; ring
      _ ≤ D.strength⁻¹ * s ^ d₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_right 45 (d₁+1))) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hB
  have hscore'' (i : D.InputCoord) :
      LiftJetLe 4 {p : D.CommonCoords | p.1 ∈ OutputBox D}
        (B * D.strength⁻¹ * s ^ d₀)
        (fun p => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2) :=
    ⟨(hS i).1, fun j hj p hp => ((hS i).2 j hj p hp).trans hsmall⟩
  have hsrc (p : D.CommonCoords) (hp : p.1 ∈ OutputBox D) :
      LiftFlatScore.JetAt 4 (commonUncentered D e α) p (B * D.strength ^ (E+1) / 2) := by
    refine (hsource' D hready hlocal e α p
      (hp.trans (pow_le_pow_right₀ hs (by omega : 45 ≤ 60)))).mono ?_
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right hbK₂ (pow_nonneg hbpos.le E)
    have h' := mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg hbpos.le E) hbpos.le)
    linarith
  obtain ⟨F', hF', htrace⟩ := LiftUncut.joint_extension D hn hlocal.2.1 hlocal.2.2.1
    hlocal.2.2.2.2.1 hlocal.2.2.2.2.2.2.1 (by linarith) hready.hb
  exact prepared_of_bounds D e α c C B d₀ (E+1) hready hcard hlin' hscore'' hsrc F' hF' htrace

end

end SigmaModel.LiftJointDivergenceProof
