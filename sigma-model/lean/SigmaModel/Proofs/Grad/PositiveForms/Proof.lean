module

public import SigmaModel.Proofs.Grad.PositiveForms.Global
public import SigmaModel.Statements.Grad.ResponseParts

/-!
# GradVelocityPositiveForms
P2:L3417–3445, using the path and convolution estimates at P2:L3329–3355.
The regular-coordinate moments and the fourth-moment lift estimate
come from the named inputs.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

open Compact Stiff Grad GradVelocityPositiveForms
open CompactLocalCentres GradVelocityCost

private theorem noise_le_cutoff {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (h : (τ^2)⁻¹ ≤ b) : b ^ (-(1/2 : ℝ)) ≤ τ := by
  rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  have hs : τ⁻¹ ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by rwa [inv_pow])
  exact (inv_le_comm₀ (Real.sqrt_pos.2 hb) hτ).mpr hs

private theorem noise_power {b : ℝ} (hb : 0 ≤ b) :
    (b ^ (-(1/2 : ℝ))) ^ (5/2 : ℝ) = b ^ (-(5/4 : ℝ)) := by
  rw [← Real.rpow_mul hb]
  norm_num

theorem GradVelocityPositiveForms.proof_of (htaylor : GradLocalTaylor.Stmt)
    (hvelocity : GradResponseVelocity.Stmt) :
    GradVelocityPositiveForms.Stmt := by
  intro d hd trunc a B γ ha hB hγ
  let β := a / 40
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨S, hS, hsum⟩ := exp_siteDist_sum (a := a/2) (by positivity)
  obtain ⟨N₁, hN₁, hsum₁⟩ := exp_siteDist_sum (a := 1) one_pos
  let N := Real.exp 1 * N₁
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨Cs, hCs, hs⟩ := path_bounds β hβ (5/2) le_rfl
  let A := starCoefficient a B S Cs
  have hA : 0 ≤ A := by dsimp [A, starCoefficient]; positivity
  refine ⟨leadingConstant N A Cs, by unfold leadingConstant; positivity, ?_⟩
  intro L hL M M' p csp hcsp
  obtain ⟨αT, _, CT, τT, hαT, _, hCT, hτT, ht⟩ :=
    htaylor d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨αV, τV, hαV, hτV, hv⟩ := hvelocity d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  let η := min αV a
  have hη : 0 < η := lt_min hαV ha
  let α := min β (min (η / 10) αT)
  have hα : 0 < α := lt_min hβ (lt_min (by positivity) hαT)
  have hαβ : α ≤ β := min_le_left _ _
  have hαη : α ≤ η / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hαT' : α ≤ αT := (min_le_right _ _).trans (min_le_right _ _)
  have hrates : SpatialRates a α β η := ⟨hα, hαβ, by dsimp [β]; linarith, by linarith⟩
  obtain ⟨Sη, hSη, hsumη⟩ := exp_siteDist_sum (a := η/2) (by positivity)
  obtain ⟨Cr, hCr, ht'⟩ := ht α hα hαT' 5 (by norm_num)
  obtain ⟨Cv, hCv, hv'⟩ := hv η hη (min_le_left _ _) 4 (by norm_num)
  obtain ⟨Cp, hCp, hp⟩ := path_bounds α hα 3 (by norm_num)
  obtain ⟨T₀, hT₀, hT⟩ := exists_edgeAverage_le hα
  let T := 1 + T₀
  let Ccoord := 2 * (CT + Cr)
  let C := localCoefficient a B S η α N Sη Cp Ccoord Cv A
  have hC : 1 ≤ C := by
    dsimp [C, localCoefficient]
    have hh : 0 ≤ A + Ccoord * Real.exp (3*α) + 2 * B * S * Real.exp (a/2) +
        B * S * Real.exp (a/2) * (2*Cp+6) +
        Cv * Real.exp (α+η) * Real.sqrt N * (1 + Real.exp (5*α)) * Sη * (2*Cp+6) := by
      dsimp [Ccoord]
      positivity
    linarith
  let τ₀ := min τT (min τV (min 1 (min (α/16) (1/T))))
  have hτ₀ : 0 < τ₀ := lt_min hτT (lt_min hτV
    (lt_min one_pos (lt_min (by positivity) (by dsimp [T]; positivity))))
  refine ⟨τ₀, errorConstant N A C Cp T L, hτ₀,
    by unfold errorConstant integratedError; positivity, ?_⟩
  intro K τ hK hτ hτle
  simp only [τ₀, le_min_iff] at hτle
  obtain ⟨hτT', hτV', hτ1, hτα, hτT₀⟩ := hτle
  obtain ⟨bt, hbt, ht''⟩ := ht' τ hτ hτT'
  obtain ⟨bv, hbv, hv''⟩ := hv' τ hτ hτV'
  refine ⟨max bt (max bv ((τ ^ 2)⁻¹)), le_max_of_le_left hbt, ?_⟩
  intro g D hgL hDτ htr hb V hV E hreg w hw u hum hu
  dsimp only
  have hbs : bt ≤ D.b ∧ bv ≤ D.b ∧ (τ ^ 2)⁻¹ ≤ D.b := by
    simpa only [max_le_iff] using hb
  obtain ⟨hbT, hbV, hbτ⟩ := hbs
  have hb₀ : 0 < D.b := by linarith
  let noise := D.b ^ (-(1/2 : ℝ))
  have hn : 0 ≤ noise := Real.rpow_nonneg hb₀.le _
  have hnτ : noise ≤ τ := noise_le_cutoff hb₀ hτ hbτ
  have hin := hreg
  obtain ⟨hg, _, _, _, hprec, _, _, _, hchart, _, hframe, hpred, _, _⟩ := hin
  obtain ⟨_, _, _, _, hrow, hP⟩ := hprec
  let μ := euclidLaw D.b (D.W V E)
  let q := D.q V E
  let v := liftVelocity D V E w u
  have hQ := ht'' g D hgL hDτ htr hbT V hV E hreg
  let : IsProbabilityMeasure μ := hQ.1
  have hsmall (x : g.X) : noise + chordAverage α V x ≤ 1 := by
    have hh : T * τ ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left hτT₀ (show 0 ≤ T by dsimp [T]; positivity)
      rwa [one_div, mul_inv_cancel₀ (show T ≠ 0 by dsimp [T]; positivity)] at hh
    refine ((add_le_add hnτ (hT _ _ τ hτ.le V hV _)).trans_eq ?_).trans hh
    dsimp [T]
    ring
  have hscale (x : g.X) : noise + chordAverage α V x ≤ T * τ := by
    exact (add_le_add hnτ (hT _ _ τ hτ.le V hV _)).trans_eq (by dsimp [T]; ring)
  have hsmall' (x : g.X) : chordAverage α V x ≤ 1 :=
    (le_add_of_nonneg_left hn).trans (hsmall x)
  have hsmallS (x : g.X) : chordAverage β V x ≤ 1 :=
    (average_rate hαβ (edgeVariation (Bg.ambientConfig V)) (edgeVariation_nonneg _) _).trans
      (hsmall' x)
  obtain ⟨hpaths, hpathsums⟩ := hp g d τ hg hτ (by linarith) V hV w hw hsmall'
  obtain ⟨hstar, hstarsums⟩ := hs g d τ hg hτ (by linarith) V hV w hw hsmallS
  have hqt (x : g.X) : Measurable (fun z => q z x) :=
    measurable_q (hDτ ▸ hτ) hframe x
  have hunit (z) (x) : ‖q z x‖ = 1 := (hchart z).1 x
  have hspin (x : g.X) : MomentBound μ 5 (fun z => q z x - D.pred V x)
      (Ccoord * (chordAverage α V x ^ 3 + noise)) := by
    obtain ⟨hm, hb⟩ := hQ.2.2.1 x
    have hh : MomentBound μ 5 (fun z => euclidSite z x)
        (CT * chordAverage α V x ^ 3 + Cr * noise) := ⟨hm, hb⟩
    refine (chart_moment (hDτ ▸ hτ) (hDτ ▸ hτ1) hframe x hh).mono ?_
    have ht₁ : 0 ≤ chordAverage α V x ^ 3 :=
      pow_nonneg (GradVelocityCost.edgeAverage_nonneg α (Bg.ambientConfig V) (g.index x)) 3
    change 2 * (CT * chordAverage α V x ^ 3 + Cr * noise) ≤ _
    dsimp [Ccoord]
    nlinarith only [mul_nonneg hCT.le hn, mul_nonneg hCr.le ht₁]
  have hvr := hv'' g D hgL hDτ htr hbV V hV E hreg w hw u hum hu
  have hrv (x : g.X) : MomentBound μ 4 (fun z => v z x - meanGenerator D V w x (q z x))
      (Cv * (noise + chordAverage η V x) * edgeAverage η (generator V w) (g.index x)) := by
    obtain ⟨_, hm, _, hb⟩ := hvr x
    let H := meanGenerator D V w x
    have hh : MemLp (fun z => H (q z x)) 4 μ := by
      have hqMem : MemLp (fun z => q z x) 4 μ := (lp_bound
        (memLp_const (p := 4) (μ := μ) (1 : ℝ)) (hqt x).aestronglyMeasurable zero_le_one
        (ae_of_all μ (fun z => by simp [hunit z x]))).1
      exact H.comp_memLp' hqMem
    exact ⟨hm.sub hh, hb⟩
  have hanchors := anchor_estimates (D := D) (V := V) (E := E) hrates hB.le
    (by linarith : 0 ≤ S) (by linarith : 0 ≤ Sη) (by dsimp [Ccoord]; positivity) hCv.le hn
    (hsum _) (hsumη _) hN (degree_bound (hsum₁ _)) hg hP hrow hpred hw
    hpaths hstar hspin hrv
  have hLg : (1 : ℝ) ≤ g.L := by exact_mod_cast (by omega : 1 ≤ g.L)
  have hI := integrated_forms q v (D.pred V) (meanGenerator D V w) hC hA hN hK hn hLg hαβ
    hw hunit hqt (degree_bound (hsum₁ _)) hsmall hscale hanchors
  have hG := global_bound (T := T) (A := A) (C := C) (N := N) (K := K) (noise := noise)
    hg hLg hτ hτ1 hK hA (by linarith) hN (by linarith) (by linarith) hn hstarsums hpathsums
  have hfinal := hI.trans hG
  rw [hgL, show noise ^ (5 / 2 : ℝ) = D.b ^ (-(5 / 4 : ℝ)) from noise_power hb₀.le]
    at hfinal
  exact hfinal

end SigmaModel
