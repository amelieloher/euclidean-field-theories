module

public import SigmaModel.Proofs.Lift.SourceExpansion.StepAction
public import SigmaModel.Proofs.Lift.SourceExpansion.StepModelError
import SigmaModel.Proofs.Tools.Jet.Conversions

/-!
# Uniform two-jet source error in the common chart (L4028–L4035)
-/

public section

open Classical Filter MvPolynomial
open scoped Topology Matrix

namespace SigmaModel.LiftSource

open Bg LiftFlatScore

noncomputable section

private theorem source_budget (g s K U V : ℝ) (e : ℕ) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hs : 1 ≤ s) (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    8 * (K * g ^ 4 * s ^ e) * (U * g⁻¹) + 2 * (V * g ^ 2 * s ^ 2016) ≤
      (8 * K * U + 2 * V) * g ^ 2 * s ^ max e 2016 := by
  have hg' : g ^ 4 * g⁻¹ = g ^ 3 := by field_simp
  calc
    _ = 8 * K * U * g ^ 3 * s ^ e + 2 * V * g ^ 2 * s ^ 2016 := by
      rw [← hg']
      ring
    _ ≤ 8 * K * U * g ^ 2 * s ^ max e 2016 +
        2 * V * g ^ 2 * s ^ max e 2016 := by
      apply add_le_add
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hg₁ (by decide))
            (by positivity)
        · exact pow_le_pow_right₀ hs (le_max_left _ _)
        · positivity
        · positivity
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity)
    _ = _ := by ring

theorem step_source_analytic (n L : ℕ) [NeZero L] (B C : ℝ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (e₀ : ℕ) (K₀ : ℝ) (hK₀ : 0 < K₀) :
    ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength →
        ∀ a ε, 0 ≤ a → ε ≤ spinNoise D.strength ^ 4 →
        StepKernelBounds D a B ε →
        ∀ (e : Sph n) (α : LiftLabel (Coarse D) n)
          (U : Fine D → MvPolynomial (stepLabel D) ℝ),
          (∀ x, (U x).totalDegree ≤ 4 ∧ liftPolyNorm (fun _ => 1) (U x) ≤ C) →
          LiftJetLe 5 (D.commonBox 58) (K₀ * D.strength⁻¹ ^ 2 * Real.log D.strength ^ e₀)
            (fun t => flatDelta D e U t - flatDelta D e U (t.1, 0)) →
          ∀ (f : AmbientStep D → ℝ), ContDiff ℝ (⊤ : ENat) f →
          (∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V) →
          LiftJetLe 2 (D.commonBox 58) (K * D.strength⁻¹ * Real.log D.strength ^ max e₀ 2016)
            (fun t =>
              let V := D.chart.outputAt e t.1
              let z := D.chart.commonFrame e V *ᵥ t.2
              D.uncutSource V α z - D.uncutSource V α 0 -
                D.evalCommon (centeredPoly e D.chart.parent (rawSource₀ D e α)) t -
                spinNoise D.strength *
                  D.evalCommon (centeredPoly e D.chart.parent (rawSource₁ D e α U)) t) := by
  obtain ⟨H, bH, hH, hbH, hread⟩ := graphRead_site_jets n
  obtain ⟨Cinv, hCinv, hinv⟩ := coordField_jet n
  obtain ⟨Km, bm, hKm, hbm, hmodel⟩ := stepModel_error n L B C H hB hC hH
  obtain ⟨bf, hbf, hflat⟩ := LiftFlat.flat_threshold n
  let Cv := Cinv * H ^ 3 * B
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  refine ⟨8 * K₀ * Cv + 2 * Km, max bf (max bH bm), by positivity,
    hbf.trans_le (le_max_left _ _), ?_⟩
  intro D hb a ε ha hε hker e α U hU hdelta f hf htrace
  let g := spinNoise D.strength
  let s := Real.log D.strength
  let A := sourceAnchor D
  let F := fun t => f (stepRead D e t)
  let M := stepModel D e U
  let v := stepVelocity D e α
  let S := stepSingular D e α
  let P₀ := fun t => (rawSource₀ D e α).eval (stepLeading D e t)
  let P₁ := fun t => (rawSource₁ D e α U).eval (stepLeading D e t)
  obtain ⟨hs, hR₀, hscale, hgR⟩ := hflat D.strength ((le_max_left _ _).trans hb)
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hbf.trans_le
    ((le_max_left _ _).trans hb))
  have hb₁ : 1 ≤ D.strength := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans
    (hbf.le.trans ((le_max_left _ _).trans hb))
  have hg : 0 < g := by dsimp [g, spinNoise]; positivity
  have hg₁ : g ≤ 1 := by
    dsimp [g, spinNoise]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb₁)
  have hg₂ : g ^ 2 = D.strength⁻¹ := LiftFlat.spinNoise_sq hbpos.le
  have hg₄ : g ^ 4 = D.strength⁻¹ ^ 2 := by rw [← hg₂, ← pow_mul]
  have hcut (x : Fine D) : |cutPrediction D x α.1| ≤ B := hker.cutBound x α.1
  have hsingle (y : Coarse D) : |(Pi.single α.1 (1 : ℝ) : Coarse D → ℝ) y| ≤ B := by
    by_cases hy : y = α.1
    · subst y; simpa using hB
    · simp [Pi.single_eq_of_ne hy, zero_le_one.trans hB]
  have hdata (p : D.CommonCoords) (hp : p ∈ D.commonBox 58) :
      ContDiffAt ℝ 3 F p ∧ ContDiffAt ℝ 3 M p ∧
      LiftFlatScore.JetAt 2 v p (Cv * g⁻¹) ∧
      LiftFlatScore.JetAt 2 (fun t => fderiv ℝ M t (v t) - S t - P₀ t - g * P₁ t) p
        (Km * g ^ 2 * s ^ 2016) := by
    obtain ⟨hq, hV⟩ := hread L D ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
      hs hg₁ hscale hgR e p hp
    have hq' x := truncate_jet (hq x) (by decide : 2 ≤ 3)
    have hV' y := truncate_jet (hV y) (by decide : 2 ≤ 3)
    obtain ⟨hq₀, hV₀⟩ := graphRead_values D e p hs hscale hgR hp
    have hvel := hinv e g D.chart.parent (planeGenerator α.2)
      (fun x => cutPrediction D x α.1) (Pi.single α.1 1) p H B hH (zero_le_one.trans hB)
      (plane_norm_le α.2) hcut hsingle hq' hV' hq₀ hV₀
    rw [abs_of_pos hg] at hvel
    exact ⟨stepAction_smooth D e f hf p (fun x => (hq x).smooth) (fun y => (hV y).smooth),
      stepModel_smooth D e U p (fun x => (hq x).smooth), hvel,
      hmodel D ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) a ε
        ha hε hker e α U hU p hp hq'⟩
  apply Tools.jetAt_to_liftJetLe
  intro p hp
  have hpa := sourceAnchor_box D hs hp
  obtain ⟨hF, hM, hv, hD⟩ := hdata p hp
  obtain ⟨hFa, hMa, hva, hDa⟩ := hdata (A p) hpa
  have hAA (t : D.CommonCoords) : A (A t) = A t := by
    simp [A, sourceAnchor_apply]
  have hR : LiftFlatScore.JetAt 3 (fun t => (F t - M t) - (F (A t) - M (A t))) p
      (K₀ * g ^ 4 * s ^ e₀) := by
    rw [hg₄]
    exact stepAction_remainder D e U f htrace p hp hbpos.le hs hscale hgR _ hdelta
      hF hFa hM hMa
  have hR' : LiftFlatScore.JetAt 3 (fun t => (F t - M t) - (F (A t) - M (A t))) (A p)
      (K₀ * g ^ 4 * s ^ e₀) := by
    rw [hg₄]
    exact stepAction_remainder D e U f htrace (A p) hpa hbpos.le hs hscale hgR _ hdelta
      hFa (by rwa [hAA]) hMa (by rwa [hAA])
  have h := anchored_model_error A (sourceAnchor_norm D) hAA F M v S P₀ P₁ g p
    _ _ _ hF hFa hM hMa (stepVelocity_anchor D e α)
    (Eventually.of_forall (stepSingular_anchor D hker e α)) hv hva hR hR' hD hDa
  have hsource := stepSource_germ D e α f hf htrace p hp hs hg.ne' hscale hgR
  refine (h.congr ?_).mono ?_
  · filter_upwards [hsource] with t ht
    change _ - D.evalCommon (centeredPoly e D.chart.parent (rawSource₀ D e α)) t -
      g * D.evalCommon (centeredPoly e D.chart.parent (rawSource₁ D e α U)) t = _
    rw [ht]
    have h₀ := centeredPoly_eval e D.chart.parent (rawSource₀ D e α) t
    have h₁ := centeredPoly_eval e D.chart.parent (rawSource₁ D e α U) t
    change D.evalCommon (centeredPoly e D.chart.parent (rawSource₀ D e α)) t =
      P₀ t - P₀ (A t) at h₀
    change D.evalCommon (centeredPoly e D.chart.parent (rawSource₁ D e α U)) t =
      P₁ t - P₁ (A t) at h₁
    rw [h₀, h₁]
  · rw [← hg₂]
    exact source_budget g s K₀ Cv Km e₀ hg hg₁ hs hK₀.le hCv.le hKm.le

end
end SigmaModel.LiftSource
