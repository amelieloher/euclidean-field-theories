module

public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Jets
public import SigmaModel.Proofs.Stiff.RegularSize.CoordinateMoments
import SigmaModel.Proofs.Stiff.Inverse.Weights

/-! # The marginal jet envelopes at one field, P2:L2670–2677. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Compact Stiff Finset GaussianFreeEnergy
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "K" => (g.Y × Fin (d+1))
local notation "Z" => (EuclidCoords g.X d)

/-- Uniform moments of the quadratic site weight, on each marginal. -/
structure WeightMoments (μ : Measure Z) (p : ℝ≥0) (r Q : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  bound : ∀ Y : g.Y, MemLp (fun z => siteWeight r z Y) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
    euclidLp μ (2*p) (fun z => siteWeight r z Y) ≤ Q

theorem weightMoments_of_tail {p : ℝ≥0} (hp : 1 ≤ p) {r c A : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A) (L : ℕ) :
    ∃ Q > 0, ∀ {g : Grid} {d : ℕ}, g.Legal → g.L = L → ∀
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ]
    (zstar : EuclidCoords g.X d) {τ b : ℝ}, 0 < τ → τ ≤ 1 → (τ^2)⁻¹ ≤ b →
    (∀ x, ‖euclidSite zstar x‖ ≤ τ) →
    (∀ x u, 0 ≤ u → μ {z | u < ‖euclidSite (z-zstar) x‖} ≤
      ENNReal.ofReal (A * Real.exp (-c*b*u^2))) →
    WeightMoments (g := g) (d := d) μ p r Q := by
  have hp₂ : p ≤ 2*p := le_mul_of_one_le_left (show 0 ≤ p from zero_le) (by norm_num)
  have hp₄ : 2*p ≤ 2*(2*p) := by gcongr
  obtain ⟨H, hH, hsite⟩ := RegularSizeEstimate.coordinate_moment_of_minimum hA hc
    (p := 2*(2*p)) (hp.trans (hp₂.trans hp₄))
  let S := ((L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r
  have hS : 0 ≤ S := mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos hr).le
  refine ⟨1 + H^2*S, by positivity, ?_⟩
  intro g d hg hL μ hμ zstar τ b hτ hτ₁ hb hz ht
  refine ⟨hμ, fun Y => RegularSizeEstimate.siteWeight_moment (hp.trans hp₂) μ
    (fun x => ?_) (Y := Y) ?_⟩
  · obtain ⟨hm, h⟩ := hsite μ zstar hτ hb x (hz x) (ht x)
    exact ⟨hm, h.trans (mul_le_of_le_one_right hH.le hτ₁)⟩
  · simpa only [S, ← hL, Nat.cast_add, Nat.cast_one] using
      ConditionalInverse.block_exp_sum hg r hr Y

/-- Transfer a pointwise norm majorant to the real Lp norm. -/
theorem moment_of_norm_majorant {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → F} {w : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hw : MemLp w (p : ℝ≥0∞) μ) (h : ∀ z, ‖f z‖ ≤ w z) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ euclidLp μ p w :=
  ⟨hw.mono' hf (ae_of_all _ h),
    ENNReal.toReal_mono hw.eLpNorm_ne_top (eLpNorm_mono_real hf h)⟩

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X} {N : ℕ} {γ : ℝ}

/-- The regular jet can be tested on either law, using the same site-weight bound. -/
theorem regular_jet_moment {U : Set (K → ℝ)} {A r Q : ℝ} {μ : Measure Z} {p : ℝ≥0}
    (hf : EuclidParamTest U (D.ambientFamily V E none)) (hV : fieldCoord V ∈ U)
    (hA : 0 ≤ A) (hw : WeightMoments (g := g) (d := d) μ p r Q)
    (hr : RegularJetBounds D V E A r)
    (J : List K) (C : List (EuclidCoord g.X d)) (h : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 8) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let f := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ A * Q * Real.exp (-r * euclidDiameter (jetBlocks J C)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  let _ := hw.probability
  dsimp only
  let f := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
  let Y := jetAnchor J C h
  let e := Real.exp (-r * euclidDiameter (jetBlocks J C))
  have hAe : 0 ≤ A*e := mul_nonneg hA (Real.exp_nonneg _)
  have hp : p ≤ 2*p := le_mul_of_one_le_left (show 0 ≤ p from zero_le) (by norm_num)
  have hp' : (p : ℝ≥0∞) ≤ ((2*p : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hp
  have hw₀ := (hw.bound Y).1.mono_exponent hp'
  have hbound (z : Z) : ‖f z‖ ≤ (A*e) * siteWeight r z Y := by
    rw [Real.norm_eq_abs, mul_right_comm]
    exact regular_jet_bound hf hV hr J C h hk z
  obtain ⟨hm, hb⟩ := moment_of_norm_majorant
    (euclid_jet_smooth hf hV J C).continuous.aestronglyMeasurable
    (hw₀.const_smul (A*e)) hbound
  refine ⟨hm, hb.trans ?_⟩
  change euclidLp μ p (fun z => (A*e) * siteWeight r z Y) ≤ A*Q*e
  rw [euclidLp_const_mul', abs_of_nonneg hAe, ← mul_right_comm A e Q]
  exact mul_le_mul_of_nonneg_left
    ((euclidLp_mono' hp (hw.bound Y).1).trans (hw.bound Y).2) hAe

/-- Adding the wall correction preserves the exponentially decaying jet envelope. -/
theorem modified_jet_moment (F : Families D V E N γ)
    {p : ℝ≥0} (hp : 1 ≤ p) {A r Q B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcb : 0 ≤ c * D.b)
    (hw : WeightMoments (g := g) (d := d) (euclidLaw D.b (D.WM V E N)) p r Q)
    (hr : RegularJetBounds D V E A r) (hwall : WallJetBounds D V E N p B c r)
    (J : List K) (C : List (EuclidCoord g.X d)) (h : 0 < J.length + C.length)
    (hk : J.length + C.length ≤ 8) :
    let _ := CompactMinimumTools.siteMetric g.coarse
    let f := euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V)
    MemLp f (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) p f ≤
        (A*Q+B) * Real.exp (-r * euclidDiameter (jetBlocks J C)) := by
  let _ := CompactMinimumTools.siteMetric g.coarse
  dsimp only
  let f₀ := euclidJet (D.ambientFamily V E none) J C (fieldCoord V)
  let f₁ := euclidJet (D.ambientFamily V E (some N)) J C (fieldCoord V)
  obtain ⟨h₀, hb₀⟩ := regular_jet_moment F.regular.1 (F.base_mem none) hA hw hr J C h hk
  obtain ⟨hδ, hbδ⟩ := wall_jet_bound F hwall J C h hk
  have he : (fun z => f₀ z + (f₁ - f₀) z) = f₁ := by
    funext z
    exact add_sub_cancel _ _
  change MemLp f₁ _ _ ∧ euclidLp _ _ f₁ ≤ _
  rw [← he]
  refine ⟨h₀.add hδ, ?_⟩
  refine (euclidLp_add_le' hp h₀ hδ).trans ?_
  rw [add_mul]
  exact add_le_add hb₀ (hbδ.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) hB))

end

end SigmaModel.RegularWallFreeEnergy


