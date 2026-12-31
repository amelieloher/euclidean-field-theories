module

public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sec08.RemovalRatio.RelativeBridge
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Transform

/-!
# Translating and reversing relative bridge segments

The halves in Steps 2 and 4 of the proof of Lemma 8.5 are run from their exterior ends
towards the midpoint. The time changes in the potential integrals are exact.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

private noncomputable def translatePath (s : ℝ) (X : Path) : Path :=
  X.comp ⟨fun u => u + s, by fun_prop⟩

private theorem measurable_translatePath (s : ℝ) : Measurable (translatePath s) :=
  ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (u + s)

private theorem map_bridge_translate (s t : ℝ) (x y : Plane) :
    (bridge s t x y).map (translatePath s) = bridge 0 (t - s) x y := by
  have hb : Measurable (bridgePath s t x y) :=
    (Foundations.Measurability.measurable_bridgePath s t).comp
      (measurable_const (a := (x, y)) |>.prodMk measurable_id)
  rw [bridge, bridge, Measure.map_map (measurable_translatePath s) hb]
  congr 1
  funext b
  apply ContinuousMap.ext
  intro u
  change bridgePath s t x y b (u + s) = _
  rw [Foundations.FeynmanKac.bridgePath_shift, add_sub_cancel_right]

private theorem measurable_sub_path : Measurable (fun p : Path × Path => p.1 - p.2) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval u).comp measurable_snd)

/-- Translate the left half to start at zero. -/
public theorem ratio_interaction_translate {w : Plane → ℝ} (hw : Measurable w)
    (s t r : ℝ) (x x' y y' : Plane) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Path × Path, interaction w s (s + r) (p.1 - p.2) *
      F (p.1 (s + r) - p.2 (s + r)) ∂((bridge s t x y).prod (bridge s t x' y'))) =
      ∫⁻ p : Path × Path, interaction w 0 r (p.1 - p.2) *
        F (p.1 r - p.2 r) ∂((bridge 0 (t - s) x y).prod (bridge 0 (t - s) x' y')) := by
  let G (p : Path × Path) := interaction w 0 r (p.1 - p.2) * F (p.1 r - p.2 r)
  have hG : Measurable G := ((measurable_interaction hw 0 r).comp measurable_sub_path).mul
    (hF.comp ((ContinuousMap.measurable_eval r).comp measurable_sub_path))
  change _ = ∫⁻ p, G p ∂_
  rw [← map_bridge_translate s t x y, ← map_bridge_translate s t x' y',
    Measure.map_prod_map _ _ (measurable_translatePath s) (measurable_translatePath s),
    lintegral_map hG ((measurable_translatePath s).prodMap (measurable_translatePath s))]
  apply lintegral_congr
  intro p
  have hi := intervalIntegral.integral_comp_add_right (a := 0) (b := r)
    (fun u => w (p.1 u - p.2 u)) s
  change interaction w s (s + r) (p.1 - p.2) * F (p.1 (s + r) - p.2 (s + r)) =
    interaction w 0 r (translatePath s p.1 - translatePath s p.2) * F (p.1 (r + s) - p.2 (r + s))
  congr 1
  · unfold interaction
    simp only [ContinuousMap.sub_apply, translatePath, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hi, zero_add, add_comm r s]
  · rw [add_comm r s]

/-- Reverse the right half to run from the outer endpoint to the midpoint. -/
public theorem ratio_interaction_reverse {w : Plane → ℝ} (hw : Measurable w)
    {s t : ℝ} (hst : s < t) (r : ℝ) (x x' y y' : Plane)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Path × Path, interaction w (t - r) t (p.1 - p.2) *
      F (p.1 (t - r) - p.2 (t - r)) ∂((bridge s t x y).prod (bridge s t x' y'))) =
      ∫⁻ p : Path × Path, interaction w 0 r (p.1 - p.2) *
        F (p.1 r - p.2 r) ∂((bridge 0 (t - s) y x).prod (bridge 0 (t - s) y' x')) := by
  let G (p : Path × Path) := interaction w (-t) (-t + r) (p.1 - p.2) *
    F (p.1 (-t + r) - p.2 (-t + r))
  have hG : Measurable G := ((measurable_interaction hw (-t) (-t + r)).comp measurable_sub_path).mul
    (hF.comp ((ContinuousMap.measurable_eval _).comp measurable_sub_path))
  have hm : Measurable Path.reverse := ContinuousMap.measurable_iff_eval.2 fun u =>
    ContinuousMap.measurable_eval (-u)
  have he : (∫⁻ p : Path × Path, interaction w (t - r) t (p.1 - p.2) *
      F (p.1 (t - r) - p.2 (t - r)) ∂((bridge s t x y).prod (bridge s t x' y'))) =
      ∫⁻ p, G p ∂((bridge (-t) (-s) y x).prod (bridge (-t) (-s) y' x')) := by
    rw [← (bridgeTransform s t hst x y).2.1, ← (bridgeTransform s t hst x' y').2.1,
      Measure.map_prod_map _ _ hm hm, lintegral_map hG (hm.prodMap hm)]
    apply lintegral_congr
    intro p
    have hi := intervalIntegral.integral_comp_sub_left (a := -t) (b := -t + r)
      (fun u => w (p.1 u - p.2 u)) 0
    have hs : -(-t + r) = t - r := by ring
    change ENNReal.ofReal (Real.exp (∫ u in (t - r)..t, w (p.1 u - p.2 u))) *
      F (p.1 (t - r) - p.2 (t - r)) =
      ENNReal.ofReal (Real.exp (∫ u in -t..(-t + r), w (p.1 (-u) - p.2 (-u)))) *
        F (p.1 (-(-t + r)) - p.2 (-(-t + r)))
    have heq : (∫ x in -t..(-t + r), w (p.1 (-x) - p.2 (-x))) =
        ∫ x in (t - r)..t, w (p.1 x - p.2 x) := by
      simpa only [zero_sub, neg_neg, hs] using hi
    rw [heq, hs]
  rw [he]
  have ht : -s - -t = t - s := by ring
  simpa only [ht, G] using ratio_interaction_translate hw (-t) (-s) r y y' x x' hF

/-- On the full half-bridge, the potential integral over the pair is exactly
the one appearing in the relative Feynman–Kac kernel. -/
public theorem ratio_relative_full (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (hw : Measurable (periodize l (pairPotential η d v))) {h : ℝ} (hh : 0 < h)
    (x x' y y' α : Plane) :
    ENNReal.ofReal (heatKernel (2 * h) (y - y' - (x - x') - h • α)) *
      (∫⁻ p : Path × Path, interaction (periodize l (pairPotential η d v)) 0 h (p.1 - p.2)
        ∂((bridge 0 h x y).prod (bridge 0 h x' y'))) =
      relativeKernel η d v l α h (x - x') (y - y') := by
  rw [ratio_relativeKernel_eq]
  congr 1
  let w := periodize l (pairPotential η d v)
  let S (X : Path) := X.comp ⟨fun t : ℝ => 2 * t, by fun_prop⟩
  have hS : Measurable S := ContinuousMap.measurable_iff_eval.2 fun u =>
    ContinuousMap.measurable_eval (2 * u)
  change (∫⁻ p, interaction w 0 h ((fun p : Path × Path => p.1 - p.2) p) ∂_) = _
  rw [← lintegral_map (measurable_interaction hw 0 h) measurable_sub_path,
    ratio_relative_bridge hh, lintegral_map (measurable_interaction hw 0 h) hS]
  apply lintegral_congr
  intro X
  have ht := intervalIntegral.integral_comp_mul_left (fun u => w (X u))
    (a := 0) (b := h) (by norm_num : (2 : ℝ) ≠ 0)
  simp only [interaction, S, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [ht, mul_zero, smul_eq_mul, intervalIntegral.integral_div, div_eq_mul_inv, mul_comm ((2 : ℝ)⁻¹)]

end KPZ.Removal
