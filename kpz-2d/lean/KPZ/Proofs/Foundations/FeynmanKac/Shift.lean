module

public import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Time shift of bridges

The bridge from `(s, z)` to `(t, y)` is the time shift by `s` of the bridge from `(0, z)` to
`(t - s, y)`: `bridgePath s t z y b r = bridgePath 0 (t - s) z y b (r - s)`.  Hence the Feynman–Kac
functional `exp ∫_s^t V(X_r) dr` of the shifted bridges has the same mean as for the bridges
starting at time `0`; and a bridge starts at its initial point almost surely.
-/

open MeasureTheory KPZ
open scoped ENNReal unitInterval

namespace KPZ.Foundations.FeynmanKac

/-- The bridge path over `[s, t]` is the time shift of the one over `[0, t - s]`. -/
public theorem bridgePath_shift (s t : ℝ) (z y : Plane) (b : C(I, Plane)) (r : ℝ) :
    bridgePath s t z y b r = bridgePath 0 (t - s) z y b (r - s) := by
  simp [bridgePath]

/-- A bridge path starts at its initial point if the standard bridge vanishes at `0`. -/
public theorem bridgePath_start (s t : ℝ) (z y : Plane) (b : C(I, Plane)) (hb : b 0 = 0) :
    bridgePath s t z y b s = z := by
  simp [bridgePath, hb]

/-- Clamping a path to `[a, b]` does not change it on `[a, b]`. -/
public theorem clamp_apply_of_mem {a b r : ℝ} (X : Path) (ha : a ≤ r) (hb : r ≤ b) :
    Path.clamp a b X r = X r := by
  simp [Path.clamp, min_eq_right hb, max_eq_right ha]

/-- Almost surely, all `n` standard bridges vanish at `0`. -/
public theorem ae_pi_zero (n : ℕ) :
    ∀ᵐ b ∂Measure.pi (fun _ : Fin n => (KPZ.stdBridge : Measure C(I, Plane))), ∀ i, b i 0 = 0 :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => (KPZ.stdBridge : Measure C(I, Plane))) i
      ).quasiMeasurePreserving.ae (split_bridge_endpoints.mono fun _ hb => hb.1)

/-- The exponential of the potential integrated along `n` paths between two times is measurable
in the paths. -/
public theorem measurable_expIntegral {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (a b : ℝ) : Measurable fun X : Fin n → Path =>
      ENNReal.ofReal (Real.exp (∫ r in a..b, V fun i => X i r)) :=
  (measurable_intervalIntegral (measurable_potential_path hV) measurable_const
    measurable_const).exp.ennreal_ofReal

/-- The mean of the Feynman–Kac functional of bridges over `[s, t]` is that over `[0, t - s]`. -/
public theorem lintegral_exp_shift {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (s t : ℝ) (z y : Fin n → Plane) :
    ∫⁻ Y, ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => Y i r))
        ∂Measure.pi (fun i => bridge s t (z i) (y i)) =
      ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..(t - s), V fun i => X i r))
        ∂Measure.pi (fun i => bridge 0 (t - s) (z i) (y i)) := by
  rw [lintegral_pi_bridge s t z y (measurable_expIntegral hV s t),
    lintegral_pi_bridge 0 (t - s) z y (measurable_expIntegral hV 0 (t - s))]
  refine lintegral_congr fun b => ?_
  have h : ∀ r, (V fun i => bridgePath s t (z i) (y i) (b i) r) =
      (fun u => V fun i => bridgePath 0 (t - s) (z i) (y i) (b i) u) (r - s) := fun r => by
    simp only [bridgePath_shift s t]
  have h2 : (∫ r in s..t, V fun i => bridgePath s t (z i) (y i) (b i) r) =
      ∫ r in (0 : ℝ)..(t - s), V fun i => bridgePath 0 (t - s) (z i) (y i) (b i) r := by
    simp_rw [h]
    rw [intervalIntegral.integral_comp_sub_right (fun u => V fun i =>
      bridgePath 0 (t - s) (z i) (y i) (b i) u) s, sub_self]
  rw [h2]

/-- The same, with the value of the potential at the initial point: the bridges start at `z`. -/
public theorem lintegral_potential_exp_shift {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) (s t : ℝ) (z y : Fin n → Plane) :
    ∫⁻ Y, ENNReal.ofReal (V fun i => Y i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => Y i r))
        ∂Measure.pi (fun i => bridge s t (z i) (y i)) =
      ENNReal.ofReal (V z) * ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..(t - s),
        V fun i => X i r)) ∂Measure.pi (fun i => bridge 0 (t - s) (z i) (y i)) := by
  have hm : Measurable fun Y : Fin n → Path => ENNReal.ofReal (V fun i => Y i s) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_potential_path hV).comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_exp_shift hV s t z y,
    lintegral_pi_bridge s t z y (F := fun Y : Fin n → Path =>
      ENNReal.ofReal (V fun i => Y i s) *
        ENNReal.ofReal (Real.exp (∫ r in s..t, V fun i => Y i r)))
      (hm.mul (measurable_expIntegral hV s t)),
    lintegral_pi_bridge s t z y (measurable_expIntegral hV s t),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pi_zero n] with b hb
  have : (fun i => bridgePath s t (z i) (y i) (b i) s) = z :=
    funext fun i => bridgePath_start s t (z i) (y i) (b i) (hb i)
  rw [this]

end KPZ.Foundations.FeynmanKac
