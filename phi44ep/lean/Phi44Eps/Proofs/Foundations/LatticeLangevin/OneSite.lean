module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Forced.ExistsUnique
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One site of the Langevin equation in a given environment

The equation `u(t) = u(0) + ∫₀ᵗ (h - a u - g u³) ds + √2 w(t)` for one real path, where `h` is the influence of the other sites. `oneSite_compare` compares two solutions
with different environments and different noises: if `v = (u - u') - √2 (w - w')` is larger than the maximum of `√2 |w - w'|`, then `u - u'` has the sign of `v`, and the
terms with `a` and `g` decrease `|v|`. So no power of the noise enters. This is the a priori bound for the construction in Section 15.5 (`paper/phi44eps.tex`,
lines 5692–5712).
-/

public section

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.LatticeLangevin

/-- `u` solves the equation at one site, in the environment `h` and with the noise `w`. -/
structure OneSite (a g : ℝ) (h w u : ℝ≥0 → ℝ) : Prop where
  continuous : Continuous u
  integral_eq : ∀ t : ℝ≥0, u t = u 0 + (∫ s in (0 : ℝ)..t, (h s.toNNReal - a * u s.toNNReal - g * u s.toNNReal ^ 3)) + √2 * w t

private theorem sub_le_of_oneSite {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) {h h' w w' u u' : ℝ≥0 → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hu : OneSite a g h w u) (hu' : OneSite a g h' w' u') {T : ℝ≥0} {W : ℝ} (hW : ∀ t ≤ T, √2 * |w t - w' t| ≤ W) :
    u T - u' T ≤ |u 0 - u' 0| + 2 * W + ∫ s in (0 : ℝ)..T, |h s.toNNReal - h' s.toNNReal| := by
  have hr := continuous_real_toNNReal
  have hc : Continuous fun s : ℝ => u s.toNNReal := hu.continuous.comp hr
  have hc' : Continuous fun s : ℝ => u' s.toNNReal := hu'.continuous.comp hr
  have hhc : Continuous fun s : ℝ => h s.toNNReal := hh.comp hr
  have hhc' : Continuous fun s : ℝ => h' s.toNNReal := hh'.comp hr
  set B : ℝ → ℝ := fun s => (h s.toNNReal - a * u s.toNNReal - g * u s.toNNReal ^ 3) - (h' s.toNNReal - a * u' s.toNNReal - g * u' s.toNNReal ^ 3) with hB
  have hD : Continuous fun s : ℝ => h s.toNNReal - a * u s.toNNReal - g * u s.toNNReal ^ 3 :=
    (hhc.sub (hc.const_mul a)).sub ((hc.pow 3).const_mul g)
  have hD' : Continuous fun s : ℝ => h' s.toNNReal - a * u' s.toNNReal - g * u' s.toNNReal ^ 3 :=
    (hhc'.sub (hc'.const_mul a)).sub ((hc'.pow 3).const_mul g)
  have hBc : Continuous B := hD.sub hD'
  have hRc : Continuous fun s : ℝ => |h s.toNNReal - h' s.toNNReal| := by fun_prop
  set v : ℝ → ℝ := fun t => (u 0 - u' 0) + ∫ s in (0 : ℝ)..t, B s with hv
  have hvu : ∀ t : ℝ, 0 ≤ t → v t = (u t.toNNReal - u' t.toNNReal) - √2 * (w t.toNNReal - w' t.toNNReal) := by
    intro t ht
    have e1 := hu.integral_eq t.toNNReal
    have e2 := hu'.integral_eq t.toNNReal
    rw [Real.coe_toNNReal t ht] at e1 e2
    have e3 : ∫ s in (0 : ℝ)..t, B s = (∫ s in (0 : ℝ)..t, (h s.toNNReal - a * u s.toNNReal - g * u s.toNNReal ^ 3)) -
        ∫ s in (0 : ℝ)..t, (h' s.toNNReal - a * u' s.toNNReal - g * u' s.toNNReal ^ 3) :=
      intervalIntegral.integral_sub (hD.intervalIntegrable _ _) (hD'.intervalIntegrable _ _)
    simp only [hv]
    linarith only [e1, e2, e3]
  have hW0 : 0 ≤ W := (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg _)).trans (hW 0 zero_le)
  -- the barrier
  have key : ∀ η : ℝ, 0 < η → v T ≤ |u 0 - u' 0| + W + (∫ s in (0 : ℝ)..T, |h s.toNNReal - h' s.toNNReal|) + η * T := by
    intro η hη
    have hvc : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt v (B t) (Ici t) t := fun t ht =>
      (Forced.hasDerivWithinAt_integral hBc.continuousOn ht).const_add _
    have hGd : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun t => |u 0 - u' 0| + W + (∫ s in (0 : ℝ)..t, |h s.toNNReal - h' s.toNNReal|) + η * t)
        (|h t.toNNReal - h' t.toNNReal| + η) (Ici t) t := fun t ht => by
      have h1 := (Forced.hasDerivWithinAt_integral hRc.continuousOn ht).const_add (|u 0 - u' 0| + W)
      have h2 := ((hasDerivAt_id t).const_mul η).hasDerivWithinAt (s := Ici t)
      rw [mul_one] at h2
      exact h1.add h2
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := v) (f' := B) (a := 0) (b := T) ?_ hvc
      (B := fun t => |u 0 - u' 0| + W + (∫ s in (0 : ℝ)..t, |h s.toNNReal - h' s.toNNReal|) + η * t) ?_ ?_ hGd ?_ ⟨T.2, le_rfl⟩
    · exact (continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hBc.intervalIntegrable _ _) _)).continuousOn
    · simp only [hv, intervalIntegral.integral_same, add_zero, mul_zero]
      linarith only [le_abs_self (u 0 - u' 0), hW0]
    · exact ((continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hRc.intervalIntegrable _ _) _)).add
        (continuous_const.mul continuous_id)).continuousOn
    · intro t ht hvt
      have hI : 0 ≤ ∫ s in (0 : ℝ)..t, |h s.toNNReal - h' s.toNNReal| := intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
      have h1 : W ≤ v t := by
        rw [hvt]
        linarith only [abs_nonneg (u 0 - u' 0), hI, mul_nonneg hη.le ht.1]
      rw [hvu t ht.1] at h1
      have h2 := hW t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2.le)
      have h3 : -(√2 * |w t.toNNReal - w' t.toNNReal|) ≤ √2 * (w t.toNNReal - w' t.toNNReal) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.sqrt_nonneg 2)
      have hd : 0 ≤ u t.toNNReal - u' t.toNNReal := by linarith only [h1, h2, h3]
      have hcub : 0 ≤ u t.toNNReal ^ 3 - u' t.toNNReal ^ 3 := sub_nonneg.2 ((Odd.strictMono_pow (n := 3) (by decide)).monotone (sub_nonneg.1 hd))
      have h4 := le_abs_self (h t.toNNReal - h' t.toNNReal)
      simp only [hB]
      nlinarith only [mul_nonneg ha hd, mul_nonneg hg hcub, h4, hη]
  have hv1 : v T ≤ |u 0 - u' 0| + W + ∫ s in (0 : ℝ)..T, |h s.toNNReal - h' s.toNNReal| := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hT : 0 < (T : ℝ) + 1 := by positivity
    refine (key (η / (T + 1)) (div_pos hη hT)).trans (add_le_add_right ?_ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    nlinarith only [hη]
  rw [hvu T T.2, Real.toNNReal_coe] at hv1
  have h2 := hW T le_rfl
  have h3 : √2 * (w T - w' T) ≤ √2 * |w T - w' T| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg 2)
  linarith only [hv1, h2, h3]

/-- **Two solutions at one site** with different environments, noises and initial values. -/
theorem oneSite_compare {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) {h h' w w' u u' : ℝ≥0 → ℝ} (hh : Continuous h) (hh' : Continuous h')
    (hu : OneSite a g h w u) (hu' : OneSite a g h' w' u') {T : ℝ≥0} {W : ℝ} (hW : ∀ t ≤ T, √2 * |w t - w' t| ≤ W) :
    |u T - u' T| ≤ |u 0 - u' 0| + 2 * W + ∫ s in (0 : ℝ)..T, |h s.toNNReal - h' s.toNNReal| := by
  refine abs_sub_le_iff.2 ⟨sub_le_of_oneSite ha hg hh hh' hu hu' hW, ?_⟩
  have := sub_le_of_oneSite ha hg hh' hh hu' hu (W := W) (fun t ht => by rw [abs_sub_comm]; exact hW t ht)
  simpa only [abs_sub_comm] using this

/-- The zero path is the solution without environment and noise. -/
theorem oneSite_zero (a g : ℝ) : OneSite a g (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨continuous_const, fun t => by simp⟩

/-- **One site has a solution** for every continuous environment and every continuous noise that starts at zero. -/
theorem exists_oneSite {a g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) {h w : ℝ≥0 → ℝ} (hh : Continuous h) (hw : Continuous w) (hw0 : w 0 = 0) (u₀ : ℝ) :
    ∃ u : ℝ≥0 → ℝ, u 0 = u₀ ∧ OneSite a g h w u := by
  have hb : IsDissipativeDrift (X := Unit) (fun t φ x => h t - a * φ x - g * φ x ^ 3) := by
    refine ⟨?_, fun T r => ⟨a + g * (3 * r ^ 2), fun t _ φ ψ hφ hψ => ?_⟩, 1, 0, Matrix.PosDef.one, fun t φ ψ => ?_⟩
    · refine continuous_pi fun x => ?_
      have h1 : Continuous fun p : ℝ≥0 × (Unit → ℝ) => p.2 x := (continuous_apply x).comp continuous_snd
      exact ((hh.comp continuous_fst).sub (h1.const_mul a)).sub ((h1.pow 3).const_mul g)
    · have hr : 0 ≤ r := (norm_nonneg _).trans hφ
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      have h1 : |φ x| ≤ r := (norm_le_pi_norm φ x).trans hφ
      have h2 : |ψ x| ≤ r := (norm_le_pi_norm ψ x).trans hψ
      have h3 : |φ x - ψ x| ≤ ‖φ - ψ‖ := norm_le_pi_norm (φ - ψ) x
      have h4 : |φ x ^ 2 + φ x * ψ x + ψ x ^ 2| ≤ 3 * r ^ 2 := by
        obtain ⟨p1, p2⟩ := abs_le.1 h1
        obtain ⟨q1, q2⟩ := abs_le.1 h2
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have h5 : (h t - a * φ x - g * φ x ^ 3) - (h t - a * ψ x - g * ψ x ^ 3) = -((a + g * (φ x ^ 2 + φ x * ψ x + ψ x ^ 2)) * (φ x - ψ x)) := by ring
      rw [Pi.sub_apply, h5, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ((abs_add_le _ _).trans ?_) h3 (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg hg]
      gcongr
    · have h1 : 0 ≤ φ () ^ 2 + φ () * ψ () + ψ () ^ 2 := by nlinarith [sq_nonneg (φ () + ψ ()), sq_nonneg (φ ()), sq_nonneg (ψ ())]
      have h2 : (φ () - ψ ()) * ((h t - a * φ () - g * φ () ^ 3) - (h t - a * ψ () - g * ψ () ^ 3)) =
          -((a + g * (φ () ^ 2 + φ () * ψ () + ψ () ^ 2)) * (φ () - ψ ()) ^ 2) := by ring
      simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, zero_mul, PUnit.default_eq_unit]
      rw [h2]
      exact neg_nonpos.2 (by positivity)
  obtain ⟨u, ⟨hu0, hu⟩, -⟩ := forcedEquationExistsUnique Unit _ hb (fun t _ => √2 * w t) (continuous_pi fun _ => hw.const_mul _) fun _ => u₀
  refine ⟨fun t => u t (), congrFun hu0 (), (continuous_apply ()).comp hu.continuous, fun t => ?_⟩
  have := hu.integral_eq t ()
  simpa only [hw0, mul_zero, sub_zero] using this

end Phi44Eps.Proofs.LatticeLangevin
