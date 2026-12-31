module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Legendre transform of a function with a cubic derivative

Paper `paper/phi44eps.tex`, lines 4722–4745 (Step 1 of the proof of Lemma 13.2). Let `f(0) = 0`, let `m = f'` be nonnegative and not decreasing with `m(k)/k` not increasing, and suppose e.magn.fprime:
`Xk - X⁴Gk³ ≤ m(k) ≤ min(Xk, Xk - X⁴Gk³ + CG²k⁵)`.

* `GainProfile.le_quadratic`, `le_sextic`, `quartic_le`: the bounds of `f`;
* `GainProfile.scale`: `f(ak) ≤ a² f(k)` for `a ≥ 1`;
* `GainProfile.exists_max`: for `0 < w` and `8XGw² ≤ 1` the supremum of `kw - f(k)` is attained at a point `k₀ > 0` with `m(k₀) = w`, and it is at most `w²/(2X) + Gw⁴/4 + 8XG²w⁶`;
* `GainProfile.value_lower`, `value_far`: the lower bounds, from `k = w/X`.
-/

public section

open Set

namespace Phi44Eps.Proofs.PressureComparison

/-- The properties of `f(k) = R³(p_R(λ,h) - p_R(λ,0))` and of its derivative `m` that Step 1 uses (e.magn.fprime, line 4726), with `X = χ̄_R` and `G = g_R`. -/
structure GainProfile (f m : ℝ → ℝ) (X G C : ℝ) : Prop where
  X_pos : 0 < X
  G_nonneg : 0 ≤ G
  zero : f 0 = 0
  cont : ContinuousOn f (Ici 0)
  deriv : ∀ k, 0 < k → HasDerivAt f (m k) k
  mean_cont : ContinuousOn m (Ioi 0)
  mean_nonneg : ∀ k, 0 < k → 0 ≤ m k
  mono : ∀ k k', 0 < k → k ≤ k' → m k ≤ m k'
  ratio : ∀ k k', 0 < k → k ≤ k' → m k' / k' ≤ m k / k
  lower : ∀ k, 0 < k → X * k - X ^ 4 * G * k ^ 3 ≤ m k
  upper : ∀ k, 0 < k → m k ≤ X * k
  upper' : ∀ k, 0 < k → m k ≤ X * k - X ^ 4 * G * k ^ 3 + C * G ^ 2 * k ^ 5

/-- Comparison of two functions on `[0,∞)` by their derivatives. -/
private theorem le_of_deriv_le {f F f' F' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hF : ContinuousOn F (Ici 0)) (hf' : ∀ k, 0 < k → HasDerivAt f (f' k) k)
    (hF' : ∀ k, 0 < k → HasDerivAt F (F' k) k) (h0 : f 0 ≤ F 0) (h : ∀ k, 0 < k → f' k ≤ F' k) {k : ℝ} (hk : 0 ≤ k) : f k ≤ F k := by
  have hd (k : ℝ) (hk : 0 < k) : HasDerivAt (fun k => F k - f k) (F' k - f' k) k := (hF' k hk).sub (hf' k hk)
  have hm : MonotoneOn (fun k => F k - f k) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hF.sub hf) (fun k hk => ?_) fun k hk => ?_
    · rw [interior_Ici] at hk
      exact (hd k hk).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hk
      rw [(hd k hk).deriv]
      exact sub_nonneg.2 (h k hk)
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hk) hk
  simp only at this
  linarith

private theorem hasDerivAt_poly (a b c k : ℝ) :
    HasDerivAt (fun k : ℝ => a * k ^ 2 / 2 + b * k ^ 4 / 4 + c * k ^ 6 / 6) (a * k + b * k ^ 3 + c * k ^ 5) k := by
  have h2 := ((hasDerivAt_pow 2 k).const_mul a).div_const 2
  have h4 := ((hasDerivAt_pow 4 k).const_mul b).div_const 4
  have h6 := ((hasDerivAt_pow 6 k).const_mul c).div_const 6
  refine ((h2.fun_add h4).fun_add h6).congr_deriv ?_
  push_cast
  ring

namespace GainProfile

variable {f m : ℝ → ℝ} {X G C : ℝ} (H : GainProfile f m X G C)

include H

theorem nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ f k :=
  le_of_deriv_le (f := fun _ => 0) (f' := fun _ => 0) continuousOn_const H.cont (fun k _ => hasDerivAt_const k 0) H.deriv H.zero.ge H.mean_nonneg hk

theorem le_quadratic {k : ℝ} (hk : 0 ≤ k) : f k ≤ X * k ^ 2 / 2 := by
  have h := le_of_deriv_le H.cont (Continuous.continuousOn (by fun_prop)) H.deriv (fun k _ => hasDerivAt_poly X 0 0 k) (by simp [H.zero])
    (fun k hk => (H.upper k hk).trans_eq (by ring)) hk
  linarith

theorem le_sextic {k : ℝ} (hk : 0 ≤ k) : f k ≤ X * k ^ 2 / 2 - X ^ 4 * G * k ^ 4 / 4 + C * G ^ 2 * k ^ 6 / 6 := by
  have h := le_of_deriv_le H.cont (Continuous.continuousOn (by fun_prop)) H.deriv (fun k _ => hasDerivAt_poly X (-(X ^ 4 * G)) (C * G ^ 2) k) (by simp [H.zero])
    (fun k hk => (H.upper' k hk).trans_eq (by ring)) hk
  linarith

theorem quartic_le {k : ℝ} (hk : 0 ≤ k) : X * k ^ 2 / 2 - X ^ 4 * G * k ^ 4 / 4 ≤ f k := by
  have h := le_of_deriv_le (Continuous.continuousOn (by fun_prop)) H.cont (fun k _ => hasDerivAt_poly X (-(X ^ 4 * G)) 0 k) H.deriv (by simp [H.zero])
    (fun k hk => le_trans (by ring_nf; rfl) (H.lower k hk)) hk
  linarith

/-- `f(ak) ≤ a² f(k)` for `a ≥ 1` (line 4739). -/
theorem scale {a k : ℝ} (ha : 1 ≤ a) (hk : 0 ≤ k) : f (a * k) ≤ a ^ 2 * f k := by
  have ha0 : 0 < a := one_pos.trans_le ha
  refine le_of_deriv_le (f := fun k => f (a * k)) (F := fun k => a ^ 2 * f k) (f' := fun k => m (a * k) * a) (F' := fun k => a ^ 2 * m k)
    (H.cont.comp (by fun_prop) fun k hk => mul_nonneg ha0.le hk) (continuousOn_const.mul H.cont) (fun k hk => ?_) (fun k hk => (H.deriv k hk).const_mul _)
    (by simp [H.zero]) (fun k hk => ?_) hk
  · have h0 : HasDerivAt (fun k => a * k) a k := by simpa only [mul_one] using (hasDerivAt_id' k).const_mul a
    exact (H.deriv (a * k) (mul_pos ha0 hk)).comp k h0
  · have h1 := H.ratio k (a * k) hk (le_mul_of_one_le_left hk.le ha)
    rw [div_le_div_iff₀ (mul_pos ha0 hk) hk] at h1
    have h2 : m (a * k) ≤ m k * a := le_of_mul_le_mul_right (h1.trans_eq (by ring)) hk
    calc m (a * k) * a ≤ m k * a * a := mul_le_mul_of_nonneg_right h2 ha0.le
      _ = a ^ 2 * m k := by ring

/-- The first lower bound of the supremum. -/
theorem value_quadratic {w : ℝ} (hw : 0 ≤ w) : w ^ 2 / (2 * X) ≤ w / X * w - f (w / X) := by
  have hX := H.X_pos
  have h := H.le_quadratic (div_nonneg hw hX.le)
  have e : w / X * w - X * (w / X) ^ 2 / 2 = w ^ 2 / (2 * X) := by
    field_simp
    ring
  linarith

/-- The second lower bound of the supremum. -/
theorem value_lower {w : ℝ} (hw : 0 ≤ w) : w ^ 2 / (2 * X) + G / 4 * w ^ 4 - C / (6 * X ^ 6) * G ^ 2 * w ^ 6 ≤ w / X * w - f (w / X) := by
  have hX := H.X_pos
  have h := H.le_sextic (div_nonneg hw hX.le)
  have e : w / X * w - (X * (w / X) ^ 2 / 2 - X ^ 4 * G * (w / X) ^ 4 / 4 + C * G ^ 2 * (w / X) ^ 6 / 6) =
      w ^ 2 / (2 * X) + G / 4 * w ^ 4 - C / (6 * X ^ 6) * G ^ 2 * w ^ 6 := by
    field_simp
    ring
  linarith

/-- The lower bound of the supremum for large `w` (line 4740), if the quartic term dominates up to `Gw² = c²`. -/
theorem value_far {c w : ℝ} (hc : 0 < c) (hC : C / (6 * X ^ 6) * c ^ 2 ≤ 1 / 8) (hw : 0 ≤ w) (hGw : c ^ 2 ≤ G * w ^ 2) :
    1 / 2 * (1 / X + c ^ 2 / 4) * w ^ 2 ≤ w / X * w - f (w / X) := by
  have hX := H.X_pos
  have hc2 : 0 < c ^ 2 := by positivity
  have hG : 0 < G := H.G_nonneg.lt_of_ne fun h => by
    rw [← h, zero_mul] at hGw
    linarith
  set v : ℝ := c / √G with hv
  have hs : 0 < √G := Real.sqrt_pos.2 hG
  have hv0 : 0 < v := div_pos hc hs
  have hGv : G * v ^ 2 = c ^ 2 := by
    rw [hv, div_pow, Real.sq_sqrt hG.le, mul_div_cancel₀ _ hG.ne']
  have hvw : v ≤ w := by
    refine le_of_sq_le_sq ?_ hw
    exact le_of_mul_le_mul_left (hGv.trans_le hGw) hG
  have ha : 1 ≤ w / v := (one_le_div hv0).2 hvw
  have h1 := H.scale ha (div_nonneg hv0.le hX.le)
  have e1 : w / v * (v / X) = w / X := by field_simp
  rw [e1] at h1
  have h2 := H.value_lower hv0.le
  have h3 : v ^ 2 / (2 * X) + G / 8 * v ^ 4 ≤ v / X * v - f (v / X) := by
    have h4 : C / (6 * X ^ 6) * G ^ 2 * v ^ 6 ≤ G / 8 * v ^ 4 := by
      calc C / (6 * X ^ 6) * G ^ 2 * v ^ 6 = C / (6 * X ^ 6) * (G * v ^ 2) * (G * v ^ 4) := by ring
        _ ≤ 1 / 8 * (G * v ^ 4) := by
          rw [hGv]
          exact mul_le_mul_of_nonneg_right hC (by positivity)
        _ = G / 8 * v ^ 4 := by ring
    linarith
  calc 1 / 2 * (1 / X + c ^ 2 / 4) * w ^ 2 = (w / v) ^ 2 * (v ^ 2 / (2 * X) + G / 8 * v ^ 4) := by
        rw [← hGv]
        field_simp
        ring
    _ ≤ (w / v) ^ 2 * (v / X * v - f (v / X)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = w / X * w - (w / v) ^ 2 * f (v / X) := by
        field_simp
    _ ≤ w / X * w - f (w / X) := by linarith

/-- For small `Gw²` the supremum is attained (lines 4731–4737). -/
theorem exists_max {w : ℝ} (hw : 0 < w) (hGw : 8 * X * G * w ^ 2 ≤ 1) :
    ∃ k₀, 0 < k₀ ∧ m k₀ = w ∧ (∀ k, 0 ≤ k → k * w - f k ≤ k₀ * w - f k₀) ∧ k₀ * w - f k₀ ≤ w ^ 2 / (2 * X) + G / 4 * w ^ 4 + 8 * X * G ^ 2 * w ^ 6 := by
  have hX := H.X_pos
  have hl : 0 < w / X := div_pos hw hX
  have hle : w / X ≤ 2 * w / X := by gcongr; linarith
  have h1 : m (w / X) ≤ w := (H.upper _ hl).trans_eq (mul_div_cancel₀ _ hX.ne')
  have h2 : w ≤ m (2 * w / X) := by
    refine le_trans ?_ (H.lower _ (hl.trans_le hle))
    have e : X * (2 * w / X) - X ^ 4 * G * (2 * w / X) ^ 3 = 2 * w - w * (8 * X * G * w ^ 2) := by
      field_simp
      ring
    rw [e]
    nlinarith
  obtain ⟨k₀, ⟨hk1, hk2⟩, hk⟩ := intermediate_value_Icc hle (H.mean_cont.mono fun k hk => hl.trans_le hk.1) ⟨h1, h2⟩
  have hk0 : 0 < k₀ := hl.trans_le hk1
  refine ⟨k₀, hk0, hk, fun k hk' => ?_, ?_⟩
  · -- the tangent at `k₀`
    have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => s * w - f s) (w - m s) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const w).fun_sub (H.deriv s hs)
    have hc : ContinuousOn (fun s => s * w - f s) (Ici 0) := (Continuous.continuousOn (by fun_prop)).sub H.cont
    rcases le_total k k₀ with h | h
    · have hm : MonotoneOn (fun s => s * w - f s) (Icc 0 k₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 k₀) (hc.mono fun s hs => hs.1) (fun s hs => ?_) fun s hs => ?_
        · rw [interior_Icc] at hs
          exact (hd s hs.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hs
          rw [(hd s hs.1).deriv, ← hk]
          exact sub_nonneg.2 (H.mono _ _ hs.1 hs.2.le)
      exact hm ⟨hk', h⟩ ⟨hk0.le, le_rfl⟩ h
    · have hm : AntitoneOn (fun s => s * w - f s) (Ici k₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici k₀) (hc.mono fun s hs => hk0.le.trans hs) (fun s hs => ?_) fun s hs => ?_
        · rw [interior_Ici] at hs
          exact (hd s (hk0.trans hs)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hs
          rw [(hd s (hk0.trans hs)).deriv, ← hk]
          exact sub_nonpos.2 (H.mono _ _ hk0 (mem_Ioi.1 hs).le)
      exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
  · have h3 := H.quartic_le hk0.le
    obtain ⟨a, ha⟩ : ∃ a, a = X * k₀ - w := ⟨_, rfl⟩
    have ek : k₀ = (w + a) / X := by
      rw [ha]
      field_simp
      ring
    have ha0 : 0 ≤ a := by
      rw [div_le_iff₀ hX] at hk1
      linarith
    have haw : a ≤ w := by
      rw [le_div_iff₀ hX] at hk2
      linarith
    have e1 : k₀ * w - (X * k₀ ^ 2 / 2 - X ^ 4 * G * k₀ ^ 4 / 4) = (w ^ 2 - a ^ 2) / (2 * X) + G / 4 * (w + a) ^ 4 := by
      rw [ek]
      field_simp
      ring
    have h4 : (w + a) ^ 4 ≤ w ^ 4 + 16 * w ^ 3 * a := by
      have i1 : a ^ 2 ≤ w * a := by nlinarith
      have i2 : a ^ 3 ≤ w ^ 2 * a := by nlinarith
      have i3 : a ^ 4 ≤ w ^ 3 * a := by nlinarith [mul_nonneg ha0 ha0, pow_nonneg hw.le 3]
      nlinarith [mul_le_mul_of_nonneg_left i1 (sq_nonneg w), mul_le_mul_of_nonneg_left i2 hw.le, mul_nonneg (pow_nonneg hw.le 3) ha0]
    have h5 : G / 4 * (w + a) ^ 4 ≤ G / 4 * (w ^ 4 + 16 * w ^ 3 * a) := mul_le_mul_of_nonneg_left h4 (by have := H.G_nonneg; positivity)
    have h6 : 4 * G * w ^ 3 * a ≤ a ^ 2 / (2 * X) + 8 * X * G ^ 2 * w ^ 6 := by
      have e2 : a ^ 2 / (2 * X) + 8 * X * G ^ 2 * w ^ 6 - 4 * G * w ^ 3 * a = (a - 4 * X * G * w ^ 3) ^ 2 / (2 * X) := by
        field_simp
        ring
      have : 0 ≤ (a - 4 * X * G * w ^ 3) ^ 2 / (2 * X) := by positivity
      linarith
    have e3 : (w ^ 2 - a ^ 2) / (2 * X) = w ^ 2 / (2 * X) - a ^ 2 / (2 * X) := sub_div _ _ _
    linarith

end GainProfile

end Phi44Eps.Proofs.PressureComparison
