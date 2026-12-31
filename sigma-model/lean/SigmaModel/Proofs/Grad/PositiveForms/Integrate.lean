module

public import SigmaModel.Proofs.Grad.PositiveForms.Anchors
public import SigmaModel.Proofs.Grad.PositiveForms.Absorb

/-!
# Integrating the local bounds for GradVelocityPositiveForms
P2:L3437–3445. Keep the leading coefficients independent of the constants
in the coordinate and velocity estimates.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityPositiveForms

open Compact Grad Bg GradVelocityCost

variable {g : Grid} {d : ℕ}

@[expose] noncomputable def integratedError (N A C : ℝ) : ℝ :=
  N * (80 * (100 * C ^ 2) ^ 2) + 2 * (4 ^ (5 / 2 : ℝ) * (2 * N * C) ^ (5 / 2 : ℝ) +
    16 * (6 * C) ^ 2 * (N * A + 2 * N * C) ^ (5 / 2 : ℝ))

theorem integrated_forms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Config g.Y (d+1)} {w : g.Y → Amb (d+1)}
    (q v : Ω → g.X → Amb (d+1)) (P : g.X → Amb (d+1)) (H : g.X → Amb (d+1) →L[ℝ] Amb (d+1))
    {α β C A N K T τ noise : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hK : 1 ≤ K) (hn : 0 ≤ noise) (hL : (1 : ℝ) ≤ g.L) (hrate : α ≤ β)
    (hw : Tangent V w) (hunit : ∀ z x, ‖q z x‖ = 1) (hq : ∀ x, Measurable (fun z => q z x))
    (hdeg : ∀ x : g.X, ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) ≤ N)
    (hsmall : ∀ x, noise + chordAverage α V x ≤ 1)
    (hscale : ∀ x, noise + chordAverage α V x ≤ T * τ)
    (h : ∀ x, AnchorBounds μ q v P H x (V (g.index x)) (w (g.index x))
      C (chordAverage α V x) noise (gradB α V w x)
      (A / g.L * gradB β V w x) (A / g.L * chordAverage β V x)) :
    (∫ z, normalizedExtension (fun Q => K * edgeForm Q (v z) + chordForm Q (v z)) (q z) ∂μ) ≤
      K * (2 * N * A^2 / (g.L : ℝ)^2) * (∑ x, gradB β V w x ^ 2) +
      (2 * 2 ^ (5 / 2 : ℝ) * (N*A) ^ (5 / 2 : ℝ)) * (g.L : ℝ)^(-(5 / 2 : ℝ)) *
        (∑ x, chordAverage β V x ^ (5 / 2 : ℝ) * ‖w (g.index x)‖^2) +
      K * integratedError N A C * (∑ x, (T^2 * τ^2 * gradB α V w x ^ 2 +
        (chordAverage α V x ^ 3 + noise ^ (5 / 2 : ℝ)) * ‖w (g.index x)‖^2)) := by
  let L : ℝ := g.L
  have hL' : 0 < L := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hK₀ : 0 ≤ K := by linarith
  let t := chordAverage α V
  let ts := chordAverage β V
  let b := gradB α V w
  let bs := gradB β V w
  let m := fun x => ‖w (g.index x)‖
  let err := fun x => T^2 * τ^2 * b x ^ 2 + (t x ^ 3 + noise ^ (5 / 2 : ℝ)) * m x ^ 2
  let ep := fun x => 2 * (A / L * bs x) ^ 2 + 80 * (100 * C ^ 2) ^ 2 * err x
  let j := fun x => N * A / L * ts x
  let coef := 4 ^ (5 / 2 : ℝ) * (2 * N * C) ^ (5 / 2 : ℝ) +
    16 * (6 * C) ^ 2 * (N * A + 2 * N * C) ^ (5 / 2 : ℝ)
  let sp := fun x => 2 * (2 ^ (5 / 2 : ℝ) * j x ^ (5 / 2 : ℝ) * m x ^ 2 + coef * err x)
  have ht (x) : 0 ≤ t x := edgeAverage_nonneg _ _ _
  have hts (x) : 0 ≤ ts x := edgeAverage_nonneg _ _ _
  have herr (x) : 0 ≤ err x := by
    have := ht x
    dsimp [err]
    positivity
  have he (x) : 0 ≤ ep x := by
    have := herr x
    dsimp [ep]
    positivity
  have hS (x) :
    Integrable (fun z => edgeVariation (q z) x ^ Compact.p * ‖v z x‖ ^ 2) μ ∧
    (∫ z, edgeVariation (q z) x ^ Compact.p * ‖v z x‖ ^ 2 ∂μ) ≤ sp x := by
    obtain ⟨hV, _⟩ := local_velocity (h x) hunit hq (hw _) hC (ht x) hn
      (gradB_nonneg _ _ _ _) (hsmall x)
    have hs := local_chord (h x) hq (hdeg x) hC₀ (ht x) hn (by have := hts x; positivity)
    have hs' : MomentBound μ 5 (fun z => edgeVariation (q z) x)
        (j x + (2 * N * C) * (t x ^ 3 + noise)) := hs.mono (by dsimp [j, t, ts, L]; ring_nf; rfl)
    obtain ⟨hi, hi'⟩ := chord_integral (u := w (g.index x))
      (fun z => edgeVariation_nonneg (q z) x) hs' (hV x (by simp [siteDist]))
    refine ⟨hi, ?_⟩
    have hts' : ts x ≤ t x :=
      average_rate hrate (edgeVariation (ambientConfig V)) (edgeVariation_nonneg _) _
    have hj : j x ≤ N * A * t x := by
      dsimp [j]
      have hh : N * A / L ≤ N * A :=
        (div_le_iff₀ hL').mpr (le_mul_of_one_le_right (by positivity) hL)
      exact mul_le_mul hh hts' (hts x) (by positivity)
    have hlocal := chord_power_split (A := j x) (C := 2 * N * C) (W := N * A)
      (H := 6 * C) (B := b x) (m := m x) (by have := hts x; dsimp [j]; positivity)
      (by positivity) (ht x) hn (by positivity) hj (hsmall x) (hscale x)
    dsimp only at hlocal
    unfold Compact.p
    refine hi'.trans ?_
    dsimp [sp, coef, err, m] at *
    nlinarith only [hlocal]
  have hE (x y : g.X) (hxy : siteDist x y = 1) :
      Integrable (fun z => ‖projection (q z x) (v z y - v z x)‖^2) μ ∧
      (∫ z, ‖projection (q z x) (v z y - v z x)‖^2 ∂μ) ≤ ep x := by
    let f := fun z => projection (q z x) (v z y - v z x)
    have hF := (local_velocity (h x) hunit hq (hw _) hC (ht x) hn
      (gradB_nonneg _ _ _ _) (hsmall x)).2 y hxy
    have hm : MemLp f 2 μ := hF.mem
    refine ⟨by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num), ?_⟩
    have hf := integral_norm_pow (n := 2) (by decide) (by simpa using hm)
    norm_num at hf
    refine hf.le.trans ((pow_le_pow_left₀ (lp_nonneg _ _) hF.bound 2).trans ?_)
    exact edge_square_split (ht x) hn rfl (hsmall x) (hscale x)
  have hh := sum_positive_forms q v K N ep sp hK₀ he hunit hdeg hE hS
  refine hh.trans ?_
  have hEq (x : g.X) :
      j x ^ (5 / 2 : ℝ) = (N*A) ^ (5 / 2 : ℝ) * L ^ (-(5/2 : ℝ)) * ts x ^ (5 / 2 : ℝ) := by
    dsimp only [j]
    rw [Real.mul_rpow (by positivity) (hts x), div_eq_mul_inv,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hL'.le), Real.inv_rpow hL'.le,
      Real.rpow_neg hL'.le]
  have hEs : (∑ x, ep x) = (2 * A^2 / L^2) * (∑ x, bs x^2) +
      80 * (100 * C ^ 2)^2 * ∑ x, err x := by
    calc
      _ = ∑ x : g.X, ((2 * A^2 / L^2) * bs x^2 + 80 * (100 * C^2)^2 * err x) := by
        exact Finset.sum_congr rfl (fun x _ => by dsimp [ep]; rw [mul_pow, div_pow]; ring)
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  let c := 2 * 2 ^ (5 / 2 : ℝ) * (N*A) ^ (5 / 2 : ℝ) * L ^ (-(5 / 2 : ℝ))
  have hSs : (∑ x, sp x) = c * (∑ x, ts x ^ (5 / 2 : ℝ) * m x^2) +
      2 * coef * ∑ x, err x := by
    calc
      _ = ∑ x : g.X, (c * (ts x ^ (5 / 2 : ℝ) * m x^2) + 2 * coef * err x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp only [sp, c]
        rw [hEq]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hEs, hSs]
  have h₀ : 0 ≤ coef := by dsimp [coef]; positivity
  have hsum : 0 ≤ ∑ x, err x := Finset.sum_nonneg fun x _ => herr x
  have h₁ := mul_le_mul_of_nonneg_right hK (show 0 ≤ 2 * coef * ∑ x, err x by positivity)
  change _ ≤ K * (2 * N * A^2 / L^2) * (∑ x, bs x^2) +
    c * (∑ x, ts x ^ (5 / 2 : ℝ) * m x^2) + K *
      (N * (80 * (100 * C ^ 2)^2) + 2 * coef) * ∑ x, err x
  simp only [div_eq_mul_inv]
  nlinarith only [h₁]

end SigmaModel.GradVelocityPositiveForms
