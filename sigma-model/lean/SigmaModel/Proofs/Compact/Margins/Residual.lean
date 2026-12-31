module

public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! Residual support and nonzero block means, P2:L1120, L1876. -/

public section

namespace SigmaModel
open Compact CompactMargins

private theorem prediction_near {g : Grid} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hP : g.PredictionBound φ K c C) (hs : ∀ x, ∑ Y, g.P φ K x Y = 1)
    {n : ℕ} (V : Config g.Y n) {τ : ℝ} (hτ : 0 < τ) (hV : V ∈ chart τ)
    (x : g.X) :
    ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤
      C * (2 / c) * expMass (c / 2) * τ := by
  have he : g.predict φ K V x - (V (g.index x) : Amb n) =
      ∑ Y, g.P φ K x Y • ((V Y : Amb n) - (V (g.index x) : Amb n)) := by
    simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
  rw [he]
  have hm (Y : g.Y) : (siteDist (g.index x) Y : ℝ) * Real.exp (-c * siteDist (g.index x) Y)
      ≤ (2 / c) * Real.exp (-(c / 2) * siteDist (g.index x) Y) := by
    let s : ℝ := siteDist (g.index x) Y
    have h : c / 2 * s ≤ Real.exp (c / 2 * s) := by linarith [Real.add_one_le_exp (c / 2 * s)]
    have h' : s ≤ (2 / c) * Real.exp (c / 2 * s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    change s * Real.exp (-c * s) ≤ (2 / c) * Real.exp (-(c / 2) * s)
    calc
      _ ≤ ((2 / c) * Real.exp (c / 2 * s)) * Real.exp (-c * s) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    _ ≤ ∑ Y, ‖g.P φ K x Y • ((V Y : Amb n) - (V (g.index x) : Amb n))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ Y, C * (2 / c) * τ * Real.exp (-(c / 2) * siteDist (g.index x) Y) := by
      apply Finset.sum_le_sum
      intro Y _
      have hp := hP x Y 0
      have hp' : |g.P φ K x Y| ≤ C * Real.exp (-c * siteDist (g.index x) Y) :=
        (le_add_of_nonneg_right (by positivity)).trans hp
      have hv := chord_path V (fun e => (hV e).le) Y (g.index x)
      rw [Bg.PathGeometry.dist_comm] at hv
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (C * Real.exp (-c * siteDist (g.index x) Y)) *
            ((siteDist (g.index x) Y : ℝ) * τ) := by gcongr
        _ = C * τ * ((siteDist (g.index x) Y : ℝ) *
            Real.exp (-c * siteDist (g.index x) Y)) := by ring
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (hm Y) (show 0 ≤ C * τ by positivity)
          convert this using 1
          ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (site_exp_sum (half_pos hc) (g.index x))
        (show 0 ≤ C * (2 / c) * τ by positivity)
      linarith

private theorem majorant_bound {g : Grid} {n : ℕ} {η τ : ℝ} (hη : 0 < η)
    (hτ : 0 < τ) (V : Config g.Y n) (hV : V ∈ chart τ) (x : g.X) :
    g.majorant η V x ≤ 4 * expMass η * τ := by
  calc
    _ ≤ ∑ e : Bond g.coarse, Real.exp (-η * bondDistance (g.index x) e) * τ := by
      unfold Grid.majorant
      gcongr with e
      exact (hV e).le
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact bond_exp_sum hη _

theorem CompactResidualMeans.proof : CompactResidualMeans.Stmt := by
  intro n _ φ hφ c C hc hC L hL D η hD hη
  let A := C * (2 / c) * expMass (c / 2)
  let B := 4 * expMass η
  have hA : 0 < A := by dsimp [A]; have := expMass_pos (half_pos hc); positivity
  have hB : 0 < B := by dsimp [B]; have := expMass_pos hη; positivity
  let F := 1 + 2 * A + D * (B + B ^ 2)
  have hF : 0 < F := by dsimp [F]; positivity
  let τ₀ := min (1 / 2) (1 / (8 * F))
  have hτ₀ : 0 < τ₀ := lt_min (by norm_num) (by positivity)
  have hτ₀' : τ₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨τ₀, hτ₀, hτ₀', ?_⟩
  intro τ σ hτ hτle hσ hσle g K hg hLg hP hs S hS V hV q hres Y
  have hτ1 : τ < 1 := hτle.trans_lt hτ₀'
  have hτF : F * τ ≤ 1 / 8 := by
    have h := hτle.trans (min_le_right (1 / 2) (1 / (8 * F)))
    rw [le_div_iff₀ (by positivity : 0 < 8 * F)] at h
    nlinarith
  have h'V : V ∈ chart (4 * τ) := fun e => (hV e).trans (by linarith)
  have hclose (x : g.X) : ‖(q x : Amb n) - (V (g.index x) : Amb n)‖ ≤ F * τ := by
    have hpred : ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ A * τ :=
      prediction_near hc hC hP hs V hτ hV x
    have hnorm := norm_normalized_sub_le (g.predict φ K V x) (V (g.index x) : Amb n)
      (by simp)
    change ‖g.T φ K V x - (V (g.index x) : Amb n)‖ ≤
      2 * ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ at hnorm
    have hmaj : g.majorant η V x ≤ B * τ := majorant_bound hη hτ V hV x
    have hmaj0 : 0 ≤ g.majorant η V x := by
      unfold Grid.majorant
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    have hcompare := hS V h'V x
    have hsmall : τ ^ 2 * g.majorant η V x + g.majorant η V x ^ 2 ≤
        (B + B ^ 2) * τ := by
      calc
        _ ≤ g.majorant η V x + (B * τ) ^ 2 := by
          have hh : τ ^ 2 * g.majorant η V x ≤ 1 * g.majorant η V x :=
            mul_le_mul_of_nonneg_right (by nlinarith) hmaj0
          rw [one_mul] at hh
          have hsquare : g.majorant η V x ^ 2 ≤ (B * τ) ^ 2 := by gcongr
          linarith
        _ ≤ _ := by
          have h := mul_nonneg (sq_nonneg B) (mul_nonneg hτ.le (sub_nonneg.mpr hτ1.le))
          nlinarith
    have hres' := hres x
    unfold residualChord at hres'
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (q x : Amb n) (S V x : Amb n) (V (g.index x) : Amb n)
    have htriangle' := norm_sub_le_norm_sub_add_norm_sub
      (S V x : Amb n) (g.T φ K V x) (V (g.index x) : Amb n)
    have hsc := mul_le_mul_of_nonneg_left hsmall hD.le
    dsimp [F]
    linarith
  have hmean : ‖g.mean φ q Y - (V Y : Amb n)‖ ≤ F * τ :=
    mean_sub_le hg (hLg ▸ hL) hφ q Y _ (fun x hx => by simpa only [hx] using hclose x)
  have hnorm := norm_sub_norm_le (V Y : Amb n) (g.mean φ q Y)
  rw [norm_sub_rev] at hnorm
  have hunit : ‖(V Y : Amb n)‖ = 1 := by simp
  linarith

end SigmaModel
