module

public import SigmaModel.Statements.Drift.Coefficients
public import SigmaModel.Proofs.Bg.Lattice.Green.Diagonal
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyAsymptotics
public import SigmaModel.Proofs.Drift.Circle.Subtraction
public import SigmaModel.Proofs.Drift.ColourVariance.QuadraticVariance
public import SigmaModel.Proofs.Drift.ColourVariance.WickDecomposition
public import SigmaModel.Proofs.Drift.MicroscopicMoments.Colour
public import SigmaModel.Proofs.Drift.QuarticColour.Proof
import Mathlib.Tactic.LinearCombination

/-!
# Microscopic slopes, L2612–L2625

The period subtraction removes the area terms. In the additive second coefficient,
the remaining Green terms reduce to a bounded squared difference of diagonals
and inverse-area corrections.
-/

public section

namespace SigmaModel

private theorem slopes_abs_subtraction {x y K : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    |4 * x - y| ≤ 5 * K := by
  calc
    _ ≤ |4 * x| + |y| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (4 * x) (-y)
    _ = 4 * |x| + |y| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ _ := by linarith

private theorem slopes_log_subtraction {x y area c l K : ℝ}
    (hx : |x - area - c * l| ≤ K)
    (hy : |y - 4 * area - c * (l + Real.log 2)| ≤ K) :
    |4 * x - y - 3 * c * l| ≤ 5 * K + |c * Real.log 2| := by
  have h :
      4 * x - y - 3 * c * l =
        (4 * (x - area - c * l) - (y - 4 * area - c * (l + Real.log 2))) -
          c * Real.log 2 := by ring
  rw [h, sub_eq_add_neg _ (c * Real.log 2)]
  exact (abs_add_le ..).trans (add_le_add (slopes_abs_subtraction hx hy) (abs_neg _).le)

private theorem slopes_log_double (s : ℕ) [NeZero s] :
    Real.log ((2 * s : ℕ) : ℝ) = Real.log s + Real.log 2 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  push_cast
  rw [Real.log_mul (by norm_num) hs, add_comm]

private theorem slopes_energy_subtraction :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s →
      |4 * (s : ℝ) ^ 2 * driftGreenEnergySq s -
        ((2 * s : ℕ) : ℝ) ^ 2 * driftGreenEnergySq (2 * s) +
        3 * (2 / Real.pi ^ 2) * Real.log s| ≤ K := by
  obtain ⟨_, _, K, hK, hb⟩ := Bg.GreenEnergyAsymptotics.proof
  let J := ∑' x : Bg.Lattice, Bg.greenEnergy id Bg.planeGreen x ^ 2
  let c : ℝ := 2 / Real.pi ^ 2
  have hside (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
      |(s : ℝ) ^ 2 * driftGreenEnergySq s - (s : ℝ) ^ 2 * J + c * Real.log s| ≤ K := by
    have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
    have hh : |driftGreenEnergySq s - J + 2 * Real.log s / (Real.pi ^ 2 * (s : ℝ) ^ 2)|
        ≤ K / (s : ℝ) ^ 2 := (hb s hs).2
    calc
      _ = |(s : ℝ) ^ 2 *
          (driftGreenEnergySq s - J + 2 * Real.log s / (Real.pi ^ 2 * (s : ℝ) ^ 2))| := by
        congr 1
        dsimp [c]
        field_simp
      _ ≤ (s : ℝ) ^ 2 * (K / (s : ℝ) ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (s : ℝ))]
        exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = K := by field_simp
  refine ⟨5 * K + |c * Real.log 2|, by positivity, fun s _ _ hs => ?_⟩
  have h₁ := hside s hs
  have h₂ := hside (2 * s) (by omega)
  have hdbl : ((2 * s : ℕ) : ℝ) ^ 2 = 4 * (s : ℝ) ^ 2 := by push_cast; ring
  rw [hdbl, slopes_log_double] at h₂
  rw [show 4 * (s : ℝ) ^ 2 * J = 4 * ((s : ℝ) ^ 2 * J) by ring] at h₂
  convert slopes_log_subtraction (c := -c) (by simpa only [neg_mul, sub_neg_eq_add] using h₁)
    (by simpa only [neg_mul, sub_neg_eq_add] using h₂) using 1
  · congr 1
    rw [hdbl]
    dsimp [c]
    ring
  · rw [neg_mul, abs_neg]

private theorem slopes_weighted_diagonal {t G K : ℝ} (ht : 1 ≤ t)
    (hG : |G - Real.log t / (2 * Real.pi)| ≤ K) :
    |(t ^ 2)⁻¹ * G| ≤ K + 1 / (2 * Real.pi) := by
  let u := (t ^ 2)⁻¹
  have hu : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ t ^ 2)
  have ht₀ : 0 < t := by linarith
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hlog : u * Real.log t ≤ 1 := calc
    _ ≤ u * t ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos ht₀).trans (by nlinarith [sq_nonneg (t - 1)])) hu
    _ = 1 := inv_mul_cancel₀ (by positivity)
  have herr : |u * (G - Real.log t / (2 * Real.pi))| ≤ K := by
    rw [abs_mul, abs_of_nonneg hu]
    simpa only [one_mul] using mul_le_mul hu₁ hG (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  calc
    _ = |u * (G - Real.log t / (2 * Real.pi)) + (u * Real.log t) / (2 * Real.pi)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add herr (by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hu (Real.log_nonneg ht)) hp)]
      exact div_le_div_of_nonneg_right hlog hp))

private theorem slopes_area_scalar (s : ℕ) [NeZero s] :
    (s : ℝ) ^ 2 * driftEdgeVariance s ^ 2 / 4 =
      (s : ℝ) ^ 2 / 16 - 1 / 8 + ((s : ℝ) ^ 2)⁻¹ / 16 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold driftEdgeVariance
  field_simp
  ring

private theorem slopes_second_exact (d u g g' j f b : ℝ) (hd : d ≠ 0) :
    let x := 4 * g - g'
    let y := 4 * u * g - (u / 4) * g'
    let A := -(3 * d / 8) + (15 * d / 64) * u - d * (d - 1) / 2 * x
    let B := d * b + d * (d - 1) *
      (j / 16 - (d - 1) / 4 * (4 * g ^ 2 - g' ^ 2) - (x - y) / 8 + (d - 2) / 4 * f)
    driftSecondCoefficient (3 * d / 2) A B =
      d * b + d * (d - 1) / 16 * j + d * (d - 1) ^ 2 / 3 * (g - g') ^ 2 +
        d * (d - 1) / 8 * y + d * (d - 1) * (d - 2) / 4 * f + 3 * d / 64 +
        d / 3 * ((15 / 64) ^ 2 * u ^ 2 - 45 / 256 * u) -
        (5 * d * (d - 1) / 64) * (u * x) := by
  dsimp [driftSecondCoefficient]
  field_simp
  ring

private theorem slopes_diagonal_subtraction :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s] [NeZero (2 * s)], 3 ≤ s →
      let g := Bg.torusGreen (0 : Site s s)
      let g' := Bg.torusGreen (0 : Site (2 * s) (2 * s))
      let u := ((s : ℝ) ^ 2)⁻¹
      let x := 4 * g - g'
      |x - 3 * (1 / (2 * Real.pi)) * Real.log s| ≤ C ∧
        (g - g') ^ 2 ≤ C ∧ |u * x| ≤ C ∧ |4 * u * g - (u / 4) * g'| ≤ C ∧
        |4 * driftGreenMeanSq s - driftGreenMeanSq (2 * s)| ≤ C := by
  obtain ⟨K, hK, hb, _⟩ := Bg.TorusGreenDiagonal.proof
  let c : ℝ := 1 / (2 * Real.pi)
  let D := |c * Real.log 2|
  let W := K + c
  have hD : 0 ≤ D := abs_nonneg _
  have hW : 0 ≤ W := by dsimp [W, c]; positivity
  refine ⟨10 * K + D + (2 * K + D) ^ 2 + 13 * W, by positivity, fun s _ _ hs => ?_⟩
  intro g g' u x
  have hs' : 3 ≤ 2 * s := by omega
  have ht : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have ht' : 1 ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * s by omega)
  have hg : |g - c * Real.log s| ≤ K := by
    simpa only [g, c, one_div_mul_eq_div] using (hb s hs).1
  have hg' : |g' - c * Real.log (2 * s : ℕ)| ≤ K := by
    simpa only [g', c, one_div_mul_eq_div] using (hb (2 * s) hs').1
  have hx : |x - 3 * c * Real.log s| ≤ 5 * K + D := by
    apply slopes_log_subtraction (area := 0)
    · simpa only [sub_zero] using hg
    · rw [← slopes_log_double s]
      simpa only [mul_zero, sub_zero] using hg'
  have hdiff : |g - g'| ≤ 2 * K + D := by
    have he : g - g' = ((g - c * Real.log s) - (g' - c * Real.log (2 * s : ℕ))) -
        c * Real.log 2 := by rw [slopes_log_double]; ring
    rw [he]
    have h := abs_sub (g - c * Real.log s) (g' - c * Real.log (2 * s : ℕ))
    exact (abs_sub ..).trans (by dsimp [D]; linarith)
  have hsq : (g - g') ^ 2 ≤ (2 * K + D) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hw := slopes_weighted_diagonal ht (hb s hs).1
  have hw' := slopes_weighted_diagonal ht' (hb (2 * s) hs').1
  have hu' : (((2 * s : ℕ) : ℝ) ^ 2)⁻¹ = u / 4 := by
    have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
    dsimp [u]
    push_cast
    field_simp
    ring
  rw [hu'] at hw'
  have hux : |u * x| ≤ 8 * W := by
    have he : u * x = 4 * (u * g - (u / 4) * g') := by dsimp [x]; ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    change |u * g| ≤ W at hw
    change |(u / 4) * g'| ≤ W at hw'
    linarith [abs_sub (u * g) ((u / 4) * g')]
  have hy : |4 * u * g - (u / 4) * g'| ≤ 5 * W := by
    rw [mul_assoc]
    exact slopes_abs_subtraction hw hw'
  have hF (t : ℕ) [NeZero t] (ht : 3 ≤ t) : |driftGreenMeanSq t| ≤ K := by
    rw [abs_of_nonneg (by unfold driftGreenMeanSq; positivity)]
    exact (hb t ht).2
  have hFd := slopes_abs_subtraction (hF s hs) (hF (2 * s) hs')
  exact ⟨hx.trans (by nlinarith [sq_nonneg (2 * K + D)]), hsq.trans (by linarith),
    hux.trans (by nlinarith [sq_nonneg (2 * K + D)]),
    hy.trans (by nlinarith [sq_nonneg (2 * K + D)]),
    hFd.trans (by nlinarith [sq_nonneg (2 * K + D)])⟩

private theorem slopes_abs_add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le ..).trans (add_le_add ha hb)

private theorem slopes_abs_mul_bound (a : ℝ) {b B : ℝ} (hb : |b| ≤ B) :
    |a * b| ≤ |a| * B := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem DriftMicroscopicSlopes.proof : DriftMicroscopicSlopes.Stmt := by
  have hColour := DriftColour.proof_of DriftWickDecomposition.proof
    DriftQuadraticVariance.proof DriftQuarticColour.proof
  obtain ⟨K, hK, hGreen⟩ := slopes_diagonal_subtraction
  obtain ⟨J, hJ, hEnergy⟩ := slopes_energy_subtraction
  obtain ⟨M, hM, hCircleBound⟩ := DriftCircleSubtraction.proof
  intro d hd
  let D : ℝ := d
  have hD : D ≠ 0 := by
    change (d : ℝ) ≠ 0
    exact_mod_cast (show d ≠ 0 by omega)
  let K₁ := |-(3 * D / 8)| + |15 * D / 64| * 1 + |-(D * (D - 1) / 2)| * K
  let K₂ := |D| * M + |D * (D - 1) / 16| * J + |D * (D - 1) ^ 2 / 3| * K +
    |D * (D - 1) / 8| * K + |D * (D - 1) * (D - 2) / 4| * K + |3 * D / 64| +
    |D / 3| * 1 + |-(5 * D * (D - 1) / 64)| * K
  refine ⟨K₁ + K₂ + 1, by dsimp [K₁, K₂]; positivity, fun s _ _ hs => ?_⟩
  intro d₀ a₀ A B
  have hs' : 3 ≤ 2 * s := by omega
  let g := Bg.torusGreen (0 : Site s s)
  let g' := Bg.torusGreen (0 : Site (2 * s) (2 * s))
  let u := ((s : ℝ) ^ 2)⁻¹
  let x := 4 * g - g'
  let y := 4 * u * g - (u / 4) * g'
  let j := 4 * (s : ℝ) ^ 2 * driftGreenEnergySq s -
    ((2 * s : ℕ) : ℝ) ^ 2 * driftGreenEnergySq (2 * s)
  let f := 4 * driftGreenMeanSq s - driftGreenMeanSq (2 * s)
  let b := 4 * driftMicroB 1 s - driftMicroB 1 (2 * s)
  have hv' : ((2 * s : ℕ) : ℝ) ^ 2 = 4 * (s : ℝ) ^ 2 := by push_cast; ring
  have hu' : (((2 * s : ℕ) : ℝ) ^ 2)⁻¹ = u / 4 := by
    rw [hv', mul_inv]
    dsimp [u]
    ring
  have hu : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := by
    have ht : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    exact inv_le_one_of_one_le₀ (by nlinarith : 1 ≤ (s : ℝ) ^ 2)
  have hAbsU : |u| ≤ 1 := by rwa [abs_of_nonneg hu]
  obtain ⟨hx, hgg, hux, hy, hf⟩ := hGreen s hs
  have hgg' : |(g - g') ^ 2| ≤ K := by rwa [abs_of_nonneg (sq_nonneg _)]
  have hj : |j + 3 * (2 / Real.pi ^ 2) * Real.log s| ≤ J := hEnergy s hs
  have hb : |b| ≤ M := hCircleBound s hs
  have hA : A = -(3 * D / 8) + (15 * D / 64) * u - D * (D - 1) / 2 * x := by
    have h₁ := (DriftMicroscopicMoments.proof d s (by omega) hs).1
    have h₂ := (DriftMicroscopicMoments.proof d (2 * s) (by omega) hs').1
    change 4 * driftMicroA d s - driftMicroA d (2 * s) = _
    rw [h₁, h₂]
    calc
      _ = 4 * (D * ((s : ℝ) ^ 2 * driftEdgeVariance s ^ 2 / 4) - D * (D - 1) * g / 2) -
          (D * (((2 * s : ℕ) : ℝ) ^ 2 * driftEdgeVariance (2 * s) ^ 2 / 4) -
            D * (D - 1) * g' / 2) := by dsimp [D, g, g']; ring
      _ = _ := by
        rw [slopes_area_scalar, slopes_area_scalar, hu', hv']
        dsimp [x, u, D]
        ring
  have hB : B = D * b + D * (D - 1) *
      (j / 16 - (D - 1) / 4 * (4 * g ^ 2 - g' ^ 2) - (x - y) / 8 + (D - 2) / 4 * f) := by
    have h₁ := hColour d s hd hs
    have h₂ := hColour d (2 * s) hd hs'
    dsimp only at h₁ h₂
    simp only [driftEdgeVariance, hu'] at h₁ h₂
    change 4 * driftMicroB d s - driftMicroB d (2 * s) = _
    dsimp only [u] at h₁ h₂
    dsimp only [D, b, j, x, y, g, g', f, u]
    linear_combination 4 * h₁ - h₂
  have hFirst : |A + d₀ * a₀ * Real.log s| ≤ K₁ := by
    rw [hA]
    have he : -(3 * D / 8) + (15 * D / 64) * u - D * (D - 1) / 2 * x +
        d₀ * a₀ * Real.log s =
        -(3 * D / 8) + (15 * D / 64) * u +
          (-(D * (D - 1) / 2)) * (x - 3 * (1 / (2 * Real.pi)) * Real.log s) := by
      dsimp [D, d₀, a₀]
      ring
    rw [he]
    exact slopes_abs_add_bound
      (slopes_abs_add_bound le_rfl (slopes_abs_mul_bound _ hAbsU))
      (slopes_abs_mul_bound _ hx)
  have hr : |((15 / 64 : ℝ) ^ 2 * u ^ 2 - 45 / 256 * u)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hu, hu₁, sq_nonneg u, mul_nonneg hu (sub_nonneg.mpr hu₁)]
  have hSecond :
      |driftSecondCoefficient d₀ A B + d₀ * (a₀ / (2 * Real.pi)) * Real.log s| ≤ K₂ := by
    rw [hA, hB]
    change |driftSecondCoefficient (3 * D / 2) _ _ + _| ≤ _
    rw [slopes_second_exact D u g g' j f b hD]
    have he : d₀ * (a₀ / (2 * Real.pi)) * Real.log s =
        (D * (D - 1) / 16) * (3 * (2 / Real.pi ^ 2) * Real.log s) := by
      dsimp [D, d₀, a₀]
      have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    rw [he]
    calc
      _ = |D * b + D * (D - 1) / 16 * (j + 3 * (2 / Real.pi ^ 2) * Real.log s) +
          D * (D - 1) ^ 2 / 3 * (g - g') ^ 2 + D * (D - 1) / 8 * y +
          D * (D - 1) * (D - 2) / 4 * f + 3 * D / 64 +
          D / 3 * ((15 / 64) ^ 2 * u ^ 2 - 45 / 256 * u) +
          (-(5 * D * (D - 1) / 64)) * (u * x)| := by
        congr 1
        ring
      _ ≤ K₂ := by
        apply slopes_abs_add_bound _ (slopes_abs_mul_bound _ hux)
        apply slopes_abs_add_bound _ (slopes_abs_mul_bound _ hr)
        apply slopes_abs_add_bound _ le_rfl
        apply slopes_abs_add_bound _ (slopes_abs_mul_bound _ hf)
        apply slopes_abs_add_bound _ (slopes_abs_mul_bound _ hy)
        apply slopes_abs_add_bound _ (slopes_abs_mul_bound _ hgg')
        exact slopes_abs_add_bound (slopes_abs_mul_bound _ hb) (slopes_abs_mul_bound _ hj)
  linarith [hFirst, hSecond]

end SigmaModel
