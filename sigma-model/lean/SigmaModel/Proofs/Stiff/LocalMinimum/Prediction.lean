module

public import SigmaModel.Proofs.Compact.Force.Prediction
public import SigmaModel.Proofs.Compact.LocalCentres.MajorantGeometry
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# Weighted prediction bounds for ConditionalLocalMinimum
P2:L3112–3124. The signed predictor has a quadratic radial defect.
-/

public section

namespace SigmaModel.ConditionalLocalMinimum

open Compact CompactForce CompactLocalCentres
open scoped Matrix

noncomputable section

/-- The linear displacement and squared radial defect of a signed unit-mass combination
of unit vectors, relative to a unit vector. -/
theorem signed_spin_average {X : Type*} [Fintype X] {n : ℕ}
    (f : X → ℝ) (V : X → Sph n) (e : Sph n) (hf : ∑ y, f y = 1) :
    let p := ∑ y, f y • (V y : Amb n)
    let B := ∑ y, |f y| * ‖(V y : Amb n) - e‖
    ‖p - (e : Amb n)‖ ≤ B ∧
    |‖p‖ ^ 2 - 1| ≤ B ^ 2 + ∑ y, |f y| * ‖(V y : Amb n) - e‖ ^ 2 := by
  let p := ∑ y, f y • (V y : Amb n)
  let B := ∑ y, |f y| * ‖(V y : Amb n) - e‖
  change ‖p - (e : Amb n)‖ ≤ B ∧ _
  have he : p - (e : Amb n) = ∑ y, f y • ((V y : Amb n) - e) := by
    simp [p, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hf]
  have hlin : ‖p - (e : Amb n)‖ ≤ B := by
    rw [he]
    simpa [B, norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun y => f y • ((V y : Amb n) - e))
  refine ⟨hlin, ?_⟩
  have hrad : |2 * inner ℝ (p - (e : Amb n)) (e : Amb n)| ≤
      ∑ y, |f y| * ‖(V y : Amb n) - e‖ ^ 2 := by
    rw [he, sum_inner, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      show ‖(e : Amb n)‖ = 1 by simp, one_pow, inner_unit_sub]
    rw [show 2 * (f y * (-‖(V y : Amb n) - (e : Amb n)‖ ^ 2 / 2)) =
      f y * -(‖(V y : Amb n) - (e : Amb n)‖ ^ 2) by ring]
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖(V y : Amb n) - (e : Amb n)‖)]
  have hp : ‖p‖ ^ 2 - 1 = ‖p - (e : Amb n)‖ ^ 2 +
      2 * inner ℝ (p - (e : Amb n)) (e : Amb n) := by
    have h := norm_add_sq_real (p - (e : Amb n)) (e : Amb n)
    rw [sub_add_cancel, show ‖(e : Amb n)‖ = 1 by simp] at h
    linarith
  rw [hp]
  exact (abs_add_le _ _).trans (by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hlin 2) hrad)

theorem majorant_shift {g : Grid} {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (V : Config g.Y n) (x y : g.X) :
    g.majorant s V y ≤ Real.exp (s * siteDist (g.index x) (g.index y)) *
      g.majorant s V x := by
  unfold Grid.majorant
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h : (bondDistance (g.index x) e : ℝ) ≤
      siteDist (g.index x) (g.index y) + bondDistance (g.index y) e := by
    exact_mod_cast CompactMargins.bondDistance_triangle (g.index x) (g.index y) e
  nlinarith

private theorem prediction_weight {g : Grid} {φ : ℝ → ℝ}
    {K : Matrix g.X g.X ℝ} {a B : ℝ}
    (h : g.PredictionBound φ K a B) (y : g.X) (Y : g.Y) :
    |g.P φ K y Y| ≤ B * Real.exp (-a * siteDist (g.index y) Y) :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ (g.L : ℝ) *
    |g.P φ K (y + step g.fine g.fine 0) Y - g.P φ K y Y|)).trans (h y Y 0)

/-- Weighted first and second moments of the displacements from a coarse pole. -/
theorem weighted_prediction {a B s : ℝ} (hB : 0 < B) (hs : 0 < s) (has : 4 * s < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      (∀ y, ∑ Y, g.P φ K y Y = 1) → g.PredictionBound φ K a B →
      ∀ (n : ℕ) (V : Config g.Y n) (x y : g.X),
        let p := g.predict φ K V y
        let e := V (g.index x)
        let u := g.majorant s V x * Real.exp (2 * s * siteDist (g.index x) (g.index y))
        ‖g.T φ K V y - (e : Amb n)‖ ≤ C * u ∧ |‖p‖ - 1| ≤ C * u ^ 2 := by
  obtain ⟨M, hM, hsum⟩ := exp_siteDist_sum (a := a - 4 * s) (by linarith)
  let J := max 1 s⁻¹
  let C := 1 + 2 * B * M * J + (B * M * J) ^ 2 + B * M * J ^ 2
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g φ K hrow hP n V x y
  dsimp only
  let e := V (g.index x)
  let u := g.majorant s V x * Real.exp (2 * s * siteDist (g.index x) (g.index y))
  have hu : 0 ≤ u := mul_nonneg (majorant_nonneg g s V x) (Real.exp_nonneg _)
  have hch (Y : g.Y) : ‖(V Y : Amb n) - e‖ ≤
      J * u * Real.exp (2 * s * siteDist (g.index y) Y) := by
    let d : ℝ := siteDist (g.index x) Y
    have hd : d ≤ s⁻¹ * Real.exp (s * d) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hs]
      linarith [Real.add_one_le_exp (s * d)]
    have h := chord_le_weighted_majorant g hs.le V x Y
    refine h.trans ?_
    calc
      _ ≤ (J * Real.exp (s * d)) * Real.exp (s * d) * g.majorant s V x := by
        have h' : d ≤ J * Real.exp (s * d) := hd.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)) (majorant_nonneg g s V x)
      _ = J * g.majorant s V x * Real.exp (2 * s * d) := by
        rw [mul_assoc J, ← Real.exp_add]
        rw [show s * d + s * d = 2 * s * d by ring]
        ring
      _ ≤ _ := by
        dsimp only [u]
        rw [← mul_assoc J (g.majorant s V x), mul_assoc (J * g.majorant s V x),
          ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg hJ.le (majorant_nonneg g s V x))
        have ht : d ≤ (siteDist (g.index x) (g.index y) : ℝ) + siteDist (g.index y) Y :=
          by
            dsimp [d]
            exact_mod_cast siteDist_triangle (g.index x) (g.index y) Y
        nlinarith
  have hm (k : ℕ) (hk : k ≤ 2) :
      ∑ Y, |g.P φ K y Y| * ‖(V Y : Amb n) - e‖ ^ k ≤ B * M * (J * u) ^ k := by
    calc
      _ ≤ ∑ Y, B * (J * u) ^ k * Real.exp (-(a - 4 * s) * siteDist (g.index y) Y) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        have h := mul_le_mul (prediction_weight hP y Y)
          (pow_le_pow_left₀ (norm_nonneg _) (hch Y) k) (by positivity) (by positivity)
        refine h.trans ?_
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ)]
        rw [show B * Real.exp (-a * siteDist (g.index y) Y) *
            ((J * u) ^ k * Real.exp (2 * s * siteDist (g.index y) Y * k)) =
            B * (J * u) ^ k * Real.exp
              (-a * siteDist (g.index y) Y + 2 * s * siteDist (g.index y) Y * k) by
          rw [Real.exp_add]; ring]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
        have hd : 0 ≤ (siteDist (g.index y) Y : ℝ) := Nat.cast_nonneg _
        have hh := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * s * siteDist (g.index y) Y
          by positivity)
        linarith
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hsum g.coarse (g.index y)) (by positivity)).trans_eq
          (by ring)
  obtain ⟨hlin, hrad⟩ := signed_spin_average (g.P φ K y) V e (hrow y)
  let p := g.predict φ K V y
  change ‖p - (e : Amb n)‖ ≤ _ at hlin
  change |‖p‖ ^ 2 - 1| ≤ _ at hrad
  have hl : ‖p - (e : Amb n)‖ ≤ B * M * J * u := by
    have h := hm 1 (by decide)
    simp only [pow_one] at h
    exact hlin.trans (h.trans_eq (by ring))
  have hr : |‖p‖ - 1| ≤ |‖p‖ ^ 2 - 1| := by
    rw [show ‖p‖ ^ 2 - 1 = (‖p‖ - 1) * (‖p‖ + 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + 1)]
    simpa using
      mul_le_mul_of_nonneg_left (show 1 ≤ ‖p‖ + 1 by linarith [norm_nonneg p]) (abs_nonneg _)
  have hr' : |‖p‖ - 1| ≤ C * u ^ 2 := by
    refine hr.trans (hrad.trans ?_)
    have hsum1 := hm 1 (by decide)
    simp only [pow_one] at hsum1
    have hsum2 := hm 2 le_rfl
    calc
      _ ≤ (B * M * (J * u)) ^ 2 + B * M * (J * u) ^ 2 := by
        gcongr
      _ = ((B * M * J) ^ 2 + B * M * J ^ 2) * u ^ 2 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [C]
        nlinarith [show 0 ≤ 2 * B * M * J by positivity]
  refine ⟨?_, hr'⟩
  change ‖hat p - (e : Amb n)‖ ≤ C * u
  have hhat : ‖hat p - (e : Amb n)‖ ≤ 2 * ‖p - (e : Amb n)‖ := by
    by_cases hp : p = 0
    · simp [hp, hat]
    have hnorm : ‖hat p - p‖ = |1 - ‖p‖| := by
      rw [hat, show ‖p‖⁻¹ • p - p = (‖p‖⁻¹ - 1) • p by simp [sub_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (a := ‖p‖) (norm_nonneg p),
        ← abs_mul, abs_of_nonneg (a := ‖p‖) (norm_nonneg p), sub_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]
    calc
      _ ≤ ‖hat p - p‖ + ‖p - (e : Amb n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [hnorm, abs_sub_comm]
        have h := abs_norm_sub_norm_le p (e : Amb n)
        rw [show ‖(e : Amb n)‖ = 1 by simp] at h
        linarith
  refine hhat.trans ?_
  calc
    _ ≤ 2 * (B * M * J * u) := by gcongr
    _ = (2 * B * M * J) * u := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hu
      dsimp [C]
      nlinarith [sq_nonneg (B * M * J), show 0 ≤ B * M * J ^ 2 by positivity]

end

end SigmaModel.ConditionalLocalMinimum

