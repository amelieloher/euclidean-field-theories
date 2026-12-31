module

public import Phi44.Defs.P1.LatticeOps
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lattice points in a Euclidean ball of `ℝ⁴`

Background for `Phi44.Proofs.coefficientAnnulus` (paper line 2176). The number of sites `y ∈ ℤ⁴` with `|y| < r` lies between
`(π²/2)(r-1)⁴` and `(π²/2)(r+1)⁴` for `r ≥ 1`: the unit cubes `y + [-½, ½)⁴` are disjoint, have volume `1`, lie in the ball of
radius `r + 1` and cover the ball of radius `r - 1`; the volume of the unit ball of `ℝ⁴` is `π²/2`.
-/

open MeasureTheory

namespace Phi44.Proofs.Annulus

/-- The sites of `box n` in the open Euclidean ball of radius `r`. -/
public noncomputable def ballSites (n : ℕ) (r : ℝ) : Finset Site := (box n).filter fun y => siteNorm y < r

public lemma mem_ballSites {n : ℕ} {r : ℝ} {y : Site} : y ∈ ballSites n r ↔ y ∈ box n ∧ siteNorm y < r :=
  Finset.mem_filter

/-- A site as a point of `ℝ⁴`. -/
private noncomputable def pt (y : Site) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => (y i : ℝ)

/-- The half-open unit cube centred at a site. -/
private def cube (y : Site) : Set (EuclideanSpace ℝ (Fin 4)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ico ((y i : ℝ) - 1 / 2) ((y i : ℝ) + 1 / 2)

private lemma norm_pt (y : Site) : ‖pt y‖ = siteNorm y := by
  rw [EuclideanSpace.norm_eq, siteNorm]
  simp [pt, Real.norm_eq_abs, sq_abs]

private lemma mem_cube {y : Site} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ cube y ↔ ∀ i, (y i : ℝ) - 1 / 2 ≤ x i ∧ x i < (y i : ℝ) + 1 / 2 := by
  simp [cube, Set.mem_pi]

private lemma volume_cube (y : Site) : volume (cube y) = 1 := by
  rw [cube, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  norm_num

private lemma measurableSet_cube (y : Site) : MeasurableSet (cube y) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.volume_preserving_ofLp (Fin 4)).measurable

private lemma norm_sub_pt_le {y : Site} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ cube y) : ‖x - pt y‖ ≤ 1 := by
  rw [mem_cube] at hx
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  have h : ∀ i, ‖(x - pt y) i‖ ^ 2 ≤ 1 / 4 := fun i => by
    obtain ⟨h1, h2⟩ := hx i
    simp only [PiLp.sub_apply, pt, Real.norm_eq_abs, sq_abs]
    nlinarith
  calc ∑ i, ‖(x - pt y) i‖ ^ 2 ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = 1 := by norm_num

private lemma abs_le_siteNorm (y : Site) (i : Fin 4) : |(y i : ℝ)| ≤ siteNorm y :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => ((y k : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

/-- A site with `|y| < r ≤ n` lies in `box n`. -/
public lemma mem_box_of_siteNorm_lt {n : ℕ} {r : ℝ} (hrn : r ≤ n) {y : Site} (hy : siteNorm y < r) : y ∈ box n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h : |(y i : ℝ)| < n := (abs_le_siteNorm y i).trans_lt (hy.trans_le hrn)
  have h' : |y i| < (n : ℤ) := by exact_mod_cast h
  exact ⟨by linarith [neg_abs_le (y i)], by linarith [le_abs_self (y i)]⟩

private lemma cube_disjoint {y y' : Site} (h : y ≠ y') : Disjoint (cube y) (cube y') := by
  refine Set.disjoint_left.mpr fun x hx hx' => h ?_
  rw [mem_cube] at hx hx'
  funext i
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h3, h4⟩ := hx' i
  have a : (y i : ℝ) < y' i + 1 := by linarith
  have b : (y' i : ℝ) < y i + 1 := by linarith
  have a' : y i < y' i + 1 := by exact_mod_cast a
  have b' : y' i < y i + 1 := by exact_mod_cast b
  omega

private lemma volume_ball_E4 {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ) = ENNReal.ofReal (Real.pi ^ 2 / 2 * ρ ^ 4) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp), finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (by positivity)]
  norm_num [mul_comm]

/-- **Lattice points in a ball.** For `1 ≤ r ≤ n`, the number of sites with `|y| < r` lies between `(π²/2)(r-1)⁴` and
`(π²/2)(r+1)⁴`. -/
public theorem card_ballSites_bounds {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Real.pi ^ 2 / 2 * (r - 1) ^ 4 ≤ ((ballSites n r).card : ℝ) ∧
      ((ballSites n r).card : ℝ) ≤ Real.pi ^ 2 / 2 * (r + 1) ^ 4 := by
  have hsum : ∑ y ∈ ballSites n r, volume (cube y) = ((ballSites n r).card : ENNReal) := by
    simp [volume_cube]
  have hcard : ((ballSites n r).card : ENNReal) = ENNReal.ofReal ((ballSites n r).card : ℝ) := by
    simp
  constructor
  · have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (r - 1) ⊆ ⋃ y ∈ ballSites n r, cube y := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      let y : Site := fun i => ⌊x i + 1 / 2⌋
      have hxy : x ∈ cube y := by
        rw [mem_cube]
        intro i
        constructor
        · have := Int.floor_le (x i + 1 / 2); simp only [y]; linarith
        · have := Int.lt_floor_add_one (x i + 1 / 2); simp only [y]; linarith
      have hy : siteNorm y < r := by
        rw [← norm_pt]
        calc ‖pt y‖ ≤ ‖x‖ + ‖x - pt y‖ := by
                simpa using norm_sub_le x (x - pt y)
          _ < r - 1 + 1 := add_lt_add_of_lt_of_le hx (norm_sub_pt_le hxy)
          _ = r := by ring
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨mem_box_of_siteNorm_lt hrn hy, hy⟩) hxy
    have h := (measure_mono hsub).trans (measure_biUnion_finset_le (μ := volume) (ballSites n r) cube)
    rw [volume_ball_E4 (by linarith), hsum, hcard] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  · have hsub : (⋃ y ∈ ballSites n r, cube y) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (r + 1) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      have hy' : siteNorm y < r := (Finset.mem_filter.mp hy).2
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖x‖ ≤ ‖pt y‖ + ‖x - pt y‖ := by simpa using norm_add_le (pt y) (x - pt y)
        _ < r + 1 := by rw [norm_pt]; exact add_lt_add_of_lt_of_le hy' (norm_sub_pt_le hxy)
    have h := measure_mono (μ := volume) hsub
    rw [measure_biUnion_finset (fun y _ y' _ hne => cube_disjoint hne) (fun y _ => measurableSet_cube y),
      hsum, hcard, volume_ball_E4 (by linarith)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end Phi44.Proofs.Annulus
