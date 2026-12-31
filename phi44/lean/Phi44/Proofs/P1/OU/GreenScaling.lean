module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.Foundations.Fnd.Walk.Green

/-!
# Lattice Green function on the rescaled cells

The lattice Green asymptotic (paper line 794) gives a pointwise upper bound by
the continuum inverse-square kernel after rescaling, as used for the uniform
second-moment bound of Theorem D (paper lines 4934–4941).
-/

namespace Phi44.Proofs

private theorem ou_siteNorm_sq (x : Site) : siteNorm x ^ 2 = ∑ k, (x k : ℝ) ^ 2 := by
  unfold siteNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (x k : ℝ))

private theorem ou_one_le_siteNorm_sq {x : Site} (hx : x ≠ 0) : 1 ≤ siteNorm x ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  have ha : (1 : ℤ) ≤ |x i| := by
    have := abs_pos.mpr hi'
    omega
  have hr : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast ha
  rw [ou_siteNorm_sq]
  exact ((show (1 : ℝ) ≤ (x i : ℝ) ^ 2 by
    rw [← sq_abs]
    nlinarith only [hr, sq_nonneg (|(x i : ℝ)| - 1)])).trans
    (Finset.single_le_sum (f := fun k => (x k : ℝ) ^ 2)
      (fun k _ => sq_nonneg (x k : ℝ)) (Finset.mem_univ _))

private theorem ou_green_decay :
    ∃ B > (0 : ℝ), ∀ x : Site, |latticeGreen x| ≤ B / (1 + siteNorm x ^ 2) := by
  obtain ⟨C, hC⟩ := latticeGreenAsymptotics
  let A := (4 * Real.pi ^ 2)⁻¹ + |C|
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2 * A + |latticeGreen 0| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    have hz : siteNorm (0 : Site) ^ 2 = 0 := by simp [ou_siteNorm_sq]
    rw [hz, add_zero, div_one]
    linarith only [hA]
  · have hs := ou_one_le_siteNorm_sq hx
    have hp : 0 < siteNorm x ^ 2 := by linarith only [hs]
    have hmain : (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹ =
        (4 * Real.pi ^ 2)⁻¹ / siteNorm x ^ 2 := by rw [mul_inv, div_eq_mul_inv]
    have herr : C / siteNorm x ^ 4 ≤ |C| / siteNorm x ^ 2 := by
      have hpow : siteNorm x ^ 2 ≤ siteNorm x ^ 4 := by nlinarith only [hs, sq_nonneg (siteNorm x ^ 2 - 1)]
      exact (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hp hpow)
    calc
      _ ≤ |latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹| +
            |(4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹| := by
          have h := abs_add_le (latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹)
            (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹
          rw [sub_add_cancel] at h
          exact h
      _ ≤ A / siteNorm x ^ 2 := by
        simp only [A, add_div]
        rw [abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹),
          add_comm |latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹|]
        exact add_le_add (le_of_eq hmain) ((hC x hx).trans herr)
      _ ≤ (2 * A + |latticeGreen 0| + 1) / (1 + siteNorm x ^ 2) := by
        calc
          _ ≤ (2 * A) / (1 + siteNorm x ^ 2) := by
            apply (div_le_div_iff₀ hp (by positivity)).mpr
            nlinarith only [mul_nonneg hA (sub_nonneg.mpr hs)]
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [abs_nonneg (latticeGreen 0)]) (by positivity)

private theorem ou_cell_dist_sq (R : ℝ) (u v : Space) :
    R ^ 2 * ‖v - u‖ ^ 2 ≤ 8 * (1 + siteNorm (floorSite R v - floorSite R u) ^ 2) := by
  have hb (i : Fin 4) :
      (R * (v i - u i)) ^ 2 ≤ 2 * (((floorSite R v - floorSite R u) i : ℤ) : ℝ) ^ 2 + 2 := by
    let d := (((floorSite R v - floorSite R u) i : ℤ) : ℝ)
    let e := R * (v i - u i) - d
    have hd : d = (⌊R * v i⌋ : ℝ) - (⌊R * u i⌋ : ℝ) := by
      simp only [d, floorSite, Pi.sub_apply, Int.cast_sub]
    have hEv := Int.floor_le (R * v i)
    have hEu := Int.floor_le (R * u i)
    have huv := Int.lt_floor_add_one (R * v i)
    have huu := Int.lt_floor_add_one (R * u i)
    have he : |e| ≤ 1 := abs_le.mpr ⟨by dsimp only [e]; rw [hd]; linarith,
      by dsimp only [e]; rw [hd]; linarith⟩
    have he' : e ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [he, abs_nonneg e]
    change (R * (v i - u i)) ^ 2 ≤ 2 * d ^ 2 + 2
    have hde : R * (v i - u i) = d + e := by dsimp only [e]; ring
    rw [hde]
    nlinarith only [he', sq_nonneg (d - e)]
  rw [EuclideanSpace.real_norm_sq_eq, ou_siteNorm_sq, Finset.mul_sum]
  have hsum : ∑ i : Fin 4, (R ^ 2 * (v - u) i ^ 2) ≤
      ∑ i : Fin 4, (2 * (((floorSite R v - floorSite R u) i : ℤ) : ℝ) ^ 2 + 2) :=
    Finset.sum_le_sum fun i _ => by
      rw [PiLp.sub_apply, ← mul_pow]
      exact hb i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hs : 0 ≤ ∑ i : Fin 4, (((floorSite R v - floorSite R u) i : ℤ) : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Finset.mul_sum]
  simp only [PiLp.sub_apply, Pi.sub_apply, Int.cast_sub] at hsum hs ⊢
  norm_num only [Nat.cast_ofNat] at hsum
  linarith only [hsum, hs]

/-- At distinct continuum points the rescaled lattice Green function, evaluated
at the corresponding cell indices, is dominated by the inverse-square kernel. -/
public theorem ou_rescaled_green_le :
    ∃ B > (0 : ℝ), ∀ (R : ℝ) (u v : Space), u ≠ v →
      R ^ 2 * |latticeGreen (floorSite R v - floorSite R u)| ≤ B / ‖v - u‖ ^ 2 := by
  obtain ⟨B, hB, h⟩ := ou_green_decay
  refine ⟨8 * B, by positivity, fun R u v huv => ?_⟩
  have hp : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  calc
    _ ≤ R ^ 2 * (B / (1 + siteNorm (floorSite R v - floorSite R u) ^ 2)) :=
      mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
    _ = (R ^ 2 * B) / (1 + siteNorm (floorSite R v - floorSite R u) ^ 2) := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      have hb := mul_le_mul_of_nonneg_right (ou_cell_dist_sq R u v) hB.le
      linarith only [show R ^ 2 * B * ‖v - u‖ ^ 2 ≤
        8 * B * (1 + siteNorm (floorSite R v - floorSite R u) ^ 2) by
          convert hb using 1 <;> ring]

end Phi44.Proofs
