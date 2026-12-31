module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Obs.Classes.SquareTorus
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Locality of the prediction, P2:L1063–1068 and L1074

A row with exponential decay reads equal coarse data up to an exponential tail.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- Uniform exponential mass in graph distance on square tori. -/
theorem graph_exp_mass {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-a * siteDist x y) ≤ B := by
  refine ⟨DriftHighPrediction.latticeExpSum (a / 2),
    DriftHighPrediction.latticeExpSum_pos (half_pos ha), ?_⟩
  intro R _ x
  have h := Tools.sum_exp_graphDist_tail ha (SquareTorus.squarePeriods R) x 0
  simpa [SquareTorus.graphDist_eq, tsum_fintype] using h.2

/-- The tail of a decaying row applied to two bounded fields agreeing in a graph ball. -/
theorem local_row_difference {X E : Type*} [Fintype X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : X → ℝ) (a A B M r : ℝ) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hmass : ∑ y, Real.exp (-(a / 2) * d y) ≤ B)
    (k : X → ℝ) (hk : ∀ y, |k y| ≤ A * Real.exp (-a * d y))
    (v w : X → E) (hvw : ∀ y, ‖v y - w y‖ ≤ M)
    (heq : ∀ y, d y ≤ r → v y = w y) :
    ‖(∑ y, k y • v y) - ∑ y, k y • w y‖ ≤
      A * M * B * Real.exp (-(a / 2) * r) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ y, (A * M * Real.exp (-(a / 2) * r)) * Real.exp (-(a / 2) * d y) := by
      refine norm_sum_le_of_le _ fun y _ => ?_
      by_cases hy : d y ≤ r
      · simp [heq y hy]
        positivity
      · rw [norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ (A * Real.exp (-a * d y)) * M :=
            mul_le_mul (hk y) (hvw y) (norm_nonneg _) (by positivity)
          _ = (A * M) * Real.exp (-a * d y) := by ring
          _ ≤ _ := by
            rw [mul_assoc (A * M), ← Real.exp_add]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hM)
            rw [Real.exp_le_exp]
            nlinarith
    _ = (A * M * Real.exp (-(a / 2) * r)) * ∑ y, Real.exp (-(a / 2) * d y) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      calc
        _ ≤ (A * M * Real.exp (-(a / 2) * r)) * B :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = _ := by ring

/-- Radial normalization on a region of vectors of length at least three quarters. -/
theorem hat_sub_bound {n : ℕ} (u v : Amb n) (hu : 3 / 4 < ‖u‖)
    (hv : 3 / 4 < ‖v‖) : ‖hat u - hat v‖ ≤ 3 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv0 : 0 < ‖v‖ := by linarith
  have hid : hat u - hat v =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    simp [hat, smul_sub, sub_smul]
  have hcoef : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
    calc
      _ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by rw [abs_mul, abs_of_nonneg hv0.le]
      _ = _ := by
        rw [show (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = ‖u‖⁻¹ * (‖v‖ - ‖u‖) by
          field_simp]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hu0.le)]
  have hinv : ‖u‖⁻¹ ≤ 3 / 2 := by
    apply (inv_le_iff_one_le_mul₀ hu0).2
    linarith
  calc
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
      rw [hid]; exact norm_add_le _ _
    _ = ‖u‖⁻¹ * (‖u - v‖ + |‖v‖ - ‖u‖|) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hu0.le), hcoef, mul_add]
    _ ≤ 3 * ‖u - v‖ := by
      have h := abs_norm_sub_norm_le v u
      rw [norm_sub_rev] at h
      calc
        _ ≤ (3 / 2) * (‖u - v‖ + ‖u - v‖) := by
          gcongr
        _ = _ := by ring

/-- P2:L1074, the prediction comparison at identical positions. -/
theorem prediction_locality {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ),
      g.PredictionBound φ K c C → ∀ {n : ℕ} (V V' : Config g.Y n)
        (o : g.Y) (l : ℕ),
        (∀ Y, siteDist o Y ≤ l → V Y = V' Y) →
        ∀ x : g.X, 2 * siteDist o (g.index x) ≤ l →
          ‖g.predict φ K V x - g.predict φ K V' x‖ ≤ D * Real.exp (-(c / 4) * l) := by
  obtain ⟨B, hB, hmass⟩ := graph_exp_mass (half_pos hc)
  refine ⟨C * 2 * B, by positivity, ?_⟩
  intro g φ K hp n V V' o l hagree x hx
  have h := local_row_difference (fun Y : g.Y => (siteDist (g.index x) Y : ℝ))
    c C B 2 ((l : ℝ) / 2) hc.le hC.le (by norm_num)
    (hmass _ _) (g.P φ K x) (fun Y => by
      have h := hp x Y 0
      exact le_trans (le_add_of_nonneg_right (by positivity)) h)
    (fun Y => (V Y : Amb n)) (fun Y => (V' Y : Amb n))
    (fun Y => by
      have h1 : ‖(V Y : Amb n)‖ = 1 := by simp
      have h2 : ‖(V' Y : Amb n)‖ = 1 := by simp
      exact (norm_sub_le _ _).trans (by rw [h1, h2]; norm_num))
    (fun Y hY => by
      have ht := Bg.PathGeometry.dist_triangle o (g.index x) Y
      have hh : 2 * siteDist (g.index x) Y ≤ l := by
        exact_mod_cast (show 2 * (siteDist (g.index x) Y : ℝ) ≤ l by linarith)
      exact congrArg Subtype.val (hagree Y (by omega)))
  unfold Grid.predict
  convert h using 1
  ring

end SigmaModel.CompactMinimumComparison
