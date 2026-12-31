module

public import SigmaModel.Proofs.Drift.OneStep.SchurFamily
public import SigmaModel.Proofs.Drift.OneStep.CoordinateComparison
public import SigmaModel.Proofs.Drift.OneStep.SchurLineTransfer
import SigmaModel.Proofs.Drift.OneStep.ScalarDirection
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Uniform first scalar derivative comparison

L2418–L2420. The change of a scalar Schur derivative at a
fixed direction is estimated by the mixed second derivative
along the segment between the two base kernels.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard DriftMapRegularity

/-- A finite Schur derivative on a bounded scalar base segment changes
by the product of the two direction budgets. -/
theorem square_schur_first_change (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ M : ℝ, 0 < M ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (k : Lattice → ℝ)
        (K : J → Lattice → ℝ) (B : J → ℝ), (∀ j, 0 ≤ B j) →
        Summable (fun x => |k x| * Real.exp (h * latticeSize x)) →
        (∀ j, Summable (fun x => |K j x| * Real.exp (h * latticeSize x))) →
        (∀ j, (∑' x, K j x) = 0) →
        (∀ j x, K j (quarterTurn x) = K j x ∧ K j (swapAxes x) = K j x) →
        (∀ j, driftAffine (K j) = 0) →
        (∀ j, driftStripNorm (K j) h ≤ ENNReal.ofReal (B j)) →
        ∀ (x y v : J → ℝ) (a b : ℝ), 0 < a → 0 < b →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, IsDriftScalar F h 0
            (scalarFamily k K (x + t • (y-x)))) →
          (∑ j, B j * |y j - x j|) ≤ a → (∑ j, B j * |v j|) ≤ b →
          ∀ s (i j : Site (s+3) (s+3)),
            let f (u : J → ℝ) := squareSchur φ L s (scalarFamily k K u) i j
            |deriv (fun t : ℝ => f (y+t • v)) 0 - deriv (fun t : ℝ => f (x+t • v)) 0| ≤
              M * Real.exp (-c * (squarePeriods s).dist i j) * a * b := by
  obtain ⟨c, h₁, hc, hh₁, line⟩ := square_schur_line_bounds φ hφ F
  obtain ⟨a₀, h₂, _, hh₂, schur⟩ := hSchur φ hφ F
  obtain ⟨Ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨c, min h₁ h₂, hc, lt_min hh₁ hh₂, fun h hh hr => ?_⟩
  obtain ⟨ε, hε, L₁, line⟩ := line h hh (hr.trans (min_le_left _ _))
  obtain ⟨εS, _, hεS, _, L₂, schur⟩ := schur h hh (hr.trans (min_le_right _ _))
  refine ⟨max Lg (max L₁ L₂), fun L _ hL => ?_⟩
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max L₁ L₂)).trans hL
  obtain ⟨M, hM, line⟩ := line L ((le_max_left _ _).trans hL')
  have hSch := (schur L ((le_max_right _ _).trans hL')).1
  refine ⟨2*M, by positivity, ?_⟩
  intro J _ _ k K B hB hk hK hz hSym haff hN x y v a b ha hb hbase hx hv s i j f
  let P := Periods.square (L * (s+3)) (L * (s+3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  have hPV : P.IsCoarse (ordinaryGrid φ L) V := ObsFold.square_coarse φ L (s+3)
  let base (t : ℝ) := x + t • (y-x)
  have hplain {q : Lattice → ℝ}
      (hq : Summable (fun x => |q x| * Real.exp (h * latticeSize x))) :
      Summable (fun x => |q x|) :=
    hq.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hSmooth (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 f (base t) := by
    have ht' : IsDriftScalar F h εS (scalarFamily k K (base t)) :=
      scalar_radius_mono hεS.le (hbase t ht)
    obtain ⟨C, hC, _, _, _, _, _, _⟩ := hSch _ ht'
    obtain ⟨hU, _, _⟩ := covariance_fold hg
      (by simpa only [Real.norm_eq_abs] using hplain ht'.1) hC P V hPV
    exact square_schur_family_smooth s k K (hplain hk) (fun j => hplain (hK j))
      (base t) i j 2 hU
  let R := M * Real.exp (-c * V.dist i j)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hShort (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : J → ℝ) :
      ∃ e : ℝ, 0 < e ∧
        |iteratedDeriv 2 (fun z : ℝ => f (base t + z • (e • w))) 0| ≤
          R * (e * ∑ l, B l * |w l|)^2 := by
    let k₀ := scalarFamily k K (base t)
    let W := ∑ l, w l • K l
    obtain ⟨hW, hWz, hWS, hWA, hWN⟩ := scalar_linear_direction hh K w B hB hK hz hSym haff hN
    obtain ⟨e, he, hE⟩ := scalar_direction_radius hh hε (hbase t ht) hW hWz hWS hWA
    have hA : IsDriftScalar F h ε (k₀ + e • W) := (hE e (by rw [abs_of_pos he])).1
    obtain ⟨r, hr, hLine⟩ := line k₀ (k₀ + e • W)
      (scalar_rate_mono (by linarith) hε.le (hbase t ht)) (scalar_rate_mono (by linarith) le_rfl hA)
      (hbase t ht).1 hA.1
    refine ⟨e, he, ?_⟩
    have hEq (z : ℝ) : f (base t + z • (e • w)) =
        squareSchur φ L s (scalarMix k₀ (k₀ + e • W) z) i j := by
      have hF : scalarFamily k K (base t + z • (e • w)) = scalarMix k₀ (k₀ + e • W) z := by
        rw [smul_smul, scalarFamily_line]
        funext a
        simp only [k₀, W, scalarMix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [f, hF]
    have hBound := (hLine s 0 ⟨by linarith, by linarith⟩).2 2 (by decide) (by decide) i j
    rw [← funext hEq] at hBound
    refine hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2) hR)
    rw [show k₀ + e • W - k₀ = e • W by abel]
    change driftStripNorm W h ≤ ENNReal.ofReal (∑ l, B l * |w l|) at hWN
    have hN' := (stripNorm_smul_le W e).trans (mul_le_mul_of_nonneg_left hWN zero_le)
    rw [abs_of_pos he, ← ENNReal.ofReal_mul he.le] at hN'
    have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN'
    rwa [ENNReal.toReal_ofReal (mul_nonneg he.le
      (Finset.sum_nonneg fun l _ => mul_nonneg (hB l) (abs_nonneg _)))] at hf
  have h := coordinate_first_jet_bounds B hB f x y v hR ha hb hx hv hSmooth hShort
  exact h.trans_eq (by dsimp [R]; ring)

end SigmaModel.DriftMapOneStepBounds
