module

public import SigmaModel.Proofs.Drift.OneStep.SchurDirectionLimits
public import SigmaModel.Proofs.Drift.OneStep.SharpSchurPath
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Drift.OneStep.ScalarCorrectionRow

/-!
# The sharp first scalar directional coefficient

L2387–2390 and L2412. The first derivative of the Schur kernel
has zero affine coefficient and the diagonal factor one quarter.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard

theorem sharp_first_direction (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ k v : Lattice → ℝ, IsDriftScalar F h 0 k →
        Summable (fun x => |v x| * Real.exp (h * latticeSize x)) →
        (∑' x, v x) = 0 →
        (∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x) →
        driftAffine v = 0 →
        ∃ D : Lattice → ℝ,
          (∀ x, Tendsto (fun s => squareSchurDirection φ L s k v 1
            ((squarePeriods s).proj x)) atTop (𝓝 (D x))) ∧
          Summable (fun x => |D x| * Real.exp (h * latticeSize x)) ∧
          (∀ x, D (-x) = D x) ∧ driftAffine D = 0 ∧
          driftStripNorm D h ≤ ENNReal.ofReal (1/4) * driftStripNorm v h := by
  obtain ⟨c, hD₀, hc, hhD, direction⟩ := schur_direction_limits hSchur φ hφ F
  obtain ⟨a, hS, ha, hhS, schur⟩ := hSchur φ hφ F
  obtain ⟨Ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨min (min (c/4) (a/8)) (min hD₀ hS), lt_min (lt_min (by positivity) (by positivity))
    (lt_min hhD hhS), fun h hh hr => ?_⟩
  have hhc : 2*h < c := by linarith [(hr.trans (min_le_left _ _)).trans (min_le_left (c/4) (a/8))]
  have hha : 4*h < a := by linarith [(hr.trans (min_le_left _ _)).trans (min_le_right (c/4) (a/8))]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨LD, direction⟩ := direction h hh (hr'.trans (min_le_left _ _))
  obtain ⟨εS, A, hεS, hA, LS, schur⟩ := schur h hh (hr'.trans (min_le_right _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (4*A))
  refine ⟨max Lg (max LD (max LS n)), fun L _ hL => ?_⟩
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LD (max LS n))).trans hL
  have hL'' := (le_max_right LD (max LS n)).trans hL'
  obtain ⟨M, hM, direction⟩ := direction L ((le_max_left _ _).trans hL')
  obtain ⟨hExist, hDiff⟩ := schur L ((le_max_left _ _).trans hL'')
  have hLr : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hn' := hn.trans (by exact_mod_cast (le_max_right LS n).trans hL'' : (n : ℝ) ≤ L)
  have hOne : 1 ≤ (L : ℝ) := (le_max_left _ _).trans hn'
  have hQuarter : A / (L : ℝ)^2 ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hLr)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hOne) hLr.le, (le_max_right 1 (4*A)).trans hn']
  intro k v hk hv hz hSym haff
  obtain ⟨τ, r, hτ, hr, C, hC, hJet⟩ := direction k v hk hv hz hSym haff
  let g := ordinaryGrid φ L
  let D' (x : Lattice) := deriv (fun t => g.nextForm (C t) x) 0
  let D := τ⁻¹ • D'
  have hv' := scalar_weighted_smul hv τ
  have hs' : ∀ x, (τ • v) (-x) = (τ • v) x :=
    fun x => congrArg (τ * ·) (even_of_turn (fun x => (hSym x).1) x)
  obtain ⟨ρ, hρ, hRad⟩ := scalar_direction_radius hh hεS hk hv hz hSym haff
  have hpath : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsDriftScalar F h εS (k + t • (τ • v)) ∧
      g.IsCovariance (k + t • (τ • v)) (C t) ∧
      driftAffine (k + t • (τ • v)) = driftAffine k := by
    have hI : Set.Ioo (-r) (1+r) ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hB : Metric.ball (0 : ℝ) (ρ / τ) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (div_pos hρ hτ)
    filter_upwards [hI, hB] with t ht hB
    have htl : |t| < ρ/τ := by simpa [Metric.mem_ball, Real.dist_eq] using hB
    have ht' : |t*τ| ≤ ρ := by
      rw [abs_mul, abs_of_pos hτ]
      exact ((lt_div_iff₀ hτ).mp htl).le
    have h := hRad (t*τ) ht'
    rw [← smul_smul] at h
    exact ⟨h.1, by simpa only [smul_smul] using hC t ht, h.2⟩
  have hDeriv (x : Lattice) : HasDerivAt (fun t => g.nextForm (C t) x) (D' x) 0 :=
    ((hJet 1 (by decide) (by decide)).2.2 x).hasDerivAt
  have hSharp := sharp_schur_path hh hha (by positivity : 0 ≤ A / (L : ℝ)^2) hg
    (fun k hk => by obtain ⟨C,hC,hA,hS,_,hSym,_⟩ := hExist k hk
                    exact ⟨C,hC,hA,hS,hSym⟩)
    (fun k k' C C' hk hk' hC hC' he => (hDiff k k' C C' hk hk' hC hC').2 he)
    k (τ • v) hv' hs' C D' hpath hDeriv
  have hJ := hJet 1 (by decide) (by decide)
  have hDecay (x : Lattice) : |D x| ≤
      (M * (driftStripNorm v h).toReal) * Real.exp (-c * euclNorm x) := by
    have hbnd := hJ.2.1 x
    simp only [pow_one, iteratedDeriv_one] at hbnd
    have he : (M * Real.exp (-c * euclNorm x) * (driftStripNorm v h).toReal) =
        (M * (driftStripNorm v h).toReal) * Real.exp (-c * euclNorm x) := by ring
    rw [← he]
    exact hbnd
  refine ⟨D, ?_, scalar_weighted_of_decay hh.le hhc (by positivity) hDecay,
    fun x => congrArg (τ⁻¹ * ·) (hSharp.2.2 x), ?_, ?_⟩
  · simpa only [D, D', pow_one, iteratedDeriv_one, Pi.smul_apply, smul_eq_mul] using hJ.1
  · change driftAffine (τ⁻¹ • D') = 0
    rw [affine_smul, hSharp.2.1, mul_zero]
  · refine (stripNorm_smul_le D' τ⁻¹).trans ((mul_le_mul_of_nonneg_left
      (hSharp.1.trans (mul_le_mul_of_nonneg_left (stripNorm_smul_le v τ) zero_le))
      zero_le).trans ?_)
    rw [abs_inv, abs_of_pos hτ, show ENNReal.ofReal τ⁻¹ *
      (ENNReal.ofReal (A / (L : ℝ)^2) * (ENNReal.ofReal τ * driftStripNorm v h)) =
      (ENNReal.ofReal τ⁻¹ * ENNReal.ofReal τ) *
        (ENNReal.ofReal (A / (L : ℝ)^2) * driftStripNorm v h) by ac_rfl,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le), inv_mul_cancel₀ hτ.ne',
      ENNReal.ofReal_one, one_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hQuarter) zero_le

end SigmaModel.DriftMapOneStepBounds
