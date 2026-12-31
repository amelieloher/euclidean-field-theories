module

public import SigmaModel.Proofs.Drift.OneStep.SchurFirstBaseChange
public import SigmaModel.Proofs.Drift.OneStep.SchurDirectionLinearity
public import SigmaModel.Proofs.Drift.OneStep.StripLimit
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Difference of scalar directional coefficients

L2418–L2420. The sharp derivative on the direction difference
and the bounded base variation are combined in the plane strip.
-/

public section

open Filter
open scoped ENNReal Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep DriftMapRegularity

theorem schur_first_direction_difference (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
      ∀ k k' v v' D D' : Lattice → ℝ,
        IsDriftScalar F h 0 k → IsDriftScalar F h 0 k' →
        IsForm F k → IsForm F k' → driftAffine k = driftAffine k' →
        (∀ w ∈ [v,v',D,D'], Summable (fun x => |w x| * Real.exp (h*latticeSize x))) →
        (∀ w ∈ [v,v'], (∑' x, w x) = 0) →
        (∀ w ∈ [v,v'], ∀ x, w (quarterTurn x) = w x ∧ w (swapAxes x) = w x) →
        driftAffine v = 0 → driftAffine v' = 0 →
        (∀ w ∈ [D,D'], ∀ x, w (-x) = w x) →
        driftStripNorm v h ≤ ENNReal.ofReal U →
        (∀ x, Tendsto (fun s => squareSchurDirection φ L s k v 1
          ((squarePeriods s).proj x)) atTop (𝓝 (D x))) →
        (∀ x, Tendsto (fun s => squareSchurDirection φ L s k' v' 1
          ((squarePeriods s).proj x)) atTop (𝓝 (D' x))) →
        driftStripNorm (D'-D) h ≤
          ENNReal.ofReal (1/4) * driftStripNorm (v'-v) h +
          ENNReal.ofReal C * driftStripNorm (k'-k) h := by
  obtain ⟨c, hC, hc, hhC, changeBase⟩ := schur_first_base_change hSchur φ hφ F
  obtain ⟨hD, hhD, sharp⟩ := sharp_first_direction hSchur φ hφ F
  obtain ⟨a, hS, _, hhS, schur⟩ := hSchur φ hφ F
  obtain ⟨Ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨min (c/4) (min hC (min hD hS)), lt_min (by positivity) (lt_min hhC (lt_min hhD hhS)),
    fun h hh hr => ?_⟩
  have hhc : 2*h < c := by linarith [hr.trans (min_le_left _ _)]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨LC, changeBase⟩ := changeBase h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨LD, sharp⟩ := sharp h hh (hr''.trans (min_le_left _ _))
  obtain ⟨ε, _, hε, _, LS, schur⟩ := schur h hh (hr''.trans (min_le_right _ _))
  refine ⟨max Lg (max LC (max LD LS)), fun L _ hL U hU => ?_⟩
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LC (max LD LS))).trans hL
  have hL'' := (le_max_right LC (max LD LS)).trans hL'
  obtain ⟨M,hM,changeBase⟩ := changeBase L ((le_max_left _ _).trans hL')
  have hSch := (schur L ((le_max_right _ _).trans hL'')).1
  let C := M*U*DriftHighPrediction.latticeExpSum (c-2*h)
  have hCpos : 0 < C :=
    mul_pos (mul_pos hM hU) (DriftHighPrediction.latticeExpSum_pos (by linarith))
  refine ⟨C,hCpos,fun k k' v v' D D' hk hk' hF hF' hAff hs hz hSym hvA hv'A hE hvN hLim hLim' => ?_⟩
  have hv := hs v (by simp)
  have hv' := hs v' (by simp)
  have hV := DriftSchur.weighted_sub hv' hv
  have hVsym (x : Lattice) : (v'-v) (quarterTurn x) = (v'-v) x ∧
      (v'-v) (swapAxes x) = (v'-v) x :=
    ⟨congrArg₂ (· - ·) (hSym v' (by simp) x).1 (hSym v (by simp) x).1,
     congrArg₂ (· - ·) (hSym v' (by simp) x).2 (hSym v (by simp) x).2⟩
  have hPlain {q : Lattice → ℝ} (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) :
      Summable (fun x => |q x|) :=
    hq.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hVz : ∑' x, (v'-v) x = 0 := by
    change (∑' x : Lattice, (v' x-v x)) = 0
    rw [((hPlain hv').of_abs).tsum_sub (hPlain hv).of_abs,
      hz v' (by simp), hz v (by simp), sub_zero]
  have hVa : driftAffine (v'-v) = 0 := by
    rw [affine_sub_of_moments
      (scalar_affine_moment hh hv' (even_of_turn fun x => (hSym v' (by simp) x).1))
      (scalar_affine_moment hh hv (even_of_turn fun x => (hSym v (by simp) x).1)),
      hvA,hv'A,sub_zero]
  obtain ⟨W,hWLim,hWS,hWE,_,hWN⟩ := sharp L ((le_max_left _ _).trans hL'') k' (v'-v) hk'
    hV hVz hVsym hVa
  obtain ⟨Cov,hCov,_,_,_,_,_,_⟩ := hSch k' (scalar_radius_mono hε.le hk')
  have hBase := changeBase k k' v hk hk' hF hF' hAff hv (hz v (by simp))
    (hSym v (by simp)) hvA U hU hvN
  let Z := D'-D-W
  have hZ (x : Lattice) : |Z x| ≤
      M*U*(driftStripNorm (k'-k) h).toReal * Real.exp (-c*euclNorm x) := by
    have hT := ((hLim' x).sub (hLim x)).sub (hWLim x)
    refine le_of_tendsto hT.abs ?_
    filter_upwards [square_dist_eventually_eq (0 : Lattice) x] with s hs
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let V := squarePeriods s
    have hPV : P.IsCoarse (ordinaryGrid φ L) V := ObsFold.square_coarse φ L (s+3)
    obtain ⟨hU',_,_⟩ := covariance_fold hg
      (by simpa only [Real.norm_eq_abs] using hPlain hk'.1) hCov P V hPV
    have he := square_schur_direction_sub s k' v v' (hPlain hk'.1) (hPlain hv) (hPlain hv')
      (V.proj x) hU'
    have h := hBase s (V.proj x)
    simp only [map_zero,sub_zero] at hs
    rw [hs] at h
    rw [← he]
    have he' : squareSchurDirection φ L s k' v' 1 (V.proj x) -
        squareSchurDirection φ L s k v 1 (V.proj x) -
        (squareSchurDirection φ L s k' v' 1 (V.proj x) -
          squareSchurDirection φ L s k' v 1 (V.proj x)) =
        squareSchurDirection φ L s k' v 1 (V.proj x) -
          squareSchurDirection φ L s k v 1 (V.proj x) := by ring
    rw [he']
    exact h.trans_eq (by ring)
  have hΔfin := DriftSchur.stripNorm_finite hh (DriftSchur.weighted_sub hk'.1 hk.1)
    (fun x => congrArg₂ (· - ·) (even_of_turn (fun x => (hk'.2.2.1 x).1) x)
      (even_of_turn (fun x => (hk.2.2.1 x).1) x))
  have hZN := stripNorm_of_decay hh hhc
    (by positivity : 0 ≤ M*U*(driftStripNorm (k'-k) h).toReal) hZ
  have hZS := DriftSchur.weighted_sub
    (DriftSchur.weighted_sub (hs D' (by simp)) (hs D (by simp))) hWS
  have hZE (x : Lattice) : Z (-x) = Z x :=
    congrArg₂ (· - ·) (congrArg₂ (· - ·) (hE D' (by simp) x) (hE D (by simp) x)) (hWE x)
  rw [show D'-D = W+Z by dsimp [Z]; abel]
  refine (stripNorm_add_le hh hWS hZS hWE hZE).trans (add_le_add hWN (hZN.trans_eq ?_))
  rw [show M*U*(driftStripNorm (k'-k) h).toReal * DriftHighPrediction.latticeExpSum (c-2*h) =
      C*(driftStripNorm (k'-k) h).toReal by dsimp [C]; ring,
    ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_toReal hΔfin]

end SigmaModel.DriftMapOneStepBounds
