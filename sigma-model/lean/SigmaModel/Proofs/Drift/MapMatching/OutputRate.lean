module

public import SigmaModel.Statements.Drift.MapMatching
public import SigmaModel.Statements.Drift.FiniteParts2
import SigmaModel.Proofs.Drift.FoldingJets.Entry
import SigmaModel.Proofs.Drift.FoldingJets.FiniteBounds
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.OneStep.FirstHessianData

/-!
# Uniform plane output rates, L2341–L2348 and L2410–L2416

The derivative estimates on growing tori pass to the specified plane path.
The output rate precedes the input strip and block side.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapMatching

open DriftMapRegularity DriftFoldingJets DriftMapFold DriftMapOneStepBounds

theorem output_rate (d : ℕ) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ a h₀ : ℝ, 0 < a ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (T : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
        (κ : Lattice → ℝ), IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T →
        (∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t)) →
        ∃ J : ℝ, 0 ≤ J ∧ ∀ m, m = 2 ∨ m = 4 ∨ m = 6 → ∀ j ≤ 2,
          driftTensorNorm (fun x y => euclNorm (y-x)) a
            ((driftMapTimeJet M j).entry m) ≤ ENNReal.ofReal J := by
  obtain ⟨cs,h₀,hcs,hh₀,hhF,hscalar⟩ := scalar_parameters φ hφ F
  let a := cs/4/18/2
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,h₀,ha,hh₀,hhF,?_⟩
  intro h hh hrate
  obtain ⟨ε,A,hε,hA,Ls,hscalar⟩ := hscalar h hh hrate
  obtain ⟨N,hN⟩ := exists_nat_gt (6*cs/h)
  refine ⟨max N Ls,?_⟩
  intro L _ hL T M κ hκ hK hT hM
  have hLN : (N : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  have hscale : 6*cs < h * (L : ℝ) := by
    have ht := hN.trans_le hLN
    rw [div_lt_iff₀ hh] at ht
    linarith
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hs₁ : cs/(4*L) < h/4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hs₂ : cs/4*6 ≤ h/4*L := by linarith
  obtain ⟨Ag,hg,hcov⟩ := hscalar L ((le_max_right _ _).trans hL)
  let B := (driftSeriesNorm h T ⟨0,0,0⟩).toReal+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hTB : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (seriesNorm_finite_of_local hh hT)).ge.trans
      (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  obtain ⟨J,hJ,hfinite⟩ := finite_time_map_bounds (d := d) hg hh hcs hA.le hB.le
    hs₁ hs₂ hcov
  obtain ⟨δ,hδ,hplane⟩ := hM
  let r := min δ (min 1 (ε/(2*B)))
  have hr : 0 < r := lt_min hδ (lt_min zero_lt_one (by positivity))
  have htime (u : ℝ) (hu : u ∈ Ioo (-r) r) : |u| ≤ 1 :=
    (abs_lt.mpr hu).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hscalarTime (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∃ k, (T.eval u).K = convKer k ∧ IsDriftScalar F h ε k := by
    apply eval_scalar_neighbourhood_signed T hh.le hB.le hκ hK hT hTB (htime u hu)
    have ht := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      ((abs_lt.mpr hu).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hloc (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∀ᶠ t in 𝓝 u, ∃ k, (T.eval t).K = convKer k ∧ IsDriftScalar F h ε k :=
    (show ∀ᶠ t in 𝓝 u, t ∈ Ioo (-r) r from isOpen_Ioo.mem_nhds hu).mono
      fun t ht => hscalarTime t ht
  have hres (q : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5) (j : ℕ) (hj : j ≤ 2) :
      driftTensorNorm (fun x y => euclNorm (y-x)) a ((driftMapTimeJet M j).entry (q+1)) ≤
        ENNReal.ofReal J := by
    have hp := path_plane_bounds ha hJ.le
      (fun s _ t => driftSquareMap φ L s (T.eval t) t (q+1))
      (fun t => (M t).entry (q+1))
      (fun t ht => hplane t ((abs_lt.mpr ht).trans_le (min_le_left _ _)) (q+1)
        (by omega))
      (fun s _ I w u hu => hfinite T hT hTB u (htime u hu) (hloc u hu) s q hq I w)
    have h := hp.2 j (by omega) 0 ⟨by linarith, hr⟩
    simp_rw [← time_jet_entry M j (m := q+1) (by omega)] at h
    exact h
  refine ⟨J,hJ.le,fun m hm j hj => ?_⟩
  rcases hm with rfl | rfl | rfl
  · exact hres 1 (.inl rfl) j hj
  · exact hres 3 (.inr (.inl rfl)) j hj
  · exact hres 5 (.inr (.inr rfl)) j hj

end SigmaModel.DriftMapMatching
