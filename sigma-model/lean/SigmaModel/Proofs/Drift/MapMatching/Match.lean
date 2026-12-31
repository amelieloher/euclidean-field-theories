module

public import SigmaModel.Statements.Drift.MapMatching
import SigmaModel.Proofs.Drift.MapMatching.FixedCovariance
import SigmaModel.Proofs.Drift.MapMatching.CoupledLimit
import SigmaModel.Proofs.Drift.MapMatching.Normalize
import SigmaModel.Proofs.Drift.FoldingJets.FiniteBounds
import SigmaModel.Proofs.Drift.FoldingJets.PlaneJets
import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
import SigmaModel.Proofs.Drift.FiniteSide.Grid

/-!
# DriftMapMatch, L2283–L2286 and L2296–L2302

Pass the finite jet comparison to the plane by uniform fourth time
derivative bounds at a fixed block side and the absolute fold limits.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapMatching

open DriftMapRegularity DriftMapOneStepBounds DriftMapFold DriftFoldingJets
open DriftMapContraction

private theorem fixed_plane_jet_limit {d L q : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hL : 8 ≤ L) {F : FormClass} {h : ℝ} (hh : 0 < h)
    (hhF : h ≤ F.rate) {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (T : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
    (hK : T.K 0 = convKer κ) (hT : IsDriftJetLocal h T)
    (hM : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t))
    (hq : q = 1 ∨ q = 3 ∨ q = 5) :
    ∀ (I : Fin (q+1) → Lattice) (w : Fin (q+1) → Amb d) (j : ℕ), j ≤ 3 →
      Tendsto (fun s : ℕ => iteratedDeriv j (fun t =>
        driftSquareMap φ L (s+3) (T.eval t) t (q+1)
          ((jetPeriods s).proj ∘ I) w) 0) atTop
        (𝓝 (iteratedDeriv j (fun t => (M t).entry (q+1) I w) 0)) := by
  obtain ⟨Ag, hg⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  obtain ⟨ε, cs, A, hε, hcs, hA, hscale, hscalar⟩ := fixed_scalar_parameters hg F hh hhF
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hs₁ : cs / (4 * L) < h / 4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hs₂ : cs / 4 * 6 ≤ h / 4 * L := by linarith
  let B := (driftSeriesNorm h T ⟨0, 0, 0⟩).toReal + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hN : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B := by
    exact (ENNReal.ofReal_toReal (seriesNorm_finite_of_local hh hT)).ge.trans
      (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  obtain ⟨J, hJ, hfinite⟩ := finite_time_map_bounds (d := d) hg hh hcs hA.le hB.le
    hs₁ hs₂ hscalar
  obtain ⟨δ,hδ,hplane⟩ := hM
  let r := min δ (min 1 (ε / (2 * B)))
  have hr : 0 < r := lt_min hδ (lt_min zero_lt_one (by positivity))
  have hscalarTime (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      ∃ k, (T.eval t).K = convKer k ∧ IsDriftScalar F h ε k := by
    have ht' := (abs_lt.mpr ht).le
    apply eval_scalar_neighbourhood_signed T hh.le hB.le hκ hK hT hN
    · exact ht'.trans ((min_le_right _ _).trans (min_le_left _ _))
    · have H := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
        (ht'.trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
  have hloc (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∀ᶠ t in 𝓝 u, ∃ k, (T.eval t).K = convKer k ∧ IsDriftScalar F h ε k :=
    (show ∀ᶠ t in 𝓝 u, t ∈ Ioo (-r) r from isOpen_Ioo.mem_nhds hu).mono
      fun t ht => hscalarTime t ht
  intro I w j hj
  let V (s : ℕ) (t : ℝ) := driftSquareMap φ L (s+3) (T.eval t) t (q+1)
    ((jetPeriods s).proj ∘ I) w
  have ht₁ (u : ℝ) (hu : u ∈ Ioo (-r) r) : |u| ≤ 1 :=
    (abs_lt.mpr hu).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  let _ : NeZero (q+1) := ⟨by omega⟩
  have h := plane_time_entry I (a := cs/4/18/2) (by positivity)
    (mul_nonneg (directionFactor_pos w).le hJ.le) V (fun t => (M t).entry (q+1) I w)
    (fun s u hu => (hfinite T hT hN u (ht₁ u hu) (hloc u hu) (s+3) q hq _ w).1)
    (fun s k hk u hu =>
      (hfinite T hT hN u (ht₁ u hu) (hloc u hu) (s+3) q hq _ w).2.2 k hk)
    (fun t ht => hplane t ((abs_lt.mpr ht).trans_le (min_le_left _ _)) _
      (by omega) I w)
  exact (h.2 j hj 0 ⟨by linarith, hr⟩).1

private theorem unit_match {d L m : ℕ} [NeZero L] {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hL : 8 ≤ L) {F : FormClass} {h E c : ℝ} (hh : 0 < h) (hhF : h ≤ F.rate)
    (hE : 0 ≤ E) (hc : 0 < c) {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (T T' : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice) (α ζ : ℝ)
    (hK : T.K 0 = convKer κ) (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (hM : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t))
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Lattice) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) (j : ℕ) (hj : j < 4 - m / 2)
    (herr : ∀ s : ℕ, [NeZero s] → 3 ≤ s →
      let P := Periods.square s s
      driftTensorNorm P.dist 0 (fun K v =>
        iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t m K v) 0 -
        iteratedDeriv j (fun t => let r := driftCoupling α ζ t
          r * ((T'.eval (t/r)).fold P).entry m K v) 0) ≤
        ENNReal.ofReal (E * Real.exp (-c * s))) :
    iteratedDeriv j (fun t => (M t).entry m I w) 0 =
      iteratedDeriv j (fun t => let r := driftCoupling α ζ t
        r * (T'.eval (t/r)).entry m I w) 0 := by
  let f (s : ℕ) := iteratedDeriv j (fun t =>
      driftSquareMap φ L (s+3) (T.eval t) t m ((jetPeriods s).proj ∘ I) w) 0
  let g (s : ℕ) := iteratedDeriv j (fun t => let r := driftCoupling α ζ t
      r * ((T'.eval (t/r)).fold (jetPeriods s)).entry m ((jetPeriods s).proj ∘ I) w) 0
  have hf : Tendsto f atTop (𝓝 (iteratedDeriv j (fun t => (M t).entry m I w) 0)) := by
    rcases hm with rfl | rfl | rfl
    · exact fixed_plane_jet_limit hφ hL hh hhF hκ T M hK hT hM
        (q := 1) (Or.inl rfl) I w j (by omega)
    · exact fixed_plane_jet_limit hφ hL hh hhF hκ T M hK hT hM
        (q := 3) (Or.inr (Or.inl rfl)) I w j (by omega)
    · exact fixed_plane_jet_limit hφ hL hh hhF hκ T M hK hT hM
        (q := 5) (Or.inr (Or.inr rfl)) I w j (by omega)
  refine tendsto_nhds_unique hf (finite_jet_entry_limit hE hc
    (coupled_entry_limit hh hT' α ζ hm I w j) fun s => ?_)
  have hb := herr (s+3) (by omega)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine le_trans ?_ hb
  unfold driftTensorNorm
  refine le_iSup_of_le ((jetPeriods s).proj ∘ I) (le_iSup_of_le w (le_iSup_of_le hw ?_))
  simp [f, jetPeriods]

end SigmaModel.DriftMapMatching

namespace SigmaModel

open Filter DriftMapMatching DriftMapRegularity

theorem DriftMapMatch.proof : DriftMapMatch.Stmt := by
  intro d hd φ hφ L _ hL F h E c hh hrate hE hc T T' M κ α ζ hκ hK hT hT' hM herr
  have hhF : h ≤ F.rate := by linarith [F.rate_pos]
  intro m hm I w j hj
  let v := normalizedDirections w
  have hu := unit_match hφ hL hh hhF hE hc hκ T T' M α ζ hK hT hT' hM hm I v
    (normalizedDirections_norm w) j hj (fun s _ hs => herr s hs m hm j hj)
  obtain ⟨r,hr,hM⟩ := hM
  have he : (fun t => (M t).entry m I w) =ᶠ[𝓝 (0 : ℝ)]
      fun t => directionFactor w * (M t).entry m I v := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    exact plane_entry_normalize (hM t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)) hm I w
  have he' : (fun t => let r := driftCoupling α ζ t
      r * (T'.eval (t/r)).entry m I w) =
      fun t => directionFactor w * driftCoupling α ζ t *
        (T'.eval (t / driftCoupling α ζ t)).entry m I v := by
    funext t
    dsimp only
    rw [eval_entry_normalize hT' hm I w]
    ring
  rw [he.iteratedDeriv_eq j, iteratedDeriv_const_mul_field, hu]
  rw [he']
  have he'' : (fun t => directionFactor w * driftCoupling α ζ t *
      (T'.eval (t / driftCoupling α ζ t)).entry m I v) =
      fun t => directionFactor w * (driftCoupling α ζ t *
        (T'.eval (t / driftCoupling α ζ t)).entry m I v) := by
    funext t
    ring
  rw [he'', iteratedDeriv_const_mul_field]

end SigmaModel
