module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Drift.FoldingJets.Entry
public import SigmaModel.Proofs.Drift.FoldingJets.FiniteBounds
import SigmaModel.Proofs.Drift.MapFolding.Proof
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs

/-!
# DriftMapFoldingJets.Stmt

Paper L2238–L2241 and L2430–L2439. The time paths have uniform
square smoothness on a fixed interval. The absolutely summed plane
derivatives retain exponential localization. Taylor interpolation of
the value winding estimate supplies the time-jet winding estimate.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel

namespace DriftFoldingJets

open DriftMapFold DriftMapRegularity

private theorem folding_jets_aux : DriftMapFoldingJets.Stmt := by
  classical
  intro d hd φ hφ F
  obtain ⟨b,h₁,hb,hh₁,hh₁F,hfold⟩ := folding_tensor_limits φ hφ F d hd
  obtain ⟨cs,h₂,hcs,hh₂,hh₂F,hscalar⟩ := scalar_parameters φ hφ F
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, (min_le_left _ _).trans_lt hh₁F, ?_⟩
  intro h hh hh'
  obtain ⟨ε₁,hε₁,L₁,hfold'⟩ := hfold h hh (hh'.trans (min_le_left _ _))
  obtain ⟨ε₂,A₂,hε₂,hA₂,L₂,hscalar'⟩ := hscalar h hh (hh'.trans (min_le_right _ _))
  obtain ⟨N,hN⟩ := exists_nat_gt (6*cs/h)
  let L₀ := max 8 (max N (max L₁ L₂))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro L _ hL hDy B hB
  have hLN : N ≤ L := (le_max_left _ _).trans ((le_max_right 8 _).trans hL)
  have hLL : max L₁ L₂ ≤ L := (le_max_right _ _).trans ((le_max_right 8 _).trans hL)
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hLmul : 6*cs < h * (L : ℝ) := by
    have ht := hN.trans_le (show (N : ℝ) ≤ L by exact_mod_cast hLN)
    rw [div_lt_iff₀ hh] at ht
    linarith
  have hscale : cs / (4 * L) < h/4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hscale' : cs/4*6 ≤ h/4*L := by linarith
  obtain ⟨Ag,hg,hscalarL⟩ := hscalar' L ((le_max_right _ _).trans hLL)
  obtain ⟨A,hA,hfoldL⟩ := hfold' L ((le_max_left _ _).trans hLL) hDy (2*B) (by positivity)
  obtain ⟨J,hJ,hfinite⟩ :=
    finite_time_map_bounds (d := d) hg hh hcs hA₂.le hB.le hscale hscale' hscalarL
  let a := cs/4/18/2
  let c := min a (b/3)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := lt_min ha (by positivity)
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let r := min 1 (ε/(2*B))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε (by positivity))
  have hr₁ : r ≤ 1 := min_le_left _ _
  let R (q : ℕ) := (∑' z : Lattice, Real.exp (-(a / (2 * (q+1))) * euclNorm z)) ^ q
  let K (q : ℕ) := 8*A/(r/3)^2 + 20*(J+J*R q)*(r/3)
  have hK₀ (q : ℕ) : 0 ≤ K q := by
    have hR₀ : 0 ≤ R q := pow_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) _
    dsimp only [K]
    positivity
  let E := 1+K 1+K 3+K 5
  have hE : 0 < E := by dsimp [E]; linarith [hK₀ 1, hK₀ 3, hK₀ 5]
  refine ⟨E,c,hE,hc,?_⟩
  intro κ T M hκ _hκsym hK hT hN' hM
  obtain ⟨δ,hδ,hMap⟩ := hM
  have hM' : ∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L (T.eval u) u (M u) := by
    have hball : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Metric.ball 0 δ := Metric.ball_mem_nhds 0 hδ
    exact hball.mono fun u hu => hMap u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
  have htime (u : ℝ) (hu : u ∈ Ioo (-r) r) : |u| ≤ 1 :=
    (abs_lt.mpr hu).le.trans hr₁
  have hscalarTime (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∃ k, (T.eval u).K = convKer k ∧ IsDriftScalar F h ε k := by
    apply eval_scalar_neighbourhood_signed T hh.le hB.le hκ hK hT hN' (htime u hu)
    have hu' := (abs_lt.mpr hu).le.trans (min_le_right 1 (ε/(2*B)))
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2*B by positivity)).mp hu'
  have hinputs (u : ℝ) (hu : u ∈ Ioo (-r) r) :=
    eval_local_tensor_bounds_signed T hB.le (htime u hu) hT hN'
  have hU (q : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5) (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∃ U, TensorFoldEstimate b (A * |u|)
        (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1)) U := by
    obtain ⟨k,hk,hk'⟩ := hscalarTime u hu
    obtain ⟨hF,hG,hNF,hNG⟩ := hinputs u hu
    have he : (fun x y : Lattice => euclNorm (x-y)) = (fun x y => euclNorm (y-x)) := by
      funext x y
      rw [← ObsTorus.euclNorm_neg, neg_sub]
    exact hfoldL k (T.eval u) u (htime u hu)
      (DriftMapFold.scalar_radius_mono (min_le_left _ _) hk') hk hF hG
      (by rw [he]; exact hNF)
      (by rw [he]; exact hNG.trans (ENNReal.ofReal_le_ofReal (show B ≤ 2*B by linarith))) q hq
  have hlocal (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ∀ᶠ t in 𝓝 u, ∃ k, (T.eval t).K = convKer k ∧ IsDriftScalar F h ε₂ k := by
    have hn : ∀ᶠ t in 𝓝 u, t ∈ Ioo (-r) r := isOpen_Ioo.mem_nhds hu
    filter_upwards [hn] with t ht
    obtain ⟨k,hk,hk'⟩ := hscalarTime t ht
    exact ⟨k,hk,DriftMapFold.scalar_radius_mono (min_le_right _ _) hk'⟩
  have hres (q : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5) :
      (∀ j ≤ 2, driftTensorNorm (fun x y => euclNorm (y-x)) a
        ((driftMapTimeJet M j).entry (q+1)) ≤ ENNReal.ofReal J) ∧
      (q ≠ 1 → ∀ j ≤ 2, IsDriftTensor c ((driftMapTimeJet M j).entry (q+1))) ∧
      ∀ (s : ℕ) [NeZero s],
        let P := Periods.square s s
        (∀ I w, driftSquareMap φ L s (T.eval 0) 0 (q+1) I w =
          ((M 0).fold P).entry (q+1) I w) ∧
        ∀ j ≤ 2, driftTensorNorm P.dist 0
          (fun I w => iteratedDeriv j (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) 0 -
            ((driftMapTimeJet M j).fold P).entry (q+1) I w) ≤
          ENNReal.ofReal (E * Real.exp (-c*s)) := by
    let U (u : ℝ) : DriftTensor d Lattice (q+1) :=
      if hu : u ∈ Ioo (-r) r then (hU q hq u hu).choose else 0
    have hU' (u : ℝ) (hu : u ∈ Ioo (-r) r) :
        TensorFoldEstimate b (A * |u|)
          (fun s _ => driftSquareMap φ L s (T.eval u) u (q+1)) (U u) := by
      simpa only [U, dite_eq_left hu] using (hU q hq u hu).choose_spec
    have hI (u : ℝ) (hu : u ∈ Ioo (-r) r) :
        (∃ k, (T.eval u).K = convKer k) ∧
        IsDriftTensor h (T.eval u).F ∧ IsDriftTensor h (T.eval u).G := by
      obtain ⟨k,hk,_⟩ := hscalarTime u hu
      exact ⟨⟨k,hk⟩,(hinputs u hu).1,(hinputs u hu).2.1⟩
    obtain ⟨hnorm, hLoc, hfoldJet⟩ := entry_jets_of_path hg hh hr hr₁ ha hb hJ.le hA.le
      T M hq hM' hI U hU'
      (fun s _ I w u hu => hfinite T hT hN' u (htime u hu) (hlocal u hu) s q hq I w)
    refine ⟨hnorm, ?_, ?_⟩
    · intro hq₁ j hj
      have h := hLoc hq₁ j hj
      let _ : NeZero (q+1) := ⟨by omega⟩
      refine ⟨lt_of_le_of_lt ((tensor_norm_rate_mono _ (fun x y =>
        ObsTorus.euclNorm_nonneg (y-x)) (min_le_left _ _) _).trans (hnorm j hj))
        ENNReal.ofReal_lt_top, h.2⟩
    · intro s _ P
      refine ⟨(hfoldJet s).1, fun j hj => ((hfoldJet s).2 j hj).trans ?_⟩
      have hKE : K q ≤ E := by
        rcases hq with rfl | rfl | rfl <;> dsimp only [E] <;>
          linarith [hK₀ 1, hK₀ 3, hK₀ 5]
      apply ENNReal.ofReal_le_ofReal
      change K q * Real.exp (-(b/3)*s) ≤ E*Real.exp (-c*s)
      exact mul_le_mul hKE (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)))
        (Real.exp_nonneg _) hE.le
  have h₂ := hres 1 (Or.inl rfl)
  have h₄ := hres 3 (Or.inr (Or.inl rfl))
  have h₆ := hres 5 (Or.inr (Or.inr rfl))
  refine ⟨fun j hj x => quadratic_jet_summable (by omega) M j ha hJ.le (h₂.1 j hj) x,
    fun j hj => h₄.2.1 (by decide) j (by omega), h₆.2.1 (by decide) 0 (by decide), ?_⟩
  intro s _ _hs P
  refine ⟨(h₂.2.2 s).1, ?_⟩
  intro m hm j hj
  rcases hm with rfl | rfl | rfl
  · exact (h₂.2.2 s).2 j (by omega)
  · exact (h₄.2.2 s).2 j (by omega)
  · exact (h₆.2.2 s).2 j (by omega)

end DriftFoldingJets

theorem DriftMapFoldingJets.proof : DriftMapFoldingJets.Stmt :=
  DriftFoldingJets.folding_jets_aux

end SigmaModel
