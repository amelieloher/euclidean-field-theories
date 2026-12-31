module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Drift.MapFolding.Proof
import SigmaModel.Proofs.Drift.MapFolding.TimeMapUniform
import SigmaModel.Proofs.Drift.MapFolding.PeriodOrder

/-!
# The degree-two period estimate for every block side, for `ReferenceRatioEstimate`

P2:L3006--L3008 uses the period error of Paper 1, L2424--L2440. `DriftMapPeriod.Stmt` asks for a
dyadic side, but its proof never uses this, and the grids of `ReferenceRatioEstimate` have an
arbitrary large side. The two proofs below are those of the sigma-model repository,
`SigmaModel/Proofs/Drift/MapFolding/Proof.lean` (`folding_tensor_limits`) and `Period.lean`
(`DriftMapPeriod.proof`), restricted to degree two and with that hypothesis removed.

-/

public section

open Filter Set
open scoped ENNReal Topology Matrix

namespace SigmaModel.ReferenceRatioEstimate

open DriftMapFold

/-- Folding of the degree-two map, with any block side. -/
private theorem folding_limit_two (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ B : ℝ, 0 < B → ∃ A : ℝ, 0 < A ∧
      ∀ (κ : Lattice → ℝ) (T : DriftTensors d Lattice) (t : ℝ), |t| ≤ 1 →
        IsDriftScalar F h ε κ → T.K = convKer κ →
        IsDriftTensor h T.F → IsDriftTensor h T.G →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.F ≤ ENNReal.ofReal B →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.G ≤ ENNReal.ofReal B →
          ∃ U, TensorFoldEstimate c (A * |t|)
            (fun s _ => driftSquareMap φ L s T t 2) U := by
  classical
  obtain ⟨cs, h₀, hcs, hh₀, _, hinput⟩ :=
    folding_scalar_inputs DriftSchurBounds.proof φ hφ F
  let c := cs / 10
  have hc : 0 < c := by positivity
  have hrate : 9 * c ≤ cs := by dsimp [c]; linarith
  refine ⟨c, h₀, hc, hh₀, ?_⟩
  intro h hh hh'
  obtain ⟨ε, A, hε, hA, L₀, hL⟩ := hinput h hh hh'
  obtain ⟨N, hN⟩ := exists_nat_gt (128 * c * 5 / h)
  refine ⟨ε, hε, max L₀ N, ?_⟩
  intro L _ hL' B hB
  let g := ordinaryGrid φ L
  obtain ⟨ag, hg, hκ⟩ := hL L ((le_max_left _ _).trans hL')
  have hside : 128 * c / g.side * 5 < h := by
    have hLreal : (N : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL'
    have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
    have he : g.side = L := rfl
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, he]
    exact (div_lt_iff₀ hh).mp (hN.trans_le hLreal) |>.trans_eq (mul_comm _ _)
  obtain ⟨D, hD, hFamily⟩ := coarse_action_families hg d (show 0 < 128 * c by positivity)
    hh hside hB.le
  obtain ⟨H₂, hH₂, he₂⟩ := square_map_folding_order (d := d) (q := 1)
    (by omega) (Or.inl rfl) hg hc hrate hA.le hD.le
  refine ⟨H₂ + 1, by linarith, ?_⟩
  intro κ T t ht₁ hκ₀ hT hF hG hNF hNG
  obtain ⟨C, hC, hNext, hEven, hCov, hPred, hfold⟩ := hκ κ hκ₀
  have hFinite (s : ℕ) [NeZero s] :
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      let R := driftAverageMatrix g P Q
      let C' := (Matrix.of (T.fold P).K + Rᵀ * R)⁻¹
      C'.PosSemidef ∧ foldKernel P.lift P.proj C = C' ∧
        (foldKernel P.lift Q.proj (g.pred C) : Matrix _ _ ℝ) = C' * Rᵀ := by
    intro P Q R C'
    have h := hfold P Q (ObsFold.square_coarse φ L s)
    exact ⟨by simpa only [C', DriftTensors.fold, hT] using h.1,
      by simpa only [C', DriftTensors.fold, hT] using h.2.1,
      by simpa only [C', DriftTensors.fold, hT] using h.2.2.1⟩
  have he : (fun x y : Lattice => euclNorm (y - x)) = fun x y => euclNorm (x - y) := by
    funext x y
    rw [← ObsTorus.euclNorm_neg, neg_sub]
  obtain ⟨b₂, b₄, b₄', b₆, hb₂, hb₄, hb₄', hb₆, hFams⟩ :=
    hFamily T hF hG (by rwa [he]) (by rwa [he])
  have hSquare (s : ℕ) [NeZero s] :
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      ∀ u v, driftActionTerms (driftAverageMatrix g P Q) (T.fold P) u v =
        (DriftVertices.familySum g P Q b₂ u v + DriftVertices.familySum g P Q b₄ u v,
          DriftVertices.familySum g P Q b₄' u v + DriftVertices.familySum g P Q b₆ u v) :=
    hFams _ _ (ObsFold.square_coarse φ L s)
  obtain ⟨U, hU⟩ := he₂ κ C T t ht₁ (scalar_abs_summable hh.le hκ₀) hC hT
    (hNext.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg (by positivity) (ObsTorus.euclNorm_nonneg x)))) hEven
    hCov hPred hFinite b₂ b₄ b₄' b₆ hb₂ hb₄ hb₄' hb₆ hSquare
  exact ⟨U, hU.enlarge (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))⟩

/-- The degree-two period estimate of `DriftMapPeriod`, with any block side. -/
theorem period_two (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) (d : ℕ) (hd : 2 ≤ d) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ B : ℝ, 0 < B → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
    ∀ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
      (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
      (∀ i, IsForm F (κ i) ∧ driftSeriesNorm h (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
        |α i| + |ζ i| ≤ B ∧ IsDriftJetLocal h (T i)) →
      IsDriftMapTrajectory φ L κ a T M α ζ →
      ∀ i (s : ℕ) [NeZero s] (t : ℝ), 0 < t → t ≤ t₀ →
        let P := Periods.square s s
        let r := driftCoupling (α i) (ζ i) t
        1 / 2 ≤ r ∧ driftTensorNorm P.dist c (fun I w =>
          driftSquareMap φ L s ((T i).eval t) t 2 I w -
            r * (((T (i + 1)).eval (t / r)).fold P).entry 2 I w) ≤
          ENNReal.ofReal (C * (t ^ 3 + t * Real.exp (-c * s))) := by
  classical
  obtain ⟨b, hF₀, hb, hF₀p, hF⟩ := folding_limit_two φ hφ F d hd
  obtain ⟨cs, hS₀, hcs, hS₀p, _, hS⟩ := DriftMapRegularity.scalar_parameters φ hφ F
  let a := cs/4/18/2
  let c := min b (a/2)
  let h₀ := min hF₀ hS₀
  have ha : 0 < a := by positivity
  have hc : 0 < c := lt_min hb (by positivity)
  have hca : c < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  have hcb : c ≤ b := min_le_left _ _
  refine ⟨c, h₀, hc, lt_min hF₀p hS₀p, ?_⟩
  intro h hh hh₀
  obtain ⟨εF, hεF, LF, hLF⟩ := hF h hh (hh₀.trans (min_le_left _ _))
  obtain ⟨εS, A, hεS, hA, LS, hLS⟩ := hS h hh (hh₀.trans (min_le_right _ _))
  let ε := min εF εS
  have hε : 0 < ε := lt_min hεF hεS
  obtain ⟨N, hN⟩ := exists_nat_gt (6*cs/h)
  refine ⟨max LF (max LS N), ?_⟩
  intro L _ hL B hB
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  obtain ⟨Ag, hg, hscalar⟩ := hLS L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨H, hH, hfold⟩ := hLF L ((le_max_left _ _).trans hL) (2*B) (by positivity)
  have hNL : (N : ℝ) ≤ L := by
    exact_mod_cast ((le_max_right LS N).trans ((le_max_right _ _).trans hL))
  have hscale : 6*cs < h*(L : ℝ) := by
    have h' := (div_lt_iff₀ hh).mp (hN.trans_le hNL)
    nlinarith
  have hscale₁ : cs/(4*L) < h/4 := by
    apply (div_lt_iff₀ (show 0 < 4*(L : ℝ) by positivity)).mpr
    have h' := hcs
    nlinarith
  have hscale₂ : cs/4*6 ≤ h/4 * (L : ℝ) := by nlinarith
  obtain ⟨J₂, hJ₂, he₂⟩ := finite_time_map_uniform (d := d) hg (q := 1) (Or.inl rfl)
    hh hcs hA.le hB.le hscale₁ hscale₂ hscalar
  let δ := min 1 (ε/(2*B))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨τ, hτ, hτ₁, hcoupling⟩ := coupling_lower_bound hB
  let t₀ := min τ (δ/2)
  have ht₀ : 0 < t₀ := lt_min hτ (half_pos hδ)
  obtain ⟨C₂, hC₂, horder₂⟩ := period_order_bound (d := d) (L := L) (φ := φ)
    (q := 1) (Or.inl rfl) hc.le hca hcb hH hJ₂ hB.le hδ
  refine ⟨C₂, t₀, hC₂, ht₀, ?_⟩
  intro κ Acoef T M α ζ hbounded htraj i s _ t ht htt₀ P r
  obtain ⟨hform, hNT, hαζ, hT⟩ := hbounded i
  obtain ⟨_, hK, _, _, _, hMgerm, hmatch, _, _⟩ := htraj i
  have hM : ∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L ((T i).eval u) u (M i u) := by
    obtain ⟨η, hη, he⟩ := hMgerm
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-η) η from
      ⟨by linarith, hη⟩)] with u hu
    exact he u (abs_lt.mpr hu)
  have htτ : t ≤ τ := htt₀.trans (min_le_left _ _)
  have htδ : t < δ := (htt₀.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hr := hcoupling (α i) (ζ i) t hαζ ht.le htτ
  refine ⟨hr, ?_⟩
  have hsmall (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      |u| ≤ 1 ∧ 2*B*|u| ≤ ε := by
    have hu' := abs_lt.mpr hu
    refine ⟨(hu'.trans_le (min_le_left _ _)).le, ?_⟩
    have h' := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      ((hu'.trans_le (min_le_right _ _)).le)
    linarith
  have hloc (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∃ k, ((T i).eval u).K = convKer k ∧ IsDriftScalar F h ε k :=
    eval_scalar_neighbourhood_signed (T i) hh.le hB.le hform hK hT hNT
      (hsmall u hu).1 (hsmall u hu).2
  have hlocS (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∀ᶠ v in 𝓝 u, ∃ k, ((T i).eval v).K = convKer k ∧ IsDriftScalar F h εS k := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    obtain ⟨k, hk, hκ⟩ := hloc v hv
    exact ⟨k, hk, scalar_radius_mono (min_le_right _ _) hκ⟩
  have hlimit (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∃ U, TensorFoldEstimate b (H*|u|)
        (fun s _ => driftSquareMap φ L s ((T i).eval u) u (1+1)) U := by
    obtain ⟨k, hk, hκ⟩ := hloc u hu
    obtain ⟨hFt, hGt, hFN, hGN⟩ := eval_local_tensor_bounds_signed (T i) hB.le
      (hsmall u hu).1 hT hNT
    have he : (fun x y : Lattice => euclNorm (x-y)) = fun x y => euclNorm (y-x) := by
      funext x y
      rw [← ObsTorus.euclNorm_neg, neg_sub]
    exact hfold k ((T i).eval u) u (hsmall u hu).1
      (scalar_radius_mono (min_le_left _ _) hκ) hk hFt hGt
      (by rwa [he]) (by rw [he]; exact hGN.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  exact horder₂ (T i) (T (i+1)) (M i) (α i) (ζ i) hαζ hmatch hM
    hlimit
    (fun s _ I w hw u hu => he₂ (T i) hT hNT u (hsmall u hu).1 (hlocS u hu) s I w hw)
    t ht htδ (htτ.trans hτ₁) hr s

end SigmaModel.ReferenceRatioEstimate
