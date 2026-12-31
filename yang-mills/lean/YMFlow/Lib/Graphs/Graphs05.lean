module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series03

/-!
# YMFlow.Lib.Graphs.Graphs05

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Card`
- `YMFlow.M1.Proofs.Byparts.Tree`
- `YMFlow.M1.Proofs.Byparts.Pieces`
- `YMFlow.M1.Proofs.Byparts.SliceHaar`
- `YMFlow.M1.Proofs.Byparts.SliceAux`
- `YMFlow.M1.Proofs.Byparts.Ident`
- `YMFlow.M1.Proofs.Byparts.Weight`
- `YMFlow.M1.Proofs.Byparts.WeightHyp`
- `YMFlow.M1.Proofs.Byparts.LamPre`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.PerRule.Weight`
- `YMFlow.M1.Proofs.Normal.Conv`
- `YMFlow.M1.Proofs.PolyLocal.Tree`
- `YMFlow.M1.Proofs.DerivNorm.Count`
- `YMFlow.M1.Proofs.Byparts.SliceMain`
- `YMFlow.M1.Proofs.Byparts.Near`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow

theorem pdist_of_inCube {L : ℕ+} {o x : Pt (Torus L)} {R : ℕ} (h : InCubeT o R x) :
    pdist x o ≤ R := by
  obtain ⟨z, hz, rfl⟩ := h
  unfold pdist
  refine Finset.sup_le fun α _ => ?_
  have : (o + proj L z) α - o α = ((z α : ℤ) : Torus L) := by simp [proj]
  rw [this]
  refine (YMFlow.Lib.Misc.cabs_le_natAbs _ (z α) rfl).trans ?_
  have := hz α
  have h2 : ((z α).natAbs : ℤ) = |z α| := Int.natCast_natAbs _
  omega

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}
variable (S : EventSetting F m hm1 c₁ χ₀ D)

theorem condLaw_map (hD : CondLaw.PartD N ε K) (V : F.Coarse m) :
    (F.condLaw m hm1 V).map (fun p => YMFlow.Lib.Misc.Uprime S V p.1) = (nuV S V Set.univ)⁻¹ • nuV S V :=
  hD F m hm1 c₁ χ₀ D S V

theorem measurable_Uprime_fst (V : F.Coarse m) :
    Measurable fun p : F.Fine m × Ω (F.side (m + 1)) => YMFlow.Lib.Misc.Uprime S V p.1 :=
  (YMFlow.Lib.Misc.measurable_Uprime S V).comp measurable_fst

/-- `Z_V = ν_V(univ)` is positive and finite. -/
theorem nuV_univ (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (V : F.Coarse m) :
    nuV S V Set.univ ≠ 0 ∧ nuV S V Set.univ ≠ ∞ := by
  haveI := ((hA F m hm1).2.1 V).1
  have h1 : ((F.condLaw m hm1 V).map (fun p => YMFlow.Lib.Misc.Uprime S V p.1)) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_Uprime_fst S V) MeasurableSet.univ]
    simp
  rw [condLaw_map S hD V, Measure.smul_apply, smul_eq_mul] at h1
  constructor
  · intro h0
    rw [h0] at h1
    simp at h1
  · intro ht
    rw [ht] at h1
    simp at h1

theorem measurable_wV (V : F.Coarse m) : Measurable (wV S V) :=
  (Real.measurable_exp.comp ((F.adm m hm1.prev).continuous.measurable.neg)).mul (YMFlow.Lib.Misc.measurable_Xi' _)

/-- The tree form of lower integrals. -/
theorem lintegral_tree (hD : CondLaw.PartD N ε K) (V : F.Coarse m) {Ψ : F.Fine m → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ (YMFlow.Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) =
      (nuV S V Set.univ)⁻¹ * ∫⁻ U, ENNReal.ofReal (wV S V U) * Ψ U ∂treeHaar K.b (F.side m) := by
  rw [← lintegral_map hΨ (measurable_Uprime_fst S V), condLaw_map S hD V, lintegral_smul_measure,
    nuV, lintegral_withDensity_eq_lintegral_mul _ ((measurable_wV S V).ennreal_ofReal) hΨ]
  rfl

/-- The tree form of Bochner integrals. -/
theorem integral_tree (hD : CondLaw.PartD N ε K) (V : F.Coarse m) {Φ : F.Fine m → ℝ}
    (hΦ : Measurable Φ) :
    ∫ p, Φ (YMFlow.Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) =
      ((nuV S V Set.univ)⁻¹).toReal * ∫ U, wV S V U * Φ U ∂treeHaar K.b (F.side m) := by
  rw [← integral_map (measurable_Uprime_fst S V).aemeasurable hΦ.aestronglyMeasurable,
    condLaw_map S hD V, integral_smul_measure, nuV,
    integral_withDensity_eq_integral_toReal_smul ((measurable_wV S V).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (wV_nonneg S V _)]

/-- A bound in the tree form gives the bound of the average. -/
theorem enorm_integral_le_of_tree (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K)
    (V : F.Coarse m) {Φ : F.Fine m → ℝ} (hΦ : Measurable Φ) {G : F.Fine m → ℝ≥0∞} (hG : Measurable G)
    (h : ‖∫ U, wV S V U * Φ U ∂treeHaar K.b (F.side m)‖ₑ ≤
      ∫⁻ U, ENNReal.ofReal (wV S V U) * G U ∂treeHaar K.b (F.side m)) :
    ‖∫ p, Φ (YMFlow.Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
      ∫⁻ p, G (YMFlow.Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) := by
  rw [integral_tree S hD V hΦ, lintegral_tree S hD V hG, enorm_mul]
  have hne : (nuV S V Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (nuV_univ S hA hD V).1
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
  exact mul_le_mul_right h _

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem L7_pos (hL : 0 < Real.log (F.βs m)) : 0 < YMFlow.Lib.Misc.L7 S := Real.rpow_pos_of_pos hL _

/-- A nonzero cut-off factor bounds the field. -/
theorem norm_lt_of_chi (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) {a : Lie N}
    (h : χ₀ (‖a‖ / YMFlow.Lib.Misc.L7 S) ≠ 0) : ‖a‖ < 2 * YMFlow.Lib.Misc.L7 S := by
  by_contra hcon
  have : 2 ≤ ‖a‖ / YMFlow.Lib.Misc.L7 S := by
    rw [le_div_iff₀ (L7_pos S hL)]; linarith [not_lt.1 hcon]
  exact h (hχ.2.2.2 _ this)

theorem norm_smul_div (hs : 0 < S.s) (hL7 : 0 < YMFlow.Lib.Misc.L7 S) (X : Lie N) :
    ‖S.s⁻¹ • X‖ / YMFlow.Lib.Misc.L7 S = ‖X‖ / (S.s * YMFlow.Lib.Misc.L7 S) := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
  field_simp

open Classical in
/-- The product of the cut-offs of the links of `bY` other than `e'`. -/
def K0 (U : F.Fine m) (e' : Link (Torus (F.side m))) : ℝ :=
  ∏ e ∈ (Finset.univ.filter (LinkOfCellsT (F.side_succ hm1) S.o S.RY)).erase e',
    χ₀ (‖YMFlow.Lib.Misc.Ahat S U e‖ / YMFlow.Lib.Misc.L7 S)

theorem Ahat_update_ne (U : F.Fine m) {e' e : Link (Torus (F.side m))} (W : SU N) (he : e ≠ e') :
    YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e = YMFlow.Lib.Misc.Ahat S U e := by
  simp [YMFlow.Lib.Misc.Ahat, Function.update_of_ne he]

theorem Ahat_update_self (U : F.Fine m) {e' : Link (Torus (F.side m))} (W : SU N)
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') :
    YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e' =
      if absSU W < c₁ then S.s⁻¹ • logSU W else S.s⁻¹ • S.Xstar := by
  simp [YMFlow.Lib.Misc.Ahat, he']

theorem K0_nonneg (hχ : CutoffSpec χ₀) (U : F.Fine m) (e' : Link (Torus (F.side m))) :
    0 ≤ K0 S U e' :=
  Finset.prod_nonneg fun _ _ => (hχ.2.1 _).1

theorem K0_le_one (hχ : CutoffSpec χ₀) (U : F.Fine m) (e' : Link (Torus (F.side m))) :
    K0 S U e' ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (hχ.2.1 _).1) fun _ _ => (hχ.2.1 _).2

theorem norm_Ahat_lt_of_K0 (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) {U : F.Fine m}
    {e' : Link (Torus (F.side m))} (h : K0 S U e' ≠ 0) (e : Link (Torus (F.side m)))
    (hne : e ≠ e') : ‖YMFlow.Lib.Misc.Ahat S U e‖ < 2 * YMFlow.Lib.Misc.L7 S := by
  classical
  by_cases hb : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · exact norm_lt_of_chi S hχ hL ((Finset.prod_ne_zero_iff.1 h) e
      (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩))
  · simp only [YMFlow.Lib.Misc.Ahat, hb, if_false, norm_zero]
    linarith [L7_pos S hL]

/-- In the chart: `Â(U_X) = A_X` for `|X| < c₁`. -/
theorem Ahat_UX (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {X : Lie N} (hX : ‖X‖ < c₁) :
    YMFlow.Lib.Misc.Ahat S (UX U e' X) = AX (F := F) S.s (YMFlow.Lib.Misc.Ahat S U) e' X := by
  funext e
  by_cases he : e = e'
  · subst he
    have h1 : absSU (expSU X) < c₁ := (habs X).trans_lt hX
    rw [UX, Ahat_update_self S U _ he', if_pos h1, hc.2.2.2.1 X hX]
    simp [AX]
  · rw [UX, Ahat_update_ne S U _ he]
    simp [AX, Function.update_of_ne he]

/-- If `|Â_{e'}(U[e' := W])| ≤ 2L₇` (with `2L₇ < s⁻¹`), then `|W| < c₁` and `W = exp(log W)`,
`|log W| ≤ 2sL₇`. -/
theorem small_of_Ahat (hc : LogRadius N c₁) (hs : 0 < S.s) (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹)
    (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {W : SU N}
    (h : ‖YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) :
    absSU W < c₁ ∧ expSU (logSU W) = W ∧ ‖logSU W‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S) := by
  rw [Ahat_update_self S U W he'] at h
  by_cases hW : absSU W < c₁
  · rw [if_pos hW, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs] at h
    refine ⟨hW, (hc.2.2.1 W hW).2.1, ?_⟩
    have := (inv_mul_le_iff₀ hs).1 h
    linarith
  · rw [if_neg hW, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, S.Xstar_norm,
      mul_one] at h
    linarith

/-- On the ball of the chart, `|Â_{e'}(U_X)| ≤ 2L₇` forces `|X| ≤ 2sL₇`. -/
theorem norm_le_of_Ahat (hc : LogRadius N c₁) (hs : 0 < S.s) (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹)
    (H : HaarChart N) (h2 : 2 * (S.s * YMFlow.Lib.Misc.L7 S) < H.r) (U : F.Fine m)
    {e' : Link (Torus (F.side m))} (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e')
    {X : Lie N} (hX : X ∈ ball (0 : Lie N) H.r) (h : ‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) :
    ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S) := by
  obtain ⟨-, hexp, hlog⟩ := small_of_Ahat S hc hs hbig U he' h
  have hY : logSU (expSU X) ∈ ball (0 : Lie N) H.r := by
    rw [mem_ball_zero_iff]; linarith
  have : logSU (expSU X) = X := by
    rw [← H.inv_left _ hY, hexp, H.inv_left X hX]
  rw [← this]; exact hlog

/-- `W ∈ exp(B_r)` when `|Â_{e'}(U[e' := W])| ≤ 2L₇`. -/
theorem mem_image_of_Ahat (hc : LogRadius N c₁) (hs : 0 < S.s) (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹)
    (H : HaarChart N) (h2 : 2 * (S.s * YMFlow.Lib.Misc.L7 S) < H.r) (U : F.Fine m)
    {e' : Link (Torus (F.side m))} (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {W : SU N}
    (h : ‖YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) :
    W ∈ expSU '' ball (0 : Lie N) H.r := by
  obtain ⟨-, hexp, hlog⟩ := small_of_Ahat S hc hs hbig U he' h
  exact ⟨logSU W, by rw [mem_ball_zero_iff]; linarith, hexp⟩

open Classical in
theorem chiHat_update (U : F.Fine m) {e' : Link (Torus (F.side m))} (W : SU N)
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') :
    YMFlow.Lib.Misc.chiHat_Hessian S (Function.update U e' W) =
      K0 S U e' * χ₀ (‖YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e'‖ / YMFlow.Lib.Misc.L7 S) := by
  unfold YMFlow.Lib.Misc.chiHat_Hessian K0
  have hmem : e' ∈ Finset.univ.filter (LinkOfCellsT (F.side_succ hm1) S.o S.RY) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩
  rw [← Finset.prod_erase_mul _ _ hmem]
  exact congrArg (· * _) (Finset.prod_congr rfl fun e he => by
    rw [Ahat_update_ne S U W (Finset.ne_of_mem_erase he)])

theorem chiHat_nonneg (hχ : CutoffSpec χ₀) (U : F.Fine m) : 0 ≤ YMFlow.Lib.Misc.chiHat_Hessian S U :=
  Finset.prod_nonneg fun _ _ => (hχ.2.1 _).1

theorem chiHat_le_one (hχ : CutoffSpec χ₀) (U : F.Fine m) : YMFlow.Lib.Misc.chiHat_Hessian S U ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (hχ.2.1 _).1) fun _ _ => (hχ.2.1 _).2

theorem norm_Ahat_lt_of_chiHat (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) {U : F.Fine m}
    (h : YMFlow.Lib.Misc.chiHat_Hessian S U ≠ 0) (e : Link (Torus (F.side m))) : ‖YMFlow.Lib.Misc.Ahat S U e‖ < 2 * YMFlow.Lib.Misc.L7 S := by
  classical
  by_cases hb : LinkOfCellsT (F.side_succ hm1) S.o S.RY e
  · exact norm_lt_of_chi S hχ hL ((Finset.prod_ne_zero_iff.1 h) e
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
  · simp only [YMFlow.Lib.Misc.Ahat, hb, if_false, norm_zero]
    linarith [L7_pos S hL]

open Classical in
/-- The majorant of one link. -/
def GI (G : F.Fine m → ℝ) (e' : Link (Torus (F.side m))) (Fb Cχ η CL : ℝ) (U : F.Fine m) : ℝ :=
  Fb * Cχ * ({U : F.Fine m | YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S U e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S U e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S}.indicator 1 U) +
    Fb * YMFlow.Lib.Misc.chiHat_Hessian S U * (η + S.s * CL * ‖lieGrad G U e'‖)

/-- A continuous function of `Â`, cut off by `χ`, is bounded. -/
theorem chi_comp_bdd (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : Field (Torus (F.side m)) (Lie N) → E}
    (hh : Continuous h) : ∃ M : ℝ, ∀ U, ‖YMFlow.Lib.Misc.chiHat_Hessian S U • h (YMFlow.Lib.Misc.Ahat S U)‖ ≤ M := by
  set Ks : Set (Field (Torus (F.side m)) (Lie N)) :=
    Set.univ.pi fun _ => closedBall (0 : Lie N) (2 * YMFlow.Lib.Misc.L7 S)
  have hK : IsCompact Ks := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max M 0, fun U => ?_⟩
  by_cases h0 : YMFlow.Lib.Misc.chiHat_Hessian S U = 0
  · simp [h0]
  · have hmem : YMFlow.Lib.Misc.Ahat S U ∈ Ks := fun e _ => by
      rw [mem_closedBall_zero_iff]; exact (norm_Ahat_lt_of_chiHat S hχ hL h0 e).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (chiHat_nonneg S hχ U)]
    calc YMFlow.Lib.Misc.chiHat_Hessian S U * ‖h (YMFlow.Lib.Misc.Ahat S U)‖ ≤ 1 * max M 0 :=
          mul_le_mul (chiHat_le_one S hχ U) ((hM _ hmem).trans (le_max_left _ _)) (norm_nonneg _)
            zero_le_one
      _ = max M 0 := one_mul _

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem s_pos (S : EventSetting F m hm1 c₁ χ₀ D) : 0 < S.s :=
  Real.rpow_pos_of_pos (by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]) _

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem wV_le (V : F.Coarse m) : ∃ Mw : ℝ, ∀ U, wV S V U ≤ Mw := by
  have hH := (F.adm m hm1.prev).continuous
  obtain ⟨U₀, -, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hH.continuousOn
  refine ⟨Real.exp (-F.energyAt m hm1.prev U₀), fun U => ?_⟩
  have h1 : Real.exp (-F.energyAt m hm1.prev U) ≤ Real.exp (-F.energyAt m hm1.prev U₀) :=
    Real.exp_le_exp.2 (neg_le_neg (hU₀ (Set.mem_univ U)))
  have h2 : F.Xi m hm1 U (gaugeAct (S.g V) V) ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := omegaLaw (F.side (m + 1))) (C := 1)
      (f := fun ω => Real.exp (-(F.βs m * ∑ e, rho (gaugeAct (S.g V) V e *
        (K.Q (F.side_succ hm1) U ω e)⁻¹))))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ?_ ?_))
        · linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
        · exact Finset.sum_nonneg fun e _ => (rho_mem_Icc _).1)
    simp only [probReal_univ, mul_one] at this
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans this)
  unfold wV
  calc Real.exp (-F.energyAt m hm1.prev U) * F.Xi m hm1 U (gaugeAct (S.g V) V)
      ≤ Real.exp (-F.energyAt m hm1.prev U₀) * 1 :=
        mul_le_mul h1 h2 (Xi_nonneg _ _) (Real.exp_pos _).le
    _ = _ := mul_one _

theorem GI_nonneg (hχ : CutoffSpec χ₀) {G : F.Fine m → ℝ} (e' : Link (Torus (F.side m)))
    {Fb Cχ η CL : ℝ} (hFb : 0 ≤ Fb) (hCχ : 0 ≤ Cχ) (hη : 0 ≤ η) (hCL : 0 ≤ CL) (U : F.Fine m) :
    0 ≤ GI S G e' Fb Cχ η CL U := by
  unfold GI
  have hs := (s_pos S).le
  refine add_nonneg (mul_nonneg (mul_nonneg hFb hCχ)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) ?_
  exact mul_nonneg (mul_nonneg hFb (chiHat_nonneg S hχ U))
    (add_nonneg hη (mul_nonneg (mul_nonneg hs hCL) (norm_nonneg _)))

theorem GI_le (hχ : CutoffSpec χ₀) {G : F.Fine m → ℝ} (e' : Link (Torus (F.side m)))
    {Fb Cχ η CL MG : ℝ} (hFb : 0 ≤ Fb) (hCχ : 0 ≤ Cχ) (hη : 0 ≤ η) (hCL : 0 ≤ CL)
    (hG : ∀ U, ‖lieGrad G U e'‖ ≤ MG) (U : F.Fine m) :
    GI S G e' Fb Cχ η CL U ≤ Fb * Cχ + Fb * (η + S.s * CL * MG) := by
  unfold GI
  have hs := (s_pos S).le
  have hi : ({U : F.Fine m | YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S U e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S U e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S}.indicator
      (1 : F.Fine m → ℝ) U) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) U
  have hb : η + S.s * CL * ‖lieGrad G U e'‖ ≤ η + S.s * CL * MG := by
    gcongr; exact hG U
  have h0 : 0 ≤ η + S.s * CL * ‖lieGrad G U e'‖ :=
    add_nonneg hη (mul_nonneg (mul_nonneg hs hCL) (norm_nonneg _))
  have hc1 := chiHat_le_one S hχ U
  have hc0 := chiHat_nonneg S hχ U
  refine add_le_add ?_ ?_
  · calc Fb * Cχ * ({U : F.Fine m | YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S U e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S U e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S}.indicator
          (1 : F.Fine m → ℝ) U) ≤ Fb * Cχ * 1 :=
          mul_le_mul_of_nonneg_left hi (mul_nonneg hFb hCχ)
      _ = Fb * Cχ := mul_one _
  · calc Fb * YMFlow.Lib.Misc.chiHat_Hessian S U * (η + S.s * CL * ‖lieGrad G U e'‖)
        ≤ Fb * 1 * (η + S.s * CL * MG) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc1 hFb) hb h0 (by linarith)
      _ = _ := by ring

/-- On the links of `bY`, `exp(sA_X) = U_X` when the other cut-offs do not vanish. -/
theorem exp_AX_eq (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹) (U : F.Fine m) (e' : Link (Torus (F.side m)))
    (hK : K0 S U e' ≠ 0) {g : Link (Torus (F.side m))}
    (hg : LinkOfCellsT (F.side_succ hm1) S.o S.RY g) (X : Lie N) :
    expField (S.s • AX (F := F) S.s (YMFlow.Lib.Misc.Ahat S U) e' X) g = UX U e' X g := by
  have hs := s_pos S
  by_cases he : g = e'
  · subst he
    simp [AX, UX, expField, smul_smul, mul_inv_cancel₀ hs.ne']
  · simp only [expField, AX, UX, Pi.smul_apply, Function.update_of_ne he]
    have h1 := norm_Ahat_lt_of_K0 S hχ hL hK g he
    by_cases hlt : absSU (U g) < c₁
    · simp only [YMFlow.Lib.Misc.Ahat, hg, if_true, hlt, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      exact (hc.2.2.1 _ hlt).2.1
    · exfalso
      simp only [YMFlow.Lib.Misc.Ahat, hg, if_true, hlt, if_false, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hs, S.Xstar_norm, mul_one] at h1
      linarith

theorem chiHat_UX (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {X : Lie N} (hX : ‖X‖ < c₁) :
    YMFlow.Lib.Misc.chiHat_Hessian S (UX U e' X) = K0 S U e' * χ₀ (‖X‖ / (S.s * YMFlow.Lib.Misc.L7 S)) := by
  rw [UX, chiHat_update S U _ he', ← UX, Ahat_UX S hc habs U he' hX]
  simp only [AX, Function.update_self]
  rw [norm_smul_div S (s_pos S) (L7_pos S hL)]

open Classical in
theorem GI_UX (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) {G : F.Fine m → ℝ} (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (Fb Cχ η CL : ℝ) {X : Lie N}
    (hX : ‖X‖ < c₁) :
    GI S G e' Fb Cχ η CL (UX U e' X) =
      Fb * Cχ * ({X : Lie N | S.s * YMFlow.Lib.Misc.L7 S < ‖X‖ ∧ ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)}.indicator 1 X) +
        χ₀ (‖X‖ / (S.s * YMFlow.Lib.Misc.L7 S)) * K0 S U e' *
          (Fb * (η + S.s * CL * ‖lieGrad G (UX U e' X) e'‖)) := by
  have hs := s_pos S
  have hL7 := L7_pos S hL
  have hA : ‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ = ‖X‖ / S.s := by
    rw [Ahat_UX S hc habs U he' hX]
    simp only [AX, Function.update_self, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    field_simp
  have hiff : (YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) ↔
      (S.s * YMFlow.Lib.Misc.L7 S < ‖X‖ ∧ ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)) := by
    rw [hA, lt_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hind : ({U : F.Fine m | YMFlow.Lib.Misc.L7 S < ‖YMFlow.Lib.Misc.Ahat S U e'‖ ∧ ‖YMFlow.Lib.Misc.Ahat S U e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S}.indicator
      (1 : F.Fine m → ℝ) (UX U e' X)) =
      ({X : Lie N | S.s * YMFlow.Lib.Misc.L7 S < ‖X‖ ∧ ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)}.indicator 1 X) := by
    by_cases h : S.s * YMFlow.Lib.Misc.L7 S < ‖X‖ ∧ ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)
    · rw [Set.indicator_of_mem (by exact hiff.2 h), Set.indicator_of_mem (by exact h)]; rfl
    · rw [Set.indicator_of_notMem (by exact fun h' => h (hiff.1 h')),
        Set.indicator_of_notMem (by exact h)]
  unfold GI
  rw [hind, chiHat_UX S hc habs hL U he' hX]
  ring

/-- Outside `|X| ≤ 2sL₇` on the chart ball, `χ̂(U_X) = 0` and the indicator vanishes. -/
theorem chiHat_UX_eq_zero (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N) (h2 : 2 * (S.s * YMFlow.Lib.Misc.L7 S) < H.r) (U : F.Fine m)
    {e' : Link (Torus (F.side m))} (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e')
    {X : Lie N} (hX : X ∈ ball (0 : Lie N) H.r) (hX2 : 2 * (S.s * YMFlow.Lib.Misc.L7 S) < ‖X‖) :
    YMFlow.Lib.Misc.chiHat_Hessian S (UX U e' X) = 0 ∧ ¬ (‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) := by
  have hn : ¬ (‖YMFlow.Lib.Misc.Ahat S (UX U e' X) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) := fun h =>
    absurd (norm_le_of_Ahat S hc (s_pos S) hbig H h2 U he' hX h) (not_le.2 hX2)
  refine ⟨?_, hn⟩
  rw [UX, chiHat_update S U _ he', ← UX]
  by_contra h0
  exact hn (norm_lt_of_chi S hχ hL (right_ne_zero_of_mul h0)).le

/-- `χ̂(U[e' := W]) ≠ 0` or the indicator `≠ 0` force `W ∈ exp(B_r)`. -/
theorem mem_image_of_ne (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * YMFlow.Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N) (h2 : 2 * (S.s * YMFlow.Lib.Misc.L7 S) < H.r) (U : F.Fine m)
    {e' : Link (Torus (F.side m))} (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') {W : SU N}
    (h : YMFlow.Lib.Misc.chiHat_Hessian S (Function.update U e' W) ≠ 0 ∨
      ‖YMFlow.Lib.Misc.Ahat S (Function.update U e' W) e'‖ ≤ 2 * YMFlow.Lib.Misc.L7 S) :
    W ∈ expSU '' ball (0 : Lie N) H.r := by
  refine mem_image_of_Ahat S hc (s_pos S) hbig H h2 U he' ?_
  rcases h with h | h
  · rw [chiHat_update S U _ he'] at h
    exact (norm_lt_of_chi S hχ hL (right_ne_zero_of_mul h)).le
  · exact h

/-- The majorant in the chart. -/
theorem chart_GI (hc : LogRadius N c₁) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) (H : HaarChart N)
    (hrc : 3 * (S.s * YMFlow.Lib.Misc.L7 S) < c₁) {Cχ : ℝ}
    (hcut : CutData (N := N) χ₀ Cχ (S.s * YMFlow.Lib.Misc.L7 S)) (V : F.Coarse m) {G : F.Fine m → ℝ}
    (U : F.Fine m) {e' : Link (Torus (F.side m))}
    (he' : LinkOfCellsT (F.side_succ hm1) S.o S.RY e') (Fb η CL : ℝ) {Λ : Lie N → ℝ} {K₂ : ℝ}
    (hw : ∀ X ∈ ball (0 : Lie N) (3 * (S.s * YMFlow.Lib.Misc.L7 S)),
      wV S V (UX U e' X) * H.J X = K₂ * Real.exp (Λ X)) (X : Lie N) :
    ENNReal.ofReal ((Fb * Cχ * ({X : Lie N | S.s * YMFlow.Lib.Misc.L7 S < ‖X‖ ∧ ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)}.indicator 1 X) +
        χ₀ (‖X‖ / (S.s * YMFlow.Lib.Misc.L7 S)) * K0 S U e' *
          (Fb * (η + S.s * CL * ‖lieGrad G (UX U e' X) e'‖))) * (K₂ * Real.exp (Λ X))) ≤
      ENNReal.ofReal ((closedBall (0 : Lie N) (2 * (S.s * YMFlow.Lib.Misc.L7 S))).indicator (fun X =>
        wV S V (Function.update U e' (expSU X)) * GI S G e' Fb Cχ η CL (Function.update U e' (expSU X)) *
          H.J X) X) := by
  set σ := S.s * YMFlow.Lib.Misc.L7 S
  have hσ : 0 < σ := mul_pos (s_pos S) (L7_pos S hL)
  by_cases hX2 : ‖X‖ ≤ 2 * σ
  · rw [Set.indicator_of_mem (s := closedBall (0 : Lie N) (2 * σ)) (by simpa using hX2),
      show Function.update U e' (expSU X) = UX U e' X from rfl, GI_UX S hc habs hL U he' Fb Cχ η CL
      (by linarith), ← hw X (by rw [mem_ball_zero_iff]; linarith)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    ring
  · have hk : χ₀ (‖X‖ / σ) = 0 := hcut.2.1 X (by linarith)
    have hi : ({X : Lie N | σ < ‖X‖ ∧ ‖X‖ ≤ 2 * σ}.indicator (1 : Lie N → ℝ) X) = 0 :=
      Set.indicator_of_notMem (fun h => hX2 h.2) _
    rw [hk, hi]
    simp

/-- `|B| ≤ (log α)^D`. -/
theorem norm_Bfld_le (V : F.Coarse m) (f : Link (Torus (F.side (m + 1)))) :
    ‖S.Bfld V f‖ ≤ Real.log (F.βs m) ^ D := by
  have hs := s_pos S
  have hb : 1 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have h0 : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg (Real.log_pos hb).le _
  unfold EventSetting.Bfld
  split_ifs with h
  · have := (S.event V h.1 f h.2).2
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
    exact this
  · simpa using h0

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `Σ_f |B_f| ≤ (log α)^D · #Y`. -/
theorem sum_Bfld_le (V : F.Coarse m) :
    ∑ f, ‖S.Bfld V f‖ ≤
      Real.log (F.βs m) ^ D * (Real.exp 1 * (4 * (2 + 8 * (S.RY : ℝ)) ^ 4)) := by
  classical
  have h1 : ∀ f, ‖S.Bfld V f‖ ≤
      if LinkOfCubeT S.o S.RY f then Real.log (F.βs m) ^ D else 0 := fun f => by
    split_ifs with hf
    · exact norm_Bfld_le S V f
    · simp [EventSetting.Bfld, hf]
  refine (Finset.sum_le_sum fun f _ => h1 f).trans ?_
  have hb : 1 < F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  refine sum_near_le _ (S.o, 0) (by exact_mod_cast S.RY_pos)
    (Real.rpow_nonneg (Real.log_pos hb).le _) fun f hf => ?_
  have := pdist_of_inCube hf.1
  show ((pdist S.o f.1 : ℕ) : ℝ) ≤ _
  rw [YMFlow.Lib.LatticeSym.pdist_comm]
  exact_mod_cast this

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_card_weight (W : LocalTerms N c Cj) (m n : ℕ) :
    Summable fun X : Finset (Link ℤ) => (cNorm (W.a X) X n).toReal * (X.card : ℝ) ^ m := by
  obtain ⟨K, hK, hKb⟩ := pow_le_mul_exp W.c_pos m
  refine Summable.of_nonneg_of_le (fun X => mul_nonneg ENNReal.toReal_nonneg (by positivity))
    (fun X => ?_) ((YMFlow.Lib.OneStep.summable_cNorm_weight W n).mul_left K)
  have h1 : (X.card : ℝ) ^ m ≤ K * Real.exp (c * dOrigin X) := by
    refine le_trans ?_ (hKb (dOrigin X))
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_dOrigin X) m
  calc (cNorm (W.a X) X n).toReal * (X.card : ℝ) ^ m
      ≤ (cNorm (W.a X) X n).toReal * (K * Real.exp (c * dOrigin X)) :=
        mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
    _ = K * (Real.exp (c * dOrigin X) * (cNorm (W.a X) X n).toReal) := by ring

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow YMFlow.LocalTerms
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `∑_X |X|^k ‖a_X‖_{C^j}` converges. -/
theorem summable_card_pow_mul (W : LocalTerms N c Cj) (k j : ℕ) :
    Summable fun X : Finset (Link ℤ) => (X.card : ℝ) ^ k * (cNorm (W.a X) X j).toReal := by
  have hs := ENNReal.summable_toReal (YMFlow.Lib.OneStep.weighted_ne_top W j)
  refine Summable.of_nonneg_of_le
    (fun X => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)
    (fun X => ?_) (hs.mul_left (64 ^ k * (4 * k).factorial * Real.exp c / c ^ (4 * k)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_pow_le_exp W.c_pos k X) ENNReal.toReal_nonneg

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem inTreeT_projLink_iff {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (e : Link ℤ) :
    inTreeT b (projLink L e) ↔ inTree b e :=
  YMFlow.Lib.Poly.inTree_liftLink_projLink hb e

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem integrable_chi_comp (hA : CondLaw.PartA N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (V : F.Coarse m) {h : Field (Torus (F.side m)) (Lie N) → Lie N}
    (hh : Continuous h) :
    Integrable (fun p => YMFlow.Lib.Misc.chiHat_Hessian S (YMFlow.Lib.Misc.Uprime S V p.1) • h (YMFlow.Lib.Misc.Ahat S (YMFlow.Lib.Misc.Uprime S V p.1)))
      (F.condLaw m hm1 V) := by
  haveI := ((hA F m hm1).2.1 V).1
  obtain ⟨M, hM⟩ := chi_comp_bdd S hχ hL hh
  have hmeas : Measurable fun U => YMFlow.Lib.Misc.chiHat_Hessian S U • h (YMFlow.Lib.Misc.Ahat S U) :=
    (YMFlow.Lib.Misc.measurable_chiHat hc hχ.1.continuous S).smul (hh.measurable.comp (YMFlow.Lib.Misc.measurable_Ahat hc S))
  exact (integrable_const M).mono' (hmeas.comp (measurable_Uprime_fst S V)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hM _)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open scoped ENNReal NNReal
variable {N : ℕ}

/-- The chart of `f` at `V`, evaluated at `0`, is `f V`. -/
theorem chart_zero {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (V : Field R (SU N)) : chart f X V 0 = f V := by
  have h1 : extendZero X (0 : X → Lie N) = 0 := by
    funext e
    simp [extendZero]
  have h2 : expMul (0 : Field R (Lie N)) V = V := by
    funext e
    simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
  simp only [chart, h1, h2]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem Ahat_tree (hN : 0 < N) (hc : LogRadius N c₁) {U : F.Fine m}
    (hU : ∀ e, inTreeT K.b e → U e = 1) (e : Link (Torus (F.side m))) (he : inTreeT K.b e) :
    YMFlow.Lib.Misc.Ahat S U e = 0 := by
  have h1 : absSU (1 : SU N) < c₁ := by rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hc.1
  simp [YMFlow.Lib.Misc.Ahat, hU e he, h1, YMFlow.Lib.SUChart.logSU_one_of hc]

/-- The test function is bounded on the slice: `A_X` vanishes on the tree and `|A_X| ≤ 2L₇`. -/
theorem AX_bounds (hN : 0 < N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m)) (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1)
    (e' : FreeT K.b (F.side m)) (hK : K0 S U e'.1 ≠ 0) {X : Lie N}
    (hX : ‖X‖ ≤ 2 * (S.s * YMFlow.Lib.Misc.L7 S)) :
    (∀ e, inTreeT K.b e → AX (F := F) S.s (YMFlow.Lib.Misc.Ahat S U) e'.1 X e = 0) ∧
      ∀ e, ‖AX (F := F) S.s (YMFlow.Lib.Misc.Ahat S U) e'.1 X e‖ ≤ 2 * YMFlow.Lib.Misc.L7 S := by
  have hs := s_pos S
  refine ⟨fun e he => ?_, fun e => ?_⟩
  · have hne : e ≠ e'.1 := fun h => e'.2 (h ▸ he)
    simp [AX, Function.update_of_ne hne, Ahat_tree S hN hc hU e he]
  · by_cases hne : e = e'.1
    · subst hne
      simp only [AX, Function.update_self, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
      rw [inv_mul_le_iff₀ hs]; linarith
    · simp only [AX, Function.update_of_ne hne]
      exact (norm_Ahat_lt_of_K0 S hχ hL hK e hne).le

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

theorem sum_T_gamma_le {b : ℕ} {L : ℕ+} (G : Link (Torus L) → Link (Torus L) → ℝ) {c C : ℝ}
    (hc : 0 < c) (hG : ∀ e e', |G e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (e : Link (Torus L)) (T : Finset (FreeT b L)) :
    ∑ e' ∈ T, |G e e'.1| ≤ |C| * (4 * B1 (c / 4) ^ 4) := by
  calc ∑ e' ∈ T, |G e e'.1| ≤ ∑ e' : FreeT b L, |G e e'.1| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ e', |G e e'| := YMFlow.Lib.Series.sum_free_le (fun e' => |G e e'|) fun _ => abs_nonneg _
    _ ≤ ∑ e', |C| * Real.exp (-(c * ldist e e')) := Finset.sum_le_sum fun e' _ =>
        (hG e e').trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    _ ≤ |C| * (4 * B1 (c / 4) ^ 4) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_ldist_le hc e) (abs_nonneg C)

theorem sum_Tc_gamma_le {b : ℕ} {L : ℕ+} (G : Link (Torus L) → Link (Torus L) → ℝ) {c C : ℝ}
    (hc : 0 < c) (hG : ∀ e e', |G e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (e : Link (Torus L)) (R : ℝ) :
    ∑ e' ∈ (Finset.univ.filter fun e' : FreeT b L => (ldist e e'.1 : ℝ) ≤ R)ᶜ, |G e e'.1| ≤
      |C| * (Real.exp (-(c / 2 * R)) * (4 * B1 (c / 2 / 4) ^ 4)) := by
  rw [Finset.compl_filter, Finset.sum_filter]
  have h1 : ∀ e' : Link (Torus L), (if ¬ (ldist e e' : ℝ) ≤ R then |G e e'| else 0) ≤
      |C| * (if R ≤ ldist e e' then Real.exp (-(c * (ldist e e' : ℝ))) else 0) := fun e' => by
    by_cases hx : (ldist e e' : ℝ) ≤ R
    · rw [if_neg (not_not.2 hx)]
      exact mul_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
    · rw [if_pos hx, if_pos (le_of_lt (not_le.1 hx))]
      exact (hG e e').trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  calc ∑ e' : FreeT b L, (if ¬ (ldist e e'.1 : ℝ) ≤ R then |G e e'.1| else 0)
      ≤ ∑ e', (if ¬ (ldist e e' : ℝ) ≤ R then |G e e'| else 0) :=
        YMFlow.Lib.Series.sum_free_le (fun e' => if ¬ (ldist e e' : ℝ) ≤ R then |G e e'| else 0) fun e' => by
          split_ifs <;> simp
    _ ≤ ∑ e', |C| * (if R ≤ ldist e e' then Real.exp (-(c * (ldist e e' : ℝ))) else 0) :=
        Finset.sum_le_sum fun e' _ => h1 e'
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_ldist_tail_le hc e R) (abs_nonneg C)

end YMFlow.Lib.Graphs
