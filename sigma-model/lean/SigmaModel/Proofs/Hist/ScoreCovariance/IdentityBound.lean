module

public import SigmaModel.Proofs.Hist.ScoreCovariance.Palm
public import SigmaModel.Proofs.Hist.ScoreCovariance.Weights
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivative bounds and scores of the history weights (P2:L1997–2001)

Tools for HistoryScoreIdentity. At fixed volume the first derivative of the history weights is
bounded uniformly over the collections and over a compact part of the chart: at active
collections by the chain rule through the local weights and the inverse maps, and it vanishes
where the nonnegative weight vanishes. The score times the weight is the derivative of the weight,
and a small ambient ball at a chart state carries a compact set of chart states.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactMinimumTools
open scoped Topology

namespace SigmaModel.HistoryScoreIdentity

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- The weight of a collection, read on the ambient joint spins. -/
noncomputable def ambWeight (E : Set d.Word) (u : X ⊕ Y → Amb n) (γ : d.Collection) : ℝ :=
  normalizedExtension (fun q => d.weight E (splitState q) γ) u

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem ambWeight_nonneg (E : Set d.Word) (u : X ⊕ Y → Amb n) (γ : d.Collection) :
    0 ≤ ambWeight E u γ := by
  by_cases h : ∀ x, u x ≠ 0
  · rw [ambWeight, ext_of_regular _ h]
    exact HistoryScoreCovariance.weight_nonneg d _ _ _
  · rw [ambWeight, ext_of_not_regular _ h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Where a weight vanishes its derivative vanishes. -/
theorem fderiv_ambWeight_of_zero {E : Set d.Word} {u : X ⊕ Y → Amb n} {γ : d.Collection}
    (h : ambWeight E u γ = 0) : fderiv ℝ (fun w => ambWeight E w γ) u = 0 := by
  refine IsLocalMin.fderiv_eq_zero (.of_forall fun w => ?_)
  change ambWeight E u γ ≤ ambWeight E w γ
  rw [h]
  exact ambWeight_nonneg E w γ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem continuous_splitState :
    Continuous (splitState : Config (X ⊕ Y) n → State X Y n) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem continuous_svJoin : Continuous fun r : State X Y n => sv (joinState r) := by
  refine continuous_pi fun w => continuous_subtype_val.comp ?_
  cases w with
  | inl x => exact (continuous_apply x).comp continuous_fst
  | inr y => exact (continuous_apply y).comp continuous_snd

omit [DecidableEq X] [DecidableEq Y] in
theorem isOpen_stateChart {D : Set (State X Y n)} (hD : IsOpen D) :
    IsOpen (ambientChart (splitState ⁻¹' D)) :=
  isOpen_ambientChart (hD.preimage continuous_splitState)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
/-- A compact ball of ambient spins at a chart state, and the compact set of its states. -/
theorem exists_ball {D : Set (State X Y n)} (hD : IsOpen D) {r₀ : State X Y n}
    (hr₀ : r₀ ∈ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      Metric.closedBall (sv (joinState r₀)) ρ ⊆ ambientChart (splitState ⁻¹' D) ∧
      ∃ K : Set (State X Y n), IsCompact K ∧ K ⊆ D ∧
        ∀ u ∈ Metric.closedBall (sv (joinState r₀)) ρ, ∀ h : ∀ x, u x ≠ 0,
          splitState (unitAt u h) ∈ K := by
  set p₀ := sv (joinState r₀) with hp₀
  set U : Set (X ⊕ Y → Amb n) := ambientChart (splitState ⁻¹' D) with hU
  have hp₀U : p₀ ∈ U := chart_ambient_coe _ (show splitState (joinState r₀) ∈ D from hr₀)
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_stateChart hD).mem_nhds hp₀U)
  have hBU : Metric.closedBall p₀ (min ρ (1 / 2)) ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball
  set N : (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n) := fun u x => hat (u x) with hNdef
  have hNc : ContinuousOn N (Metric.closedBall p₀ (min ρ (1 / 2))) := by
    refine continuousOn_pi.mpr fun x u hu => ?_
    have h1 : ContinuousAt hat (u x) := (hat_contDiffAt ((hBU hu).1 x)).continuousAt
    exact (h1.comp (f := fun w : X ⊕ Y → Amb n => w x)
      (continuous_apply x).continuousAt).continuousWithinAt
  refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), min_le_right _ _, hBU,
    (fun r => sv (joinState r)) ⁻¹' (N '' Metric.closedBall p₀ (min ρ (1 / 2))), ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).image_of_continuousOn hNc).isClosed.preimage
      continuous_svJoin).isCompact
  · rintro r ⟨u, hu, h⟩
    obtain ⟨hne, hmem⟩ := hBU hu
    have : unitAt u hne = joinState r := funext fun x => Subtype.ext (congrFun h x)
    change splitState (unitAt u hne) ∈ D at hmem
    rwa [this] at hmem
  · intro u hu hne
    refine ⟨u, hu, ?_⟩
    change N u = sv (joinState (splitState (unitAt u hne)))
    rw [join_split]
    rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The energy and its derivative on a compact part of the chart. -/
theorem energy_bound (hp : RuleProperties d C P c₀ cPath) {K : Set (State X Y n)}
    (hK : IsCompact K) (hKc : K ⊆ d.chart) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ K, |d.energy r| ≤ M ∧
      ‖fderiv ℝ (normalizedExtension (d.energy ∘ splitState)) (sv (joinState r))‖ ≤ M := by
  set U : Set (X ⊕ Y → Amb n) := ambientChart (splitState ⁻¹' d.chart) with hU
  set Ē : (X ⊕ Y → Amb n) → ℝ := normalizedExtension (d.energy ∘ splitState) with hĒ
  have hĒs : ContDiffOn ℝ 1 Ē U := hp.energy.2.of_le (by exact_mod_cast le_top)
  set S : Set (X ⊕ Y → Amb n) := (fun r => sv (joinState r)) '' K with hS
  have hSc : IsCompact S := hK.image continuous_svJoin
  have hSU : S ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact chart_ambient_coe _ (show splitState (joinState r) ∈ d.chart from hKc hr)
  obtain ⟨M0, hM0⟩ := hSc.exists_bound_of_continuousOn (hĒs.continuousOn.mono hSU)
  obtain ⟨M1, hM1⟩ := hSc.exists_bound_of_continuousOn
    ((hĒs.continuousOn_fderiv_of_isOpen (isOpen_stateChart hp.domains.1) le_rfl).mono hSU)
  refine ⟨max 0 (max M0 M1), le_max_left _ _, fun r hr => ?_⟩
  have hm : sv (joinState r) ∈ S := ⟨r, hr, rfl⟩
  refine ⟨?_, (hM1 _ hm).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have h := hM0 _ hm
  rw [hĒ, ext_sv, Function.comp_apply, split_join, Real.norm_eq_abs] at h
  exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The exponent of a collection on the ambient joint spins. -/
noncomputable def ambExponent (γ : d.Collection) (u : X ⊕ Y → Amb n) : ℝ :=
  -d.b * (normalizedExtension (d.energy ∘ splitState)
      (normalizedExtension (fun q => sv (lift (Collection.undo γ) q)) u) -
    normalizedExtension (d.energy ∘ splitState) u)

/-- The product of local weights of a collection on the ambient joint spins. -/
noncomputable def ambProduct (γ : d.Collection) (u : X ⊕ Y → Amb n) : ℝ :=
  normalizedExtension
    (fun q => ((memberList γ).map fun g => d.localWeight g (splitState q)).prod) u

/-- Near an active configuration every weight is given by the smooth formula. -/
theorem ambWeight_near (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} {γ : d.Collection} {q : Config (X ⊕ Y) n}
    (hact : d.active E (splitState q) γ) :
    (fun u => ambWeight E u γ) =ᶠ[𝓝 (sv q)]
      fun u => Real.exp (ambExponent γ u) * ambProduct γ u := by
  have hqreg := sv_mem_regular (n := n) q
  have hqU : sv q ∈ ambientChart (splitState ⁻¹' d.chart) :=
    chart_ambient_coe _ (show splitState q ∈ d.chart from hact.1)
  have hpos : ∀ᶠ u in 𝓝 (sv q), ∀ g ∈ memberList γ,
      0 < normalizedExtension (fun q => d.localWeight g (splitState q)) u := by
    refine (List.finite_toSet (memberList γ)).eventually_all.mpr fun g hg => ?_
    have hc := ((tame_localWeight hp hs).diff g _ hqreg).continuousAt
    refine hc.eventually_const_lt ?_
    rw [ext_sv]
    exact (hact.2.2 g hg).2
  filter_upwards [hpos, (isOpen_stateChart hp.domains.1).mem_nhds hqU] with u hu huU
  obtain ⟨hne, hmem⟩ := huU
  have ha : d.active E (splitState (unitAt u hne)) γ := by
    refine ⟨hmem, hact.2.1, fun g hg => ⟨(hact.2.2 g hg).1, ?_⟩⟩
    have := hu g hg
    rwa [ext_of_regular _ hne] at this
  have h1 : normalizedExtension (fun q => sv (lift (Collection.undo γ) q)) u =
      sv (joinState (Collection.undo γ (splitState (unitAt u hne)))) := by
    rw [ext_of_regular _ hne]
    rfl
  have h2 : normalizedExtension (d.energy ∘ splitState) (sv (joinState
        (Collection.undo γ (splitState (unitAt u hne))))) =
      d.energy (Collection.undo γ (splitState (unitAt u hne))) := by
    rw [ext_sv, Function.comp_apply, split_join]
  have h3 : normalizedExtension (d.energy ∘ splitState) u =
      d.energy (splitState (unitAt u hne)) := by
    rw [ext_of_regular _ hne, Function.comp_apply]
  rw [ambWeight, ambExponent, ambProduct, ext_of_regular _ hne, h1, h2, h3,
    ext_of_regular _ hne]
  classical
  exact ite_eq_left ha

/-- Value and derivative bounds of one active weight from bounds of its ingredients. -/
private theorem active_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} {γ : d.Collection} {q : Config (X ⊕ Y) n}
    (hact : d.active E (splitState q) γ)
    (hundo : Collection.undo γ (splitState q) ∈ d.chart) {ME MP MU : ℝ} (hME : 0 ≤ ME)
    (hMP : 0 ≤ MP)
    (hEr : |d.energy (splitState q)| ≤ ME ∧
      ‖fderiv ℝ (normalizedExtension (d.energy ∘ splitState)) (sv q)‖ ≤ ME)
    (hEu : |d.energy (Collection.undo γ (splitState q))| ≤ ME ∧
      ‖fderiv ℝ (normalizedExtension (d.energy ∘ splitState))
        (sv (joinState (Collection.undo γ (splitState q))))‖ ≤ ME)
    (hPv : ‖ambProduct γ (sv q)‖ ≤ MP)
    (hPD : ‖fderiv ℝ (ambProduct γ) (sv q)‖ ≤ MP)
    (hUD : ‖fderiv ℝ (normalizedExtension (fun q => sv (lift (Collection.undo γ) q)))
      (sv q)‖ ≤ MU) :
    |d.weight E (splitState q) γ| ≤ Real.exp (d.b * (2 * ME)) * MP ∧
      ‖fderiv ℝ (fun w => ambWeight E w γ) (sv q)‖ ≤
        Real.exp (d.b * (2 * ME)) * MP +
          MP * (Real.exp (d.b * (2 * ME)) * (d.b * (ME * MU + ME))) := by
  set A := Real.exp (d.b * (2 * ME)) with hA
  have hA0 : 0 ≤ A := (Real.exp_pos _).le
  have hb : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  set r := splitState q with hr
  set Ē : (X ⊕ Y → Amb n) → ℝ := normalizedExtension (d.energy ∘ splitState) with hĒ
  set Ψ : (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n) :=
    normalizedExtension (fun q => sv (lift (Collection.undo γ) q)) with hΨ
  set Pr := ambProduct γ with hPr
  set h := ambExponent (n := n) γ with hh
  have hqreg := sv_mem_regular (n := n) q
  have hUo := isOpen_stateChart (X := X) (Y := Y) (n := n) hp.domains.1
  have hqU : sv q ∈ ambientChart (splitState ⁻¹' d.chart) :=
    chart_ambient_coe _ (show splitState q ∈ d.chart from hact.1)
  have hΨq : Ψ (sv q) = sv (joinState (Collection.undo γ r)) := by
    rw [hΨ, ext_sv]
    rfl
  have hΨU : sv (joinState (Collection.undo γ r)) ∈ ambientChart (splitState ⁻¹' d.chart) :=
    chart_ambient_coe _ (show splitState (joinState (Collection.undo γ r)) ∈ d.chart from
      hundo)
  have heq : (fun u => ambWeight E u γ) =ᶠ[𝓝 (sv q)] (fun u => Real.exp (h u)) * Pr :=
    ambWeight_near hp hs hact
  -- derivative of the formula
  have hPd : DifferentiableAt ℝ Pr (sv q) := (tame_memberProd hp hs).diff γ _ hqreg
  have hΨd : DifferentiableAt ℝ Ψ (sv q) :=
    TameFn.diff (tame_collectionUndo hp hs) γ _ hqreg
  have hĒd : ∀ u ∈ ambientChart (splitState ⁻¹' d.chart), DifferentiableAt ℝ Ē u :=
    fun u hu => ((hp.energy.2.contDiffAt (hUo.mem_nhds hu))).differentiableAt (by simp)
  have hĒΨ : DifferentiableAt ℝ Ē (Ψ (sv q)) := by
    rw [hΨq]
    exact hĒd _ hΨU
  have hhd : HasFDerivAt h
      (-d.b • ((fderiv ℝ Ē (Ψ (sv q))).comp (fderiv ℝ Ψ (sv q)) - fderiv ℝ Ē (sv q)))
      (sv q) :=
    ((hĒΨ.hasFDerivAt.comp (sv q) hΨd.hasFDerivAt).sub (hĒd _ hqU).hasFDerivAt).const_mul
      (-d.b)
  have hD := hhd.exp.mul hPd.hasFDerivAt
  have hEq : Ē (sv q) = d.energy r := by rw [hĒ, ext_sv, Function.comp_apply]
  have hEΨ : Ē (Ψ (sv q)) = d.energy (Collection.undo γ r) := by
    rw [hΨq, hĒ, ext_sv, Function.comp_apply, split_join]
  have hexpn : ‖Real.exp (h (sv q))‖ ≤ A := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have h1 := abs_le.mp hEr.1
    have h2 := abs_le.mp hEu.1
    change -d.b * (Ē (Ψ (sv q)) - Ē (sv q)) ≤ _
    rw [hEq, hEΨ, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  have hval : d.weight E r γ = Real.exp (h (sv q)) * Pr (sv q) := by
    have h1 : ambWeight E (sv q) γ = d.weight E r γ := ext_sv _ q
    exact h1.symm.trans heq.self_of_nhds
  have hDh : ‖-d.b • ((fderiv ℝ Ē (Ψ (sv q))).comp (fderiv ℝ Ψ (sv q)) -
      fderiv ℝ Ē (sv q))‖ ≤ d.b * (ME * MU + ME) := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hb]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ hEr.2)) hb
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ?_ hUD (norm_nonneg _) hME)
    rw [hΨq]
    exact hEu.2
  refine ⟨?_, ?_⟩
  · rw [hval, ← Real.norm_eq_abs, norm_mul]
    exact mul_le_mul hexpn hPv (norm_nonneg _) hA0
  · rw [heq.fderiv_eq, hD.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul hexpn hPD (norm_nonneg _) hA0
    · rw [norm_smul, norm_smul]
      exact mul_le_mul hPv (mul_le_mul hexpn hDh (norm_nonneg _) hA0) (by positivity) hMP

/-- Uniform value and derivative bounds for all weights over a compact part of the chart. -/
theorem weight_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} {K K' : Set (State X Y n)} (hK : IsCompact K) (hKc : K ⊆ d.chart)
    (hK' : IsCompact K') (hK'c : K' ⊆ d.chart)
    (hundo : ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K') :
    ∃ M M' : ℝ, ∀ (γ : d.Collection) (q : Config (X ⊕ Y) n), splitState q ∈ K →
      |d.weight E (splitState q) γ| ≤ M ∧
      ‖fderiv ℝ (fun w => ambWeight E w γ) (sv q)‖ ≤ M' := by
  obtain ⟨ME, hME0, hME⟩ := energy_bound hp (hK.union hK') (Set.union_subset hKc hK'c)
  obtain ⟨MP, hMP0, hMP⟩ := (tame_memberProd hp hs).bound
  obtain ⟨MU, hMU0, hMU⟩ := TameFn.bound (tame_collectionUndo hp hs)
  have hb : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  refine ⟨Real.exp (d.b * (2 * ME)) * MP, Real.exp (d.b * (2 * ME)) * MP +
    MP * (Real.exp (d.b * (2 * ME)) * (d.b * (ME * MU + ME))), fun γ q hq => ?_⟩
  by_cases hact : d.active E (splitState q) γ
  swap
  · have h0 : d.weight E (splitState q) γ = 0 := by
      classical
      exact ite_eq_right hact
    refine ⟨by rw [h0, abs_zero]; positivity, ?_⟩
    rw [fderiv_ambWeight_of_zero (by rw [ambWeight, ext_sv]; exact h0), norm_zero]
    positivity
  have hundo' : Collection.undo γ (splitState q) ∈ K' :=
    hundo _ hq γ hact.2.1 fun g hg => subset_closure (hact.2.2 g hg).2
  have hEr := hME _ (Or.inl hq)
  rw [join_split] at hEr
  refine active_bound hp hs hact (hK'c hundo') hME0 hMP0 hEr (hME _ (Or.inr hundo')) ?_
    (hMP γ q).2 (hMU γ q).2
  rw [ambProduct, ext_sv]
  exact (hMP γ q).1

omit [NeZero R] in
/-- The score times the weight is the derivative of the weight, also at vanishing weights. -/
theorem score_mul_weight {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (hd : DifferentiableAt ℝ (fun u => ambWeight E u γ) (sv (joinState r))) (z : X ⊕ Y)
    (v : Amb n) :
    d.score E r z v γ * ambWeight E (sv (joinState r)) γ =
      fderiv ℝ (fun u => ambWeight E u γ) (sv (joinState r)) (Pi.single z v) := by
  have hW : ambWeight E (sv (joinState r)) γ = d.weight E r γ := ext_sv _ _
  by_cases hact : d.active E r γ
  swap
  · have h0 : d.weight E r γ = 0 := by
      classical
      exact ite_eq_right hact
    rw [fderiv_ambWeight_of_zero (hW.trans h0), hW, h0, mul_zero]
    rfl
  have hpos : 0 < d.weight E r γ := by
    classical
    rw [StepData.weight, ite_eq_left hact]
    refine mul_pos (Real.exp_pos _) (List.prod_pos fun a ha => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (hact.2.2 g hg).2
  have hlog : normalizedExtension ((fun r => Real.log (d.weight E r γ)) ∘ splitState) =
      fun u => Real.log (ambWeight E u γ) := by
    funext u
    by_cases h : ∀ x, u x ≠ 0
    · rw [ambWeight, ext_of_regular _ h, ext_of_regular _ h]
      rfl
    · rw [ambWeight, ext_of_not_regular _ h, ext_of_not_regular _ h, Real.log_zero]
  have hsc : d.score E r z v γ = (d.weight E r γ)⁻¹ *
      fderiv ℝ (fun u => ambWeight E u γ) (sv (joinState r)) (Pi.single z v) := by
    classical
    rw [StepData.score, ite_eq_left hact]
    unfold jointJet jet
    rw [iteratedFDeriv_one_apply]
    simp only [Matrix.cons_val_fin_one]
    change fderiv ℝ (normalizedExtension
      ((fun r => Real.log (d.weight E r γ)) ∘ splitState)) (sv (joinState r)) _ = _
    rw [hlog, fderiv.log hd (by rw [hW]; exact hpos.ne'), hW]
    rfl
  rw [hsc, hW, mul_comm, mul_inv_cancel_left₀ hpos.ne']

end SigmaModel.HistoryScoreIdentity
