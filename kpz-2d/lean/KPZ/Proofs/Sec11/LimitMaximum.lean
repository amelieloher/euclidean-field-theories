module

import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Common.Growth
public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Sec11.LimitMaximum.Anchor
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec11.Units.Scale
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Maps.Proper.Basic

/-! # The fixed-time maxima of Theorem 11.1

The two variational identities use the same compact-ball argument. Tightness
of the prelimit maximizing radii also provides attainment in the limit.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

private theorem open_test_bound
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {A : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [HasOuterApproxClosed A] {X : ∀ n, Ω n → A} {Y : Ω' → A}
    (h : TendstoInDistribution X atTop Y P Q) {U : Set A} (hU : IsOpen U)
    {b : ℝ≥0∞} (hb : ∀ᶠ n in atTop, P n (X n ⁻¹' U) ≤ b) :
    Q (Y ⁻¹' U) ≤ b := by
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hU
  change Q.map Y U ≤ liminf (fun n => (P n).map (X n) U) atTop at hh
  simp only [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hU.measurableSet,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hU.measurableSet] at hh
  exact hh.trans (liminf_le_of_frequently_le' hb.frequently)

private def badComparison {A E : Type} (D : Set E)
    (value : A → E → ℝ) (score : A → E → Plane → ℝ) (R ε : ℝ) : Set A :=
  {a | ∃ e ∈ D, (∃ z, value a e + ε < score a e z) ∨
    (∀ z : Plane, ‖z‖ ≤ R → score a e z + ε < value a e)}

private theorem badComparison_open {A E : Type} [TopologicalSpace A] {D : Set E}
    {value : A → E → ℝ} {score : A → E → Plane → ℝ}
    (hv : ∀ e, Continuous fun a => value a e)
    (hs : ∀ e, Continuous fun p : A × Plane => score p.1 e p.2)
    (R ε : ℝ) : IsOpen (badComparison D value score R ε) := by
  let K := Metric.closedBall (0 : Plane) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hl (e : E) : IsOpen {a | ∀ z : Plane, ‖z‖ ≤ R → score a e z + ε < value a e} := by
    let C : Set (A × K) := {p | value p.1 e ≤ score p.1 e p.2 + ε}
    have hc : IsClosed C := isClosed_le ((hv e).comp continuous_fst)
      (((hs e).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).add
        continuous_const)
    have heq : {a | ∀ z : Plane, ‖z‖ ≤ R → score a e z + ε < value a e} =
        (Prod.fst '' C)ᶜ := by
      ext a
      constructor
      · intro ha hmem
        obtain ⟨⟨a', z⟩, hz, rfl⟩ := hmem
        exact (not_le_of_gt (ha z (by simpa only [K, Metric.mem_closedBall, dist_zero_right]
          using z.property))) hz
      · intro ha z hz
        by_contra! hle
        have hzK : z ∈ K := by simpa only [K, Metric.mem_closedBall, dist_zero_right]
        exact ha ⟨(a, ⟨z, hzK⟩), hle, rfl⟩
    rw [heq]
    exact (isClosedMap_fst_of_compactSpace C hc).isOpen_compl
  rw [show badComparison D value score R ε =
      ⋃ e ∈ D, (⋃ z, {a | value a e + ε < score a e z}) ∪
        {a | ∀ z : Plane, ‖z‖ ≤ R → score a e z + ε < value a e} by
    ext a
    simp [badComparison]]
  exact isOpen_iUnion fun e => isOpen_iUnion fun _ =>
    (isOpen_iUnion fun z => isOpen_lt ((hv e).add continuous_const)
      ((hs e).comp (continuous_id.prodMk continuous_const) :
        Continuous fun a => score a e z)).union (hl e)

private theorem attained_of_limit
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {A E : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [HasOuterApproxClosed A] {X : ∀ n, Ω n → A} {Y : Ω' → A}
    (h : TendstoInDistribution X atTop Y P Q) (D : Set E)
    (value : A → E → ℝ) (score : A → E → Plane → ℝ)
    (hv : ∀ e, Continuous fun a => value a e)
    (hs : ∀ e, Continuous fun p : A × Plane => score p.1 e p.2)
    (M : ℝ) (hM : 1 ≤ M) {N : ∀ n, Ω n → ℝ} {err : ∀ n, Ω n → ℝ≥0∞}
    (hN : IsBoundedInProbability P N) (herr : ErrorsTendToZero P err)
    (hmax : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, ∀ e ∈ D,
      ∃ m : ℝ, (∀ z, score (X n ω) e z ≤ m) ∧
        (∃ z, ‖z‖ < M + N n ω ∧ score (X n ω) e z = m) ∧
        ENNReal.ofReal |value (X n ω) e - m| ≤ err n ω) :
    ∀ᵐ ω ∂Q, ∀ e ∈ D, IsAttainedMax (score (Y ω) e) (value (Y ω) e) := by
  let B := badComparison D value score
  have hop := badComparison_open (D := D) hv hs
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  have hb' := ENNReal.half_pos hb.ne'
  have ht := hN.2.eventually (gt_mem_nhds hb')
  obtain ⟨r, hr⟩ := (eventually_ge_atTop (0 : ℝ) |>.and ht).exists
  have htail : ∀ᶠ n in atTop, P n {ω | r < N n ω} < b / 2 :=
    eventually_lt_of_limsup_lt (show limsup (fun n => P n {ω | r < N n ω}) atTop < b / 2
      from hr.2) (by isBoundedDefault)
  have htest (ε : ℝ) (hε : 0 < ε) : Q (Y ⁻¹' B (M + r) ε) ≤ b := by
    apply open_test_bound h (hop _ _)
    have he := (herr.2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).eventually
      (gt_mem_nhds hb')
    filter_upwards [hmax, htail, he] with n hn htailn hen
    have hsub : ∀ᵐ ω ∂P n, ω ∈ X n ⁻¹' B (M + r) ε →
        ω ∈ {ω | r < N n ω} ∪ {ω | ENNReal.ofReal ε < err n ω} := by
      filter_upwards [hn] with ω hω hbad
      by_contra hgood
      have hnr : N n ω ≤ r := le_of_not_gt fun hh => hgood (Or.inl hh)
      have her : err n ω ≤ ENNReal.ofReal ε := le_of_not_gt fun hh => hgood (Or.inr hh)
      obtain ⟨e, heD, he⟩ := hbad
      obtain ⟨m, hm, ⟨z, hz, hzm⟩, hgap⟩ := hω e heD
      have ha := abs_le.mp ((ENNReal.ofReal_le_ofReal_iff hε.le).mp (hgap.trans her))
      rcases he with ⟨w, hw⟩ | he
      · linarith only [hm w, hw, ha.1]
      · have hh := he z (hz.le.trans (add_le_add_right hnr M))
        linarith only [hh, hzm, ha.2]
    exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
      ((add_le_add htailn.le hen.le).trans_eq (ENNReal.add_halves b)))
  let gap (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let U (n : ℕ) := Y ⁻¹' B (M + r) (gap n)
  have hmono : Monotone U := by
    intro i j hij ω hω
    have hg : gap j ≤ gap i := by
      dsimp [gap]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    obtain ⟨e, he, h⟩ := hω
    refine ⟨e, he, ?_⟩
    rcases h with ⟨z, hz⟩ | h
    · exact Or.inl ⟨z, (add_le_add_right hg _).trans_lt hz⟩
    · exact Or.inr fun z hz => (add_le_add_right hg _).trans_lt (h z hz)
  have hcover : Y ⁻¹' B (M + r) 0 ⊆ ⋃ n, U n := by
    intro ω hω
    obtain ⟨e, he, h⟩ := hω
    rcases h with ⟨z, hz⟩ | h
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < score (Y ω) e z - value (Y ω) e by
        linarith only [hz])
      exact mem_iUnion.mpr ⟨n, e, he, Or.inl ⟨z, by dsimp [gap]; linarith only [hn]⟩⟩
    · let K := Metric.closedBall (0 : Plane) (M + r)
      have hK : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith [hr.1])⟩
      obtain ⟨z, hz, hmaxz⟩ := (isCompact_closedBall _ _).exists_isMaxOn hK
        ((hs e).comp ((continuous_const (y := Y ω)).prodMk continuous_id)).continuousOn
      have hz' : ‖z‖ ≤ M + r := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hz
      have hgap := h z hz'
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < value (Y ω) e - score (Y ω) e z by
        linarith only [hgap])
      refine mem_iUnion.mpr ⟨n, e, he, Or.inr fun w hw => ?_⟩
      have hzw := hmaxz (show w ∈ K by simpa only [K, Metric.mem_closedBall, dist_zero_right])
      change score (Y ω) e w ≤ score (Y ω) e z at hzw
      dsimp [gap]
      linarith only [hn, hzw]
  have hbound : Q (Y ⁻¹' B (M + r) 0) ≤ b := by
    refine (measure_mono hcover).trans ?_
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => htest _ (by dsimp [gap]; positivity)
  refine (measure_mono ?_).trans hbound
  intro ω hω
  by_contra hgood
  apply hω
  intro e he
  have hupper (z : Plane) : score (Y ω) e z ≤ value (Y ω) e := by
    by_contra! hz
    exact hgood ⟨e, he, Or.inl ⟨z, by simpa only [add_zero]⟩⟩
  refine ⟨hupper, ?_⟩
  by_contra! hnone
  exact hgood ⟨e, he, Or.inr fun z _ => by
    rw [add_zero]
    exact lt_of_le_of_ne (hupper z) (hnone z)⟩

private theorem eventual_slice {η : Mollifier} {Cw : ℝ} {S : ℕ → KernelScale Cw}
    (hS : IsJointScaling η S) (st : OrderedTimes) :
    ∀ᶠ n in atTop, ∀ ω x y, (S n).continuousSlice η st ω (x, y) =
      (S n).landscape η st.1.1 st.1.2 x y ω := by
  have ht := (Units.time_mul_tendsto hS (sub_pos.mpr st.2)).eventually_ge_atTop 2
  filter_upwards [ht] with n hn ω x y
  exact KPZ.fixedTimes_continuousSlice_apply (S n) st (by simpa only [mul_comm] using hn) ω x y

/-- Step 3 of the proof of Theorem 11.1, at deterministic times. -/
public theorem strong_limit_fixed_time_maximum_holds_of (h : scaled_height_estimates.Stmt) :
    strong_limit_fixed_time_maximum.Stmt := by
  intro η Cw hw Ω _ Q _ Z hZ
  obtain ⟨S, hS⟩ := hZ
  let B := fun n => (S n).toKernelScale
  obtain ⟨δ, cs, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hw
  obtain ⟨_, _, hK⟩ := scaled_kernel_estimates_holds η Cw δ cs G hw hG 1 1
    le_rfl zero_lt_one le_rfl
  obtain ⟨_, _, hH⟩ := h η Cw δ cs G hw hG 1 le_rfl
  refine ⟨strongLimitAlong_ae_height_at_origin Q hS, ?_, ?_⟩
  · intro s u t hsu hut
    let st : OrderedTimes := ⟨(s, t), hsu.trans hut⟩
    let su : OrderedTimes := ⟨(s, u), hsu⟩
    let ut : OrderedTimes := ⟨(u, t), hut⟩
    let times : Fin 3 → OrderedTimes := ![st, su, ut]
    let value (a : (Fin 3 → KernelSlice) × (Fin 0 → Height)) (e : Plane × Plane) :=
      a.1 0 e
    let score (a : (Fin 3 → KernelSlice) × (Fin 0 → Height)) (e : Plane × Plane) (z : Plane) :=
      a.1 1 (e.1, z) + a.1 2 (z, e.2)
    have hlim := hS.2.2 3 0 times Fin.elim0
    have hball (k : ℕ) :
        ∀ᵐ ω ∂Q, ∀ x y : Plane, ‖x‖ < (k : ℝ) + 1 → ‖y‖ < (k : ℝ) + 1 →
          IsAttainedMax
            (fun z => landscapeValue (Z ω).1 s u hsu x z + landscapeValue (Z ω).1 u t hut z y)
            (landscapeValue (Z ω).1 s t (hsu.trans hut) x y) := by
      let M : ℝ := k + 1
      have hM : 1 ≤ M := by dsimp [M]; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      obtain ⟨N, hN, hmax, herr⟩ := (hK B hS.1).2.1 M s u t hM hsu hut
      have hh := attained_of_limit hlim {e : Plane × Plane | ‖e.1‖ < M ∧ ‖e.2‖ < M}
        value score (fun _ => by dsimp [value]; fun_prop)
        (fun _ => by dsimp [score]; fun_prop) M hM hN herr ?_
      · filter_upwards [hh] with ω hω x y hx hy
        exact hω (x, y) ⟨hx, hy⟩
      · filter_upwards [hmax, eventual_slice hS.1 st, eventual_slice hS.1 su,
          eventual_slice hS.1 ut] with n hn hst hsu' hut'
        filter_upwards [hn] with ω hω e he
        obtain ⟨hm, hloc⟩ := hω.2 e.1 e.2 he.1 he.2
        obtain ⟨z, hz⟩ := hm.2
        refine ⟨⨆ w, (B n).landscape η s u e.1 w ω + (B n).landscape η u t w e.2 ω,
          ?_, ⟨z, hloc z hz, ?_⟩, ?_⟩
        · intro w
          change (B n).continuousSlice η su ω (e.1, w) +
            (B n).continuousSlice η ut ω (w, e.2) ≤ _
          rw [hsu', hut']
          exact hm.1 w
        · change (B n).continuousSlice η su ω (e.1, z) +
            (B n).continuousSlice η ut ω (z, e.2) = _
          rw [hsu', hut']
          exact hz
        · change ENNReal.ofReal |(B n).continuousSlice η st ω e - _| ≤ _
          rw [show e = (e.1, e.2) from rfl, hst]
          exact le_iSup_of_le e.1 (le_iSup_of_le e.2 (le_iSup_of_le he le_rfl))
    filter_upwards [ae_all_iff.mpr hball] with ω hω
    intro x y
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
    exact hω k x y ((le_max_left ..).trans_lt (by linarith)) ((le_max_right ..).trans_lt (by linarith))
  · intro s t hst
    let st : OrderedTimes := ⟨(s, t), hst⟩
    let heightTimes : Fin 2 → ℝ := ![s, t]
    let value (a : (Fin 1 → KernelSlice) × (Fin 2 → Height)) (y : Plane) := a.2 1 y
    let score (a : (Fin 1 → KernelSlice) × (Fin 2 → Height)) (y z : Plane) :=
      a.2 0 z + a.1 0 (z, y)
    have hlim := hS.2.2 1 2 (fun _ => st) heightTimes
    have hball (k : ℕ) :
        ∀ᵐ ω ∂Q, ∀ y : Plane, ‖y‖ < (k : ℝ) + 1 →
          IsAttainedMax (fun z => (Z ω).2 (s, z) + landscapeValue (Z ω).1 s t hst z y)
            ((Z ω).2 (t, y)) := by
      let M : ℝ := k + 1
      have hM : 1 ≤ M := by dsimp [M]; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      obtain ⟨N, hN, hmax, herr⟩ := (hH S hS.1).2.2.2.2 M s t hM hst
      have hh := attained_of_limit hlim {y : Plane | ‖y‖ < M} value score
        (fun _ => by dsimp [value]; fun_prop) (fun _ => by dsimp [score]; fun_prop)
        M hM hN herr ?_
      · exact hh
      · filter_upwards [hmax, eventual_slice hS.1 st] with n hn hs'
        filter_upwards [hn] with ω hω y hy
        obtain ⟨hm, hloc⟩ := hω.2 y hy
        obtain ⟨z, hz⟩ := hm.2
        refine ⟨⨆ w, (S n).heightSlice s ω w + (B n).landscape η s t w y ω,
          ?_, ⟨z, hloc z hz, ?_⟩, ?_⟩
        · intro w
          change (S n).heightSlice s ω w + (B n).continuousSlice η st ω (w, y) ≤ _
          rw [hs']
          exact hm.1 w
        · change (S n).heightSlice s ω z + (B n).continuousSlice η st ω (z, y) = _
          rw [hs']
          exact hz
        · exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
    filter_upwards [ae_all_iff.mpr hball] with ω hω
    intro y
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    exact hω k y (by linarith)

end KPZ.Foundations
