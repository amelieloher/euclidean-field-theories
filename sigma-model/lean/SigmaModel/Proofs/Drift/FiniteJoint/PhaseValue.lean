module

public import SigmaModel.Proofs.Drift.FiniteJoint.JointPhase
public import SigmaModel.Proofs.Drift.FiniteJoint.ObservationExact
public import SigmaModel.Proofs.Drift.FiniteJoint.Localization
import all SigmaModel.Proofs.Drift.Finite.PartitionJets
import SigmaModel.Proofs.Drift.FiniteJoint.Chart

/-! # Exact joint scaled exponent on the localized chart, L2217–2218 -/

public section

open scoped Matrix
namespace SigmaModel.DriftFiniteJoint

open DriftTorus DriftMeanCoordinates DriftFinite

private theorem graph_fine_value {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq (X ⊕ Y)] {j : Y} {d : ℕ} (z : JointField X Y j d) (g : ℝ)
    (hz : ‖g • z‖ ≤ 1) (x : X) :
    (pinnedGraphSpin (Sum.inr j) (pole d) (g • z) hz (.inl x) : Amb (d+1)) =
      driftChart (g • fineTangent z x) := by
  have h := fineTangent_graph (g • z) x
  rw [fineTangent_smul] at h
  exact h

private theorem graph_coarse_value {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq (X ⊕ Y)] {j : Y} {d : ℕ} (z : JointField X Y j d) (g : ℝ)
    (hz : ‖g • z‖ ≤ 1) (y : Y) :
    (pinnedGraphSpin (Sum.inr j) (pole d) (g • z) hz (.inr y) : Amb (d+1)) =
      driftChart (g • coarseTangent z y) := by
  have h := coarseTangent_graph (g • z) y
  rw [coarseTangent_smul] at h
  exact h

private theorem mean_square_on_joint_cap {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (q : Config (X ⊕ Y) (d+1)) (j : Y)
    (hsmall : pinnedSq (.inr j) (fun x => (q x : Amb (d+1))) < 1/64) (y : Y) :
    3/4 ≤ ‖jointMean Q (fun x => (q (.inl x) : Amb (d+1))) y‖ ^ 2 := by
  have hdist (x : X) : ‖(q (.inl x) : Amb (d+1)) - (q (.inr j) : Amb (d+1))‖ ≤ 1/8 := by
    let a := ‖(q (.inl x) : Amb (d+1)) - (q (.inr j) : Amb (d+1))‖
    have he : a ^ 2 < 1/64 := (chord_sq_le_pinned (Sum.inr j : X ⊕ Y)
      (fun x => (q x : Amb (d+1))) (.inl x)).trans_lt hsmall
    have ha : 0 ≤ a := norm_nonneg _
    change a ≤ 1/8
    nlinarith only [he, ha]
  have h := jointMean_close Q hQ hQ₀ (fun x => (q (.inl x) : Amb (d+1)))
    (q (.inr j) : Amb (d+1)) (1/8) hdist y
  have he := abs_norm_sub_norm_le (jointMean Q (fun x => (q (.inl x) : Amb (d+1))) y)
    (q (.inr j) : Amb (d+1))
  have hnorm : ‖(q (.inr j) : Amb (d+1))‖ = 1 := by simp
  rw [hnorm] at he
  have hnorm' : 7/8 ≤ ‖jointMean Q (fun x => (q (.inl x) : Amb (d+1))) y‖ := by
    linarith [(abs_le.mp (he.trans h)).1]
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (7/8 : ℝ)) hnorm' 2
  linarith

private theorem energy_on_joint_chart {s d : ℕ} [NeZero s]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (q : Config (Site s s) (d+1)) (u : Site s s → Amb d) (g t : ℝ)
    (hg : g^2 = t) (hu : ∀ x, g^2 * ‖u x‖^2 ≤ 1/4)
    (hq : ∀ x, (q x : Amb (d+1)) = driftChart (g • u x)) :
    driftFormalEnergy (Periods.square s s) Finset.univ κ a q t =
      t * scaledEnergy (Periods.square s s) κ a u 1 t := by
  have he (x : Site s s) : q x = driftChartSpin (g • u x) := by
    apply Subtype.ext
    rw [hq, chartSpin_val]
    have he : ‖g • u x‖ ^ 2 = g ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [hu x, norm_nonneg (g • u x)]
  rw [show q = fun x => driftChartSpin (g • u x) from funext he]
  rw [radialEnergy_chart hκ ha u t g hu, hg]
  congr 1
  simpa only [one_mul] using radialEnergy_eq_scaled (Periods.square s s) κ a u 1 t

private theorem discrepancy_on_joint_chart {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (Q : Matrix Y X ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (i : X)
    (q : X → Amb (d+1)) (v₀ : Y → Amb (d+1)) (u : X → Amb d) (v : Y → Amb d)
    (g t : ℝ) (hg : g^2 = t)
    (hu : ∀ x, g^2*‖u x‖^2 ≤ 1/4) (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (hq : ∀ x, q x = driftChart (g • u x)) (hq' : ∀ y, v₀ y = driftChart (g • v y))
    (hmean : ∀ y, 3/4 ≤ ‖∑ x, Q y x • driftChart (g • u x)‖ ^ 2) :
    jointDiscrepancy Q i q v₀ = t * scaledObservation Q u v t := by
  unfold jointDiscrepancy jointDirection jointMean
  simp_rw [hq, hq']
  have hn (y : Y) : (∑ x, Q y x • driftChart (g • u x)) ≠ 0 := by
    intro he
    have hh := hmean y
    rw [he, norm_zero] at hh
    norm_num at hh
  simp only [hn, ite_false]
  change driftChartDiscrepancy Q (g • u) (g • v) = _
  rw [observation_chart_exact Q hQ u v g hu hv hmean, hg]

theorem jointPhase_value {s : ℕ} [NeZero s] {Y : Type} [Fintype Y] [DecidableEq Y]
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (Q : Matrix Y (Site s s) ℝ) (hQ : ∀ y, ∑ x, Q y x = 1) (hQ₀ : ∀ y x, 0 ≤ Q y x)
    (i : Site s s) (j : Y) {d : ℕ} (z : JointField (Site s s) Y j d)
    {t : ℝ} (ht : 0 < t) (hz : ‖√t • z‖ ≤ 1)
    (hsmall : pinnedSq (Sum.inr j) (pinnedGraph (Sum.inr j) (pole d) (√t • z)) < 1/64) :
    let P := Periods.square s s
    let q := pinnedGraphSpin (Sum.inr j) (pole d) (√t • z) hz
    let U := driftFormalEnergy P Finset.univ κ a (fun x => q (.inl x)) t
    let D := jointDiscrepancy Q i (fun x => (q (.inl x) : Amb (d+1)))
      (fun y => (q (.inr y) : Amb (d+1)))
    scaledExponent (jointPhase P κ a Q) t z =
      -(U + D) / t + scaledArea (fineTangent z) t + scaledArea (coarseTangent z) t := by
  intro P q U D
  let u := fineTangent z
  let v := coarseTangent z
  let g := √t
  have hg : g ^ 2 = t := Real.sq_sqrt ht.le
  have hzsq : ‖g • z‖ ^ 2 = t * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hg]
  have hsmall' := (graph_pinnedSq_lower (Sum.inr j) (pole d) (g • z)).trans_lt hsmall
  rw [hzsq] at hsmall'
  have hu (x : Site s s) : g ^ 2 * ‖u x‖ ^ 2 ≤ 1/4 := by
    rw [hg]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (fineTangent_norm z x) 2) ht.le
    linarith
  have hv (y : Y) : g ^ 2 * ‖v y‖ ^ 2 ≤ 1/4 := by
    rw [hg]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (coarseTangent_norm z y) 2) ht.le
    linarith
  have hq (x : Site s s) : (q (.inl x) : Amb (d+1)) = driftChart (g • u x) :=
    graph_fine_value z g hz x
  have hq' (y : Y) : (q (.inr y) : Amb (d+1)) = driftChart (g • v y) :=
    graph_coarse_value z g hz y
  have hU : U = t * scaledEnergy P κ a u 1 t :=
    energy_on_joint_chart hκ ha (fun x => q (.inl x)) u g t hg hu hq
  have hmean (y : Y) : 3/4 ≤ ‖∑ x, Q y x • driftChart (g • u x)‖ ^ 2 := by
    have h := mean_square_on_joint_cap Q hQ hQ₀ q j hsmall y
    unfold jointMean at h
    simp_rw [hq] at h
    exact h
  have hD : D = t * scaledObservation Q u v t :=
    discrepancy_on_joint_chart Q hQ i (fun x => (q (.inl x) : Amb (d+1)))
      (fun y => (q (.inr y) : Amb (d+1))) u v g t hg hu hv hq hq' hmean
  rw [joint_scaledExponent, hU, hD]
  field_simp
  ring

theorem jointArea_density {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    {j : Y} {d : ℕ} (z : JointField X Y j d) {t : ℝ} (ht : 0 < t)
    (hsmall : t * ‖z‖ ^ 2 < 1/4) :
    (∏ x : FreeSites (Sum.inr j : X ⊕ Y), chartDensity (pole d) ((√t • z) x)) =
      Real.exp (scaledArea (fineTangent z) t + scaledArea (coarseTangent z) t) := by
  let o : X ⊕ Y := .inr j
  let e := pole d
  let L (x : X ⊕ Y) := areaLog (t * ‖extendTangent o e z x‖ ^ 2)
  have hl (x : X ⊕ Y) : t * ‖extendTangent o e z x‖ ^ 2 < 1/4 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (extendTangent_norm o e z x) 2) ht.le
    exact h.trans_lt hsmall
  have hclip (x : ℝ) (hx : x ≤ 1/4) : clipped x = x := by
    unfold clipped
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have he (x : FreeSites o) : chartDensity e ((√t • z) x) = Real.exp (-L x / 2) := by
    have hnorm : ‖(√t • z) x‖ ^ 2 = t * ‖z x‖ ^ 2 := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ht.le]
    have hx : t * ‖z x‖ ^ 2 < 1/4 := by
      simpa [extendTangent, x.property] using hl x.val
    have hz : ‖(√t • z) x‖ < 1 := by nlinarith [norm_nonneg ((√t • z) x)]
    have hp : 0 < 1 - t * ‖z x‖ ^ 2 := by linarith
    unfold chartDensity L areaLog
    rw [ite_eq_left hz, hnorm, extendTangent, dite_eq_left x.property, hclip _ hx.le,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [show (∏ x : FreeSites o, chartDensity e ((√t • z) x)) =
      ∏ x : FreeSites o, Real.exp (-L x/2) from Finset.prod_congr rfl (fun x _ => he x),
    ← Real.exp_sum]
  congr 1
  have hL : L o = 0 := by simp [L, areaLog, clipped]
  have hsum : (∑ x, L x) = ∑ x : FreeSites o, L x := by
    rw [Fintype.sum_eq_add_sum_subtype_ne L o, hL, zero_add]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← hsum, Fintype.sum_sum_type]
  unfold scaledArea fineTangent coarseTangent
  simp only [LinearIsometryEquiv.norm_map, L, o, e]
  ring

theorem jointArea_bound {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    {j : Y} {d : ℕ} (z : JointField X Y j d) {t : ℝ} (ht : 0 < t)
    (hsmall : t * ‖z‖ ^ 2 < 1/4) :
    scaledArea (fineTangent z) t + scaledArea (coarseTangent z) t ≤
      (Fintype.card X + Fintype.card Y : ℝ) * (t * ‖z‖ ^ 2) := by
  have h (w : Amb d) (hw : ‖w‖ ≤ ‖z‖) : -areaLog (t * ‖w‖ ^ 2) / 2 ≤ t * ‖z‖ ^ 2 := by
    let x := t * ‖w‖ ^ 2
    have hx₀ : 0 ≤ x := by dsimp [x]; positivity
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) ht.le
    have hx' : x < 1/4 := hx.trans_lt hsmall
    have hp : 0 < 1-x := by linarith
    have hclip : clipped x = x := by
      unfold clipped
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    change -areaLog x / 2 ≤ _
    rw [areaLog, hclip, ← Real.log_inv]
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    have he' : (1 - x)⁻¹ - 1 ≤ 2*x := by
      rw [inv_eq_one_div, sub_le_iff_le_add]
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_nonneg hx₀ (show 0 ≤ 1 - 2*x by linarith)]
    exact (div_le_div_of_nonneg_right (he.trans he') (by norm_num)).trans (by linarith)
  unfold scaledArea
  simp only [← Finset.sum_neg_distrib, Finset.sum_div]
  calc
    _ ≤ (∑ _ : X, t * ‖z‖ ^ 2) + ∑ _ : Y, t * ‖z‖ ^ 2 :=
      add_le_add (Finset.sum_le_sum fun x _ => h _ (fineTangent_norm z x))
        (Finset.sum_le_sum fun y _ => h _ (coarseTangent_norm z y))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SigmaModel.DriftFiniteJoint
