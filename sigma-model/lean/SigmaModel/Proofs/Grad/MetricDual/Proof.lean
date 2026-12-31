module

public import SigmaModel.Statements.Grad.Metric
public import SigmaModel.Proofs.Grad.MetricDual.UnitSublevel
public import Mathlib.Topology.Order.Compact
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# GradMetricDual

The metric of P2:L3301–3310 is quadratic in the velocity. Its squared dual at
P2:L3499–3501 is the supremum over the tangent unit sublevel.
-/

public section

open SigmaModel.Compact SigmaModel.Grad

namespace SigmaModel.GradMetricDual

private theorem norm_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem metric_smul {R n : ℕ} [NeZero R] (K : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) n)
    (c : ℝ) (v : Site R R → Amb n) :
    metric K W q (c • v) = c ^ 2 * metric K W q v := by
  have area_smul (u s : Amb n) : area (c • u) s = c ^ 2 * area u s := by
    rw [area, area, norm_smul_sq, real_inner_smul_left]
    ring
  have edge_smul (x y : Site R R) :
      (if siteDist x y = 1 then
        ‖Bg.spinProj (q x : Amb n) (c • v y - c • v x)‖ ^ 2 else 0) =
      c ^ 2 * (if siteDist x y = 1 then
        ‖Bg.spinProj (q x : Amb n) (v y - v x)‖ ^ 2 else 0) := by
    split_ifs
    · simp only [← smul_sub, Bg.ZonalWeighted.proj_smul, norm_smul_sq]
    · rw [mul_zero]
  simp only [metric, pairForm, edgeForm, projectedEdge, chordForm, edge_smul,
    Pi.smul_apply, norm_smul_sq, area_smul]
  simp_rw [← mul_assoc, mul_comm _ (c ^ 2), mul_assoc, ← Finset.mul_sum]
  ring

private theorem continuous_metric {R n : ℕ} [NeZero R] (K : ℝ)
    (W : Matrix (Site R R) (Site R R) ℝ) :
    Continuous (fun z : Config (Site R R) n × (Site R R → Amb n) => metric K W z.1 z.2) := by
  classical
  have hq (x : Site R R) :
      Continuous (fun z : Config (Site R R) n × (Site R R → Amb n) =>
        (z.1 x : Amb n)) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  have hv (x : Site R R) :
      Continuous (fun z : Config (Site R R) n × (Site R R → Amb n) => z.2 x) :=
    (continuous_apply x).comp continuous_snd
  unfold metric
  refine (((continuous_finsetSum _ fun x _ => ((hv x).norm.pow 2).const_mul _).add
    ?_).add (Continuous.const_mul ?_ K)).add ?_
  · unfold pairForm area
    refine (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_).div_const _
    have hd := (hq y).sub (hq x)
    exact (((hv x).norm.pow 2).mul (hd.norm.pow 2) |>.sub
      (((hv x).inner (𝕜 := ℝ) hd).pow 2)).const_mul _
  · unfold edgeForm projectedEdge
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    by_cases h : siteDist x y = 1
    · simp only [ite_eq_left h, Bg.spinProj]
      have hd := (hv y).sub (hv x)
      exact (hd.sub (((hq x).inner (𝕜 := ℝ) hd).smul (hq x))).norm.pow 2
    · simp only [ite_eq_right h]
      exact continuous_const
  · unfold chordForm edgeVariation Bg.ambientConfig
    refine continuous_finsetSum _ fun x _ => ?_
    have hd : Continuous (fun z : Config (Site R R) n × (Site R R → Amb n) =>
        ∑ y, if siteDist x y = 1 then ‖(z.1 y : Amb n) - (z.1 x : Amb n)‖ ^ 2 else 0) := by
      refine continuous_finsetSum _ fun y _ => ?_
      by_cases h : siteDist x y = 1
      · simp only [ite_eq_left h]
        exact ((hq y).sub (hq x)).norm.pow 2
      · simp only [ite_eq_right h]
        exact continuous_const
    exact (hd.sqrt.rpow_const fun _ => Or.inr (by norm_num [Compact.p])).mul
      ((hv x).norm.pow 2)

private theorem tangent_smul {X : Type*} {n : ℕ} {q : Config X n} {v : X → Amb n}
    (hv : Tangent q v) (c : ℝ) : Tangent q (c • v) := by
  intro x
  simp [Pi.smul_apply, inner_smul_right, hv x]

private theorem component_sq_le_countSq {X : Type*} [Fintype X] {n : ℕ}
    (v : X → Amb n) (x : X) : ‖v x‖ ^ 2 ≤ countSq v :=
  Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)

private theorem countSq_pos {X : Type*} [Fintype X] {n : ℕ} {v : X → Amb n}
    (hv : v ≠ 0) : 0 < countSq v := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  exact (pow_pos (norm_pos_iff.mpr hx) 2).trans_le (component_sq_le_countSq v x)

private theorem dual_properties {R n : ℕ} [NeZero R] {K κ : ℝ} (hκ : 0 < κ)
    {W : Matrix (Site R R) (Site R R) ℝ} {q : Config (Site R R) n}
    (ξ : (Site R R → Amb n) →L[ℝ] ℝ)
    (hM : ∀ v, Tangent q v → κ * countSq v ≤ metric K W q v)
    (hB : BddAbove (dualSet q (metric K W q) ξ.toLinearMap)) :
    let M := metric K W q
    let P := dualSq q M ξ.toLinearMap
    0 ≤ P ∧
    P = sSup {a | ∃ v, Tangent q v ∧ v ≠ 0 ∧ a = (ξ v)^2 / M v} ∧
    (∀ v, Tangent q v → (ξ v)^2 ≤ P * M v) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ v, Tangent q v → (ξ v)^2 ≤ C * M v) → P ≤ C) := by
  let M := metric K W q
  let D := dualSet q M ξ.toLinearMap
  let S : Set ℝ := {a | ∃ v, Tangent q v ∧ v ≠ 0 ∧ a = (ξ v)^2 / M v}
  change 0 ≤ sSup D ∧ sSup D = sSup S ∧
    (∀ v, Tangent q v → (ξ v)^2 ≤ sSup D * M v) ∧ _
  have hpos (v) (hv : Tangent q v) (hn : v ≠ 0) : 0 < M v :=
    (mul_pos hκ (countSq_pos hn)).trans_le (hM v hv)
  have hzero : M 0 = 0 := by
    simpa using (metric_smul K W q 0 (0 : Site R R → Amb n))
  have hDzero : 0 ∈ D := ⟨0, by intro x; simp, hzero.trans_le zero_le_one, by simp⟩
  have hP : 0 ≤ sSup D := le_csSup hB hDzero
  have hratio (v) (hv : Tangent q v) (hn : v ≠ 0) : (ξ v)^2 / M v ∈ D := by
    have hm := hpos v hv hn
    let c := (Real.sqrt (M v))⁻¹
    have hc : c ^ 2 = (M v)⁻¹ := by
      change ((Real.sqrt (M v))⁻¹)^2 = (M v)⁻¹
      rw [inv_pow, Real.sq_sqrt hm.le]
    refine ⟨c • v, tangent_smul hv c, ?_, ?_⟩
    · calc
        M (c • v) = c ^ 2 * M v := metric_smul K W q c v
        _ ≤ 1 := by rw [hc, inv_mul_cancel₀ hm.ne']
    · change (ξ v)^2 / M v = (ξ (c • v))^2
      rw [map_smul, smul_eq_mul, mul_pow, hc, div_eq_inv_mul]
  have hSD : S ⊆ D := by
    rintro _ ⟨v, hv, hn, rfl⟩
    exact hratio v hv hn
  have hbound (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ v, Tangent q v → (ξ v)^2 ≤ C * M v) : sSup D ≤ C := by
    refine csSup_le ⟨0, hDzero⟩ ?_
    rintro _ ⟨v, hv, hMv, rfl⟩
    exact (h v hv).trans (mul_le_of_le_one_right hC hMv)
  refine ⟨hP, ?_, ?_, hbound⟩
  · apply le_antisymm
    · have hS : 0 ≤ sSup S := by
        by_cases hs : S.Nonempty
        · obtain ⟨_, v, hv, hn, rfl⟩ := hs
          have hnon : 0 ≤ (ξ v)^2 / M v := div_nonneg (sq_nonneg _) (hpos v hv hn).le
          exact hnon.trans (le_csSup (hB.mono hSD) ⟨v, hv, hn, rfl⟩)
        · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
      refine hbound _ hS fun v hv => ?_
      by_cases hn : v = 0
      · simp [hn, hzero]
      · exact (div_le_iff₀ (hpos v hv hn)).mp (le_csSup (hB.mono hSD) ⟨v, hv, hn, rfl⟩)
    · by_cases hs : S.Nonempty
      · exact csSup_le_csSup hB hs hSD
      · simpa only [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty] using hP
  · intro v hv
    by_cases hn : v = 0
    · simp [hn, hzero]
    · exact (div_le_iff₀ (hpos v hv hn)).mp (le_csSup hB (hratio v hv hn))

private theorem unitSublevel_image {R n : ℕ} [NeZero R] {τ K κ : ℝ} (hκ : 0 < κ)
    {W : Matrix (Site R R) (Site R R) ℝ}
    (hM : ∀ (q : Config (Site R R) n), q ∈ chart τ → ∀ v, Tangent q v →
      κ * countSq v ≤ metric K W q v) :
    ∃ N : Config (Site R R) n × (Site R R → Amb n) → (Site R R → Amb n),
      Continuous N ∧ ∀ q ∈ chart τ,
      (fun v => N (q, v)) '' Metric.closedBall 0 (Real.sqrt κ⁻¹) =
        {v | Tangent q v ∧ metric K W q v ≤ 1} := by
  let A := Config (Site R R) n
  let V := Site R R → Amb n
  let proj : A × V → V := fun p x => Bg.spinProj (p.1 x : Amb n) (p.2 x)
  have hproj : Continuous proj := by
    refine continuous_pi fun x => ?_
    have hq : Continuous (fun p : A × V => (p.1 x : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    have hv : Continuous (fun p : A × V => p.2 x) :=
      (continuous_apply x).comp continuous_snd
    exact hv.sub ((hq.inner (𝕜 := ℝ) hv).smul hq)
  apply exists_continuous_unitSublevel_image (proj := proj)
    (T := fun q => {v | Tangent q v}) hproj (continuous_metric K W)
    (fun q v c => metric_smul K W q c v)
  · exact fun _ _ _ hv c => tangent_smul hv c
  · intro q _ v _ x
    exact Bg.ZonalWeighted.height_proj (q x) (v x)
  · intro q hq v hv hm
    refine ⟨?_, funext fun x => ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro x
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (inv_nonneg.mpr hκ.le), ← one_div, le_div_iff₀ hκ, mul_comm]
      exact (mul_le_mul_of_nonneg_left (component_sq_le_countSq v x) hκ.le).trans
        ((hM q hq v hv).trans hm)
    · change Bg.spinProj (q x : Amb n) (v x) = v x
      simp [Bg.spinProj, hv x]

theorem proof : GradMetricDual.Stmt := by
  intro R n _ τ K κ hκ W hM
  let A := Config (Site R R) n
  let V := Site R R → Amb n
  let B : Set V := Metric.closedBall 0 (Real.sqrt κ⁻¹)
  obtain ⟨N, hN, hNimage⟩ := unitSublevel_image hκ hM
  let F : (A × (V →L[ℝ] ℝ)) → V → ℝ := fun p v => (p.2 (N (p.1, v)))^2
  have hF : Continuous (Function.uncurry F) :=
    ((continuous_snd.comp continuous_fst).clm_apply
      (hN.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).pow 2
  have hD (q : A) (hq : q ∈ chart τ) (ξ : V →L[ℝ] ℝ) :
      dualSet q (metric K W q) ξ.toLinearMap = F (q, ξ) '' B := by
    suffices F (q, ξ) '' B = (fun v => (ξ v)^2) '' ((fun v => N (q, v)) '' B) by
      rw [this, hNimage q hq]
      ext a
      exact ⟨fun ⟨v, hv, hm, ha⟩ => ⟨v, ⟨hv, hm⟩, ha.symm⟩,
        fun ⟨v, ⟨hv, hm⟩, ha⟩ => ⟨v, hv, hm, ha.symm⟩⟩
    rw [Set.image_image]
  have hB : IsCompact B := isCompact_closedBall _ _
  constructor
  · intro q hq ξ
    have hbdd : BddAbove (dualSet q (metric K W q) ξ.toLinearMap) := by
      rw [hD q hq ξ]
      exact (hB.image (hF.comp (continuous_const.prodMk continuous_id))).bddAbove
    exact ⟨hbdd, dual_properties hκ ξ (hM q hq) hbdd⟩
  · refine (hB.continuous_sSup (f := F) hF).continuousOn.congr ?_
    intro p hp
    exact congrArg sSup (hD p.1 hp.1 p.2)

end SigmaModel.GradMetricDual


