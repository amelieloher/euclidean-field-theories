module

public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Moments
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Statements.FormCalc.Subdivision
import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! # Conditional child averaging for `CostHigherSpatialRecurrence` (L4753–L4756, L4776). -/

public section

open MeasureTheory

namespace SigmaModel.CostTuples

private theorem supported_rotation_pair {n R : ℕ} (β h : ℝ) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (f : Site R R → ℝ) (hf : ∀ x ∈ Q, f x = 1) :
    FormCalc.boxPair (𝕜 := ℝ) β h Q (FormCalc.rotArr f fun _ => A) η =
      FormCalc.boxPair (𝕜 := ℝ) β h Q (FormCalc.rotArr (fun _ => 1) fun _ => A) η := by
  have harr : FormCalc.boxArr Q (FormCalc.rotArr f fun _ => A) η =
      FormCalc.boxArr Q (FormCalc.rotArr (fun _ => 1) fun _ => A) η := by
    funext q J
    simp [FormCalc.boxArr, FormCalc.rotArr, FormCalc.oneArr, hf _ (J 0).1.property]
  simp [FormCalc.boxPair, FormCalc.boxCls, harr]

private theorem trace_subdivision (boxCost : FormCalc.BoxCost.Stmt)
    (costSub : FormCalc.CostSub.Stmt) {n R m v : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (hv : 0 < v) (hR : v * m ≤ R) {β h h' : ℝ} (hβ : 0 < β) (hh' : 0 < h') (hh : h' ≤ h)
    (a : Site R R) (η : Config (Site R R) n) :
    let Q := square a (v * m)
    FormCalc.traceRatio β h a (v * m) η ≤
      ∫ q, ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m × Fin m,
        FormCalc.traceRatio β h' (childSquareCorner a v i) v (glue Q q η) ∂condLaw β Q η := by
  classical
  dsimp only
  let Q := square a (v * m)
  let I := Fin m × Fin m
  let E (i : I) := square (childSquareCorner a v i) v
  obtain ⟨hsub, hdisj, hcover⟩ := child_squares hR hv a
  let f (x : Site R R) : ℝ := if x ∈ Q then 1 else 0
  have hf (x : Site R R) (hx : x ∈ Q) : f x = 1 := by simp [f, hx]
  have hQ : Q.Nonempty :=
    ⟨squareCorner a 0 0, mem_square_coords.mpr
      ⟨0, Nat.mul_pos hv hm, 0, Nat.mul_pos hv hm, rfl⟩⟩
  have hEc (i : I) : ((E i).card : ℝ) = (v : ℝ) ^ 2 := by
    rw [square_card _ (by
      exact (Nat.le_mul_of_pos_right v hm).trans hR)]
    norm_cast
  have hQc : (Q.card : ℝ) = (v : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    rw [square_card _ hR]
    push_cast
    ring
  let P := planes n
  let A (p : Fin n × Fin n) := planeGen p.1 p.2
  have hskew (p) : (A p).transpose = -A p := by
    simp [A, planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  let K (i : I) (p : Fin n × Fin n) (q : Config Q n) :=
    rotCost (condLaw β (E i) (glue Q q η)) (β / h' ^ 2) (A p)
  have hp (p : Fin n × Fin n) : (∀ i, Integrable (K i p) (condLaw β Q η)) ∧
      (Q.card : ℝ) * rotCost (condLaw β Q η) (β / h ^ 2) (A p) ≤
        ∑ i : I, (v : ℝ) ^ 2 * ∫ q, K i p q ∂condLaw β Q η := by
    have hC := costSub n R R (by omega) β h hβ (hh'.trans_le hh) Q η I E hdisj hsub
      (fun _ => h') (fun _ => 1) (fun _ => ⟨hh', hh⟩) f (fun i x hx => hf _ ((hsub i).1 hx))
      (fun x hx => by
        have h : x ∉ Q := fun hQx => (hcover x hQx).elim fun i hi => hx i hi
        simp [f, h]) (A p) (hskew p)
    have hB := (boxCost n R R (by omega) β h hβ (hh'.trans_le hh) Q hQ η (A p) (hskew p)).2.1
    refine ⟨hC.1, ?_⟩
    rw [hB, ← supported_rotation_pair β h Q η (A p) f hf]
    simpa only [K, one_pow, one_mul, hEc] using hC.2
  have hs :
      (Q.card : ℝ) * (∑ p ∈ P, rotCost (condLaw β Q η) (β / h ^ 2) (A p)) ≤
        ∑ i : I, (v : ℝ) ^ 2 * ∫ q, ∑ p ∈ P, K i p q ∂condLaw β Q η := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ P, ∑ i : I, (v : ℝ) ^ 2 * ∫ q, K i p q ∂condLaw β Q η :=
        Finset.sum_le_sum fun p _ => (hp p).2
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum P fun p _ => (hp p).1 i, Finset.mul_sum]
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hvr : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [hQc, mul_assoc, ← Finset.mul_sum] at hs
  have he := le_of_mul_le_mul_left hs (pow_pos hvr 2)
  have htrace :
      FormCalc.traceRatio β h a (v * m) η * (m : ℝ) ^ 2 ≤
        ∑ i : I, ∫ q, FormCalc.traceRatio β h' (childSquareCorner a v i) v (glue Q q η)
          ∂condLaw β Q η := by
    have hnrm := div_le_div_of_nonneg_right he hd.le
    simp only [FormCalc.traceRatio, traceCost, div_eq_mul_inv]
    simp_rw [integral_mul_const, ← Finset.sum_mul]
    simp only [P, A, Q, K, E, div_eq_mul_inv] at hnrm
    rw [mul_comm ((m : ℝ) ^ 2), mul_right_comm _ ((m : ℝ) ^ 2)] at hnrm
    exact hnrm
  change FormCalc.traceRatio β h a (v * m) η ≤
    ∫ q, ((m : ℝ) ^ 2)⁻¹ * ∑ i : I,
      FormCalc.traceRatio β h' (childSquareCorner a v i) v (glue Q q η) ∂condLaw β Q η
  have hi (i : I) : Integrable (fun q : Config Q n =>
      FormCalc.traceRatio β h' (childSquareCorner a v i) v (glue Q q η)) (condLaw β Q η) :=
    (integrable_finsetSum P fun p _ => (hp p).1 i).div_const ((n : ℝ) - 1)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi i]
  simpa only [div_eq_mul_inv, mul_comm (((m : ℝ) ^ 2)⁻¹)] using
    (le_div_iff₀ (pow_pos hmr 2)).2 htrace

theorem subdivision_moment (boxCost : FormCalc.BoxCost.Stmt)
    (costSub : FormCalc.CostSub.Stmt) (bounds : FormCalc.TraceRatioBounds.Stmt)
    {n R m v s : ℕ} [NeZero R] (hn : 3 ≤ n) (hm : 0 < m) (hv : 0 < v)
    (hR : v * m ≤ R) {β h h' : ℝ} (hβ : 0 < β) (hh' : 0 < h') (hh : h' ≤ h)
    (a : Site R R) :
    let μ := torusLaw β R R n
    (∫ η, FormCalc.traceRatio (n := n) β h a (v * m) η ^ s ∂μ) ≤
      ∫ η, (((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m × Fin m,
        FormCalc.traceRatio β h' (childSquareCorner a v i) v η) ^ s ∂μ := by
  dsimp only
  let μ := torusLaw β R R n
  let Q := square a (v * m)
  let F (i : Fin m × Fin m) := FormCalc.traceRatio (n := n) β h' (childSquareCorner a v i) v
  let G (η : Config (Site R R) n) := ((m : ℝ) ^ 2)⁻¹ * ∑ i, F i η
  have ht := (bounds n R R (by omega) β hβ a (v * m) (Nat.mul_pos hv hm)).1 h (hh'.trans_le hh)
  have hf (i : Fin m × Fin m) :=
    (bounds n R R (by omega) β hβ (childSquareCorner a v i) v hv).1 h' hh'
  have hGm : Measurable G :=
    (Finset.measurable_sum _ fun i _ => (hf i).1).const_mul _
  have hG (η) : 0 ≤ G η ∧ G η ≤ 1 := by
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hm) _
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le)
      (Finset.sum_nonneg fun i _ => ((hf i).2.1 η).1), ?_⟩
    calc
      G η ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ _i : Fin m × Fin m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hf i).2.1 η |>.2)
          (inv_nonneg.mpr hpos.le)
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow]
        exact inv_mul_cancel₀ hpos.ne'
  have hGi : Integrable (fun η => G η ^ s) μ :=
    integrable_of_unit_bound (hGm.pow_const _) fun η =>
      ⟨pow_nonneg (hG η).1 _, pow_le_one₀ (hG η).1 (hG η).2⟩
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  have hinv := (Bg.TorusDisintegration.proof n (by omega) β R R).2 Q
  obtain ⟨_, hi, he⟩ := Bg.CondLawFubini.proof n R R (by omega) β μ Q hinv ℝ _ hGi
  rw [← he]
  apply integral_mono (integrable_of_unit_bound (ht.1.pow_const _) fun η =>
    ⟨pow_nonneg (ht.2.1 η).1 _, pow_le_one₀ (ht.2.1 η).1 (ht.2.1 η).2⟩) hi
  intro η
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw (by omega) β Q η
  exact conditional_power_le (ht.2.1 η).1 (hGm.comp (continuous_glue Q η).measurable)
    (fun q => hG (glue Q q η)) (trace_subdivision boxCost costSub hn hm hv hR hβ hh' hh a η)

end SigmaModel.CostTuples
