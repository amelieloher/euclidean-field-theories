module

public import SigmaModel.Proofs.Exp.MarkedJet.JetAlgebra
public import SigmaModel.Proofs.Exp.MarkedJet.CutoffJets

/-! # MarkedJet: factorial jets of compulsory profile products (L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg Filter Set
open scoped Topology

theorem jet_prod {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset I) (r : ℕ) (x : E) (f : I → E → ℝ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ r (f i) x) :
    jetNorm r (fun y => ∏ i ∈ S, f i y) x ≤ ∏ i ∈ S, jetNorm r (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jet_const]
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have hf' : ∀ k ∈ S, ContDiffAt ℝ r (f k) x := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    exact (JetNormMul.proof r (f i) (fun y => ∏ k ∈ S, f k y) x
      (hf i (Finset.mem_insert_self i S)) (contDiffAt_prod hf')).trans
      (mul_le_mul_of_nonneg_left (ih hf') (JetNormNonneg.proof _ _ _))

theorem jet_prod_power {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset I) (r : ℕ) (x : E) (f : I → E → ℝ) (B : ℝ) (d : ℕ)
    (_hB : 0 ≤ B) (hf : ∀ i ∈ S, ContDiffAt ℝ r (f i) x)
    (hb : ∀ i ∈ S, jetNorm r (f i) x ≤ B ^ d) :
    jetNorm r (fun y => ∏ i ∈ S, f i y) x ≤ B ^ (d * S.card) := by
  refine (jet_prod S r x f hf).trans ?_
  rw [pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => JetNormNonneg.proof _ _ _) hb

/-- The reciprocal used for the chart Jacobian, extended smoothly through zero.
It agrees with the reciprocal on the positive chart cap. -/
noncomputable def safeReciprocal (t : ℝ) : ℝ :=
  (1 - Bg.descendingCutoff (1 / 4) (1 / 2) t) * t⁻¹

theorem safeReciprocal_smooth (r : ℕ) : ContDiff ℝ r safeReciprocal := by
  have hc : ContDiff ℝ r (Bg.descendingCutoff (1 / 4) (1 / 2)) :=
    ((RescaledCutoff.proof r).choose_spec.2 _ _ (by norm_num)).1.of_le (by simp)
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : safeReciprocal =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      have h := ((RescaledCutoff.proof r).choose_spec.2 (1 / 4) (1 / 2) (by norm_num)).2.2.1 y hy.le
      unfold safeReciprocal
      rw [h, sub_self, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_const.sub hc).contDiffAt.mul (contDiffAt_id.inv ht)

theorem safeReciprocal_eq {t : ℝ} (ht : 1 / 2 ≤ t) : safeReciprocal t = t⁻¹ := by
  have h := ((RescaledCutoff.proof 0).choose_spec.2 (1 / 4) (1 / 2) (by norm_num)).2.2.2.1 t ht
  unfold safeReciprocal
  rw [h, sub_zero, one_mul]

theorem safeReciprocal_jet (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc (-1 : ℝ) 1, jetNorm r safeReciprocal t ≤ B := by
  have hc : Continuous (fun t => jetNorm r safeReciprocal t) := by
    unfold jetNorm jetNormOver
    exact continuous_finsetSum _ fun j hj => continuous_const.mul
      (((safeReciprocal_smooth r).continuous_iteratedFDeriv
        (m := j) (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).norm)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuousOn
  refine ⟨1 + |C|, le_add_of_nonneg_right (abs_nonneg _), fun t ht => ?_⟩
  have h := hC t ht
  rw [Real.norm_of_nonneg (JetNormNonneg.proof _ _ _)] at h
  linarith [le_abs_self C]

theorem cutoff_jet_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (f : E → ℝ) (x : E) (a b : ℝ) (hab : a < b) (hf : ContDiff ℝ r f)
    (hz : Bg.descendingCutoff a b (f x) = 0) :
    jetNorm r (fun y => Bg.descendingCutoff a b (f y)) x = 0 := by
  have ht : b ≤ f x := by
    unfold Bg.descendingCutoff at hz
    have h := Real.smoothTransition.eq_one_iff_one_le.mp (by linarith [hz] :
      Real.smoothTransition ((f x - a) / (b - a)) = 1)
    exact le_of_sub_nonneg ((le_div_iff₀ (sub_pos.mpr hab)).mp h |> fun h => by linarith)
  have hs : ContDiff ℝ r (Bg.descendingCutoff a b) :=
    ((RescaledCutoff.proof r).choose_spec.2 _ _ hab).1.of_le (by simp)
  unfold jetNorm jetNormOver
  apply Finset.sum_eq_zero
  intro j hj
  have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hjr
  have h := flat_comp (hf.of_le hle) (hs.of_le hle) (fun k _ => cutoff_flat hab ht k)
  change (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j (Bg.descendingCutoff a b ∘ f) x‖ = 0
  rw [h, norm_zero, mul_zero]

theorem cutoff_complement_jet_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (f : E → ℝ) (x : E) (a b : ℝ) (hab : a < b) (hf : ContDiff ℝ r f)
    (hz : 1 - Bg.descendingCutoff a b (f x) = 0) :
    jetNorm r (fun y => 1 - Bg.descendingCutoff a b (f y)) x = 0 := by
  have ht : f x ≤ a := by
    unfold Bg.descendingCutoff at hz
    have h := Real.smoothTransition.zero_iff_nonpos.mp (by linarith [hz] :
      Real.smoothTransition ((f x - a) / (b - a)) = 0)
    exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hab)).mp h)
  have hs : ContDiff ℝ r (fun z => 1 - Bg.descendingCutoff a b z) :=
    contDiff_const.sub (((RescaledCutoff.proof r).choose_spec.2 _ _ hab).1.of_le (by simp))
  unfold jetNorm jetNormOver
  apply Finset.sum_eq_zero
  intro j hj
  have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hjr
  have h := flat_comp (hf.of_le hle) (hs.of_le hle) (fun k _ => cutoff_complement_flat hab ht k)
  change (j.factorial : ℝ)⁻¹ *
    ‖iteratedFDeriv ℝ j ((fun z => 1 - Bg.descendingCutoff a b z) ∘ f) x‖ = 0
  rw [h, norm_zero, mul_zero]

end SigmaModel.MarkedJets
