module

public import SigmaModel.Proofs.Cost.Exterior.Fibre
public import SigmaModel.Proofs.Cost.Exterior.Dual
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools
public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! Weighted conditional pairings with a normalized graph test, L4890–L4913. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.CostLabelOne

open FormCalc CostExterior CostBudget Bg

variable {n R : ℕ} [NeZero R] {β r m : ℝ} {Q : Finset (Site R R)}

local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

/-- The fixed test and exterior weight in the one-label proof. -/
structure OneTest (n R : ℕ) [NeZero R] (β r m : ℝ) (Q : Finset (Site R R)) where
  v : Config (Site R R) n → ℝ
  hv : IsExteriorWeight (torusLaw β R R n) Q m v
  V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ
  D : Config (Site R R) n → Idx (Site R R) n 2 → ℝ
  hV : Measurable V
  hD : Measurable D
  graph : ∀ᵐ η ∂torusLaw β R R n, IsClass (boxCls β Q V η) (boxArr Q V η) ∧
    IsClass (boxCls β Q D η) (boxArr Q D η) ∧
    WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
      extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1
  norm_le : costOneTestNorm β Q V D ≤ 1

variable (S : OneTest n R β r m Q)

theorem OneTest.energy (hn : 0 < n) :
    Integrable (fun η => ‖boxCls β Q S.V η‖ ^ 2) ν ∧
    (∫ η, ‖boxCls β Q S.V η‖ ^ 2 ∂ν) ≤ 1 := by
  let g := fun η => ‖boxCls β Q S.V η‖ ^ 2 + ‖boxCls β Q S.D η‖ ^ 2
  have hmV := aemeasurable_box_norm hn β Q _ S.V S.hV (S.graph.mono fun _ h => h.1)
  have hmD := aemeasurable_box_norm hn β Q _ S.D S.hD (S.graph.mono fun _ h => h.2.1)
  have hb := S.norm_le
  change (∫⁻ η, ENNReal.ofReal (g η) ∂ν) ^ (1 / 2 : ℝ) ≤ 1 at hb
  have hb' := ENNReal.rpow_le_rpow hb (show 0 ≤ (2 : ℝ) by norm_num)
  rw [← ENNReal.rpow_mul] at hb'
  norm_num at hb'
  obtain ⟨hi, hle⟩ := integrable_energy_le_one ((hmV.pow_const 2).add (hmD.pow_const 2))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hb'
  have hI : Integrable (fun η => ‖boxCls β Q S.V η‖ ^ 2) ν := by
    apply hi.mono' (hmV.pow_const 2).aestronglyMeasurable
    exact .of_forall fun η => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨hI, (integral_mono hI hi (fun η => le_add_of_nonneg_right (sq_nonneg _))).trans hle⟩

private theorem measurable_box_inner (hn : 0 < n) (U : Field) (hU : Measurable U) :
    Measurable (fun η => ⟪boxCls β Q S.V η, boxCls β Q U η⟫_ℝ) := by
  obtain ⟨κ, hκ, he⟩ := CondLawKernel.proof n R R hn β Q
  have hext : Measurable (exterior Q : Ω → _) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  let κ' := κ.comap (exterior Q) hext
  have hk (η : Ω) : κ' η = condLaw β Q η := he η
  have hfin (η : Ω) : IsFiniteMeasure (κ' η) := by
    rw [hk]
    have := isProbabilityMeasure_condLaw hn β Q η
    infer_instance
  have hm := (FibreMeasurable.proof ℝ Q n 1 Ω κ' hfin (fun _ => 0)
    (fun z => boxArr Q U z.1 z.2) (measurable_box_section Q hU)).2.2.1
    (fun z => boxArr Q S.V z.1 z.2) (measurable_box_section Q S.hV)
  have heq : (fun η => ⟪boxCls β Q S.V η, boxCls β Q U η⟫_ℝ) =
      fun η => ⟪cls (κ' η) (boxArr Q S.V η),
        (minPair (extGraph ℝ (κ' η) (fun _ => 0) 1) (cls (κ' η) (boxArr Q U η))).fst⟫_ℝ := by
    funext η
    have := hfin η
    rw [minPair_zero_speed, hk]
    rfl
  rw [heq]
  exact hm

omit [NeZero R] in
private theorem box_norm_sq_le (U : Field) (η : Ω)
    (hU : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η)) :
    ‖boxCls β Q U η‖ ^ 2 ≤ ∫ q, ‖arr (boxArr Q U η q)‖ ^ 2 ∂condLaw β Q η := by
  have hp : ‖boxCls β Q U η‖ ≤ ‖hU.toLp _‖ := by
    rw [boxCls, cls, dite_eq_left hU]
    exact (formSpace ℝ (condLaw β Q η) 1).norm_orthogonalProjectionOnto_apply_le _
  have hLp : ‖hU.toLp _‖ ^ 2 = ∫ q, ‖arr (boxArr Q U η q)‖ ^ 2 ∂condLaw β Q η := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp] with q hq
    rw [hq, real_inner_self_eq_norm_sq]
  rw [← hLp]
  gcongr

/-- The weighted pairing is integrable and bounded by the directly integrated local energy. -/
theorem OneTest.pair_bound (hn : 0 < n) (U : Field) (hU : Measurable U)
    (hLp : MemLp (fun η => arr (fun I : Idx Q n 1 => U η fun j =>
      ((I j).1.val, (I j).2))) 2 ν) :
    Integrable (fun η => Real.sqrt (S.v η) * ⟪boxCls β Q S.V η, boxCls β Q U η⟫_ℝ) ν ∧
    |costBoxPairing β Q S.v U S.V| ^ 2 ≤
      ∫ η, S.v η * ‖arr (fun I : Idx Q n 1 => U η fun j =>
        ((I j).1.val, (I j).2))‖ ^ 2 ∂ν := by
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  let f (η : Ω) := S.v η * ‖arr (fun I : Idx Q n 1 => U η fun j =>
    ((I j).1.val, (I j).2))‖ ^ 2
  obtain ⟨M, hM⟩ := S.hv.bounded
  have hf : Integrable f ν := by
    apply ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp).bdd_mul
      (c := M) S.hv.measurable.aestronglyMeasurable
    exact .of_forall fun η => by rw [Real.norm_of_nonneg (S.hv.nonneg _)]; exact hM _
  have hnF (η : Ω) : 0 ≤ f η := mul_nonneg (S.hv.nonneg η) (sq_nonneg _)
  have hG := (TorusDisintegration.proof n hn β R R).2 Q
  obtain ⟨_, hF, hEq⟩ := CondLawFubini.proof n R R hn β ν Q hG ℝ f hf
  have hLpF := (box_fibre_integrable hn β Q ν hG U hU hLp (fun _ => 0)).1
  let F (η : Ω) := ∫ q, f (glue Q q η) ∂condLaw β Q η
  let g (η : Ω) := ‖boxCls β Q S.V η‖ ^ 2
  obtain ⟨hgi, hgb⟩ := S.energy hn
  have hfn (η : Ω) : 0 ≤ F η := integral_nonneg fun _ => hnF _
  have hP : ∀ᵐ η ∂ν, |Real.sqrt (S.v η) * ⟪boxCls β Q S.V η, boxCls β Q U η⟫_ℝ| ≤
      Real.sqrt (F η) * Real.sqrt (g η) := by
    filter_upwards [hLpF] with η hη
    have hfex (q : Config Q n) : S.v (glue Q q η) = S.v η :=
      S.hv.exterior _ _ (fun x hx => glue_of_notMem q η hx)
    have hF' : F η = S.v η * ∫ q, ‖arr (boxArr Q U η q)‖ ^ 2 ∂condLaw β Q η := by
      simp only [F, f, hfex, integral_const_mul]
      rfl
    dsimp only [g]
    rw [hF', Real.sqrt_mul (S.hv.nonneg _), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hu := box_norm_sq_le U η hη
    have hnorm : ‖boxCls β Q U η‖ ≤ Real.sqrt
        (∫ q, ‖arr (boxArr Q U η q)‖ ^ 2 ∂condLaw β Q η) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hu
    rw [mul_assoc, mul_comm (Real.sqrt _) ‖boxCls β Q S.V η‖]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hi : |⟪boxCls β Q S.V η, boxCls β Q U η⟫_ℝ| ≤
        ‖boxCls β Q S.V η‖ * ‖boxCls β Q U η‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_inner_le_norm (𝕜 := ℝ) (boxCls β Q S.V η) (boxCls β Q U η)
    exact hi.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hroot := (sqrt_memLp_two hF hfn).integrable_mul
    (sqrt_memLp_two hgi (fun _ => sq_nonneg _))
  have hm := (Real.continuous_sqrt.measurable.comp S.hv.measurable).mul
    (measurable_box_inner S hn U hU)
  refine ⟨hroot.mono' hm.aestronglyMeasurable
    (hP.mono fun η h => by
      simpa [Real.norm_eq_abs, F, g, Real.sqrt_sq (norm_nonneg _)] using h), ?_⟩
  rw [← hEq]
  exact integral_pairing_sq_le hF hgi hfn (fun _ => sq_nonneg _) hP hgb

/-- Linearity of the pairing on finite sums of square integrable measurable fields. -/
theorem OneTest.sum_pair (hn : 0 < n) {I : Type} [Fintype I] (U : I → Field)
    (hU : ∀ i, Measurable (U i))
    (hLp : ∀ i, MemLp (fun η => arr (U i η)) 2 ν) :
    |costBoxPairing β Q S.v (fun η J => ∑ i, U i η J) S.V| ≤
      ∑ i, |costBoxPairing β Q S.v (U i) S.V| := by
  classical
  have hLocal (i : I) : MemLp (fun η => arr (fun J : Idx Q n 1 =>
      U i η fun j => ((J j).1.val, (J j).2))) 2 ν := by
    apply MemLp.of_eval_piLp
    intro J
    simpa [arr] using (hLp i).eval_piLp (fun j => ((J j).1.val, (J j).2))
  have hInt (i : I) := (S.pair_bound hn (U i) (hU i) (hLocal i)).1
  have he : (fun η => Real.sqrt (S.v η) *
      ⟪boxCls β Q S.V η, boxCls β Q (fun η J => ∑ i, U i η J) η⟫_ℝ) =ᵐ[ν]
      fun η => ∑ i, Real.sqrt (S.v η) * ⟪boxCls β Q S.V η, boxCls β Q (U i) η⟫_ℝ := by
    filter_upwards [ae_all_iff.2 (fun i => boxArr_memLp_ae (Q := Q) hn (U i) (hLp i))]
      with η hη
    have hcls : boxCls β Q (fun η J => ∑ i, U i η J) η =
        ∑ i, boxCls β Q (U i) η := by
      unfold boxCls
      exact cls_finsetSum Finset.univ (fun i => boxArr Q (U i) η) (fun i _ => hη i)
    rw [hcls, inner_sum, Finset.mul_sum]
  unfold costBoxPairing
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => hInt i)]
  exact Finset.abs_sum_le_sum_abs _ _

end SigmaModel.CostLabelOne
