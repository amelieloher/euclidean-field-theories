module

public import SigmaModel.Proofs.Cost.LiftTwo.Action
public import SigmaModel.Proofs.Cost.Budget.LabelPairingSum
public import SigmaModel.Proofs.FormCalc.Subdivision.Dual
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Summing the microscopic conditional pairings in L4915. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostLiftTwo

open FormCalc

noncomputable section

theorem scalar_memLp_arr {Ω G : Type*} [MeasurableSpace Ω] [Fintype G] {n d : ℕ}
    (μ : Measure Ω) (W : Ω → Idx G n d → ℝ)
    (hW : ∀ I, MemLp (fun q => W q I) 2 μ) : MemLp (fun q => arr (W q)) 2 μ := by
  rw [memLp_piLp_iff]
  intro I
  exact (hW I).const_mul _

/-- Global square integrability of the restriction of a test of finite joint energy. -/
theorem test_restriction_memLp {n R : ℕ} [NeZero R] (hn : 0 < n)
    (β r : ℝ) (Q : Finset (Site R R))
    (V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (hV : Measurable V)
    (hClass : ∀ᵐ η ∂torusLaw β R R n, IsClass (boxCls β Q V η) (boxArr Q V η))
    (hE : (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q V η)
      ∂torusLaw β R R n) ≤ 1) :
    MemLp (fun η => arr (fun I : Idx Q n 2 => V η fun j => ((I j).1, (I j).2)))
      2 (torusLaw β R R n) := by
  let ν := torusLaw β R R n
  let W (η : Config (Site R R) n) := arr
    (fun I : Idx Q n 2 => V η fun j => ((I j).1, (I j).2))
  have hm : Measurable W := Bg.FibreFields.continuous_arr.measurable.comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp hV)
  let f (η : Config (Site R R) n) := ‖W η‖ ^ 2
  have hme : Measurable f := hm.norm.pow_const 2
  obtain ⟨κ, hκ, hEq⟩ := Bg.CondUpdateKernel.proof n R R hn β Q
  have hb : ν.bind κ = ν := by
    change ν.bind (fun η => κ η) = _
    simp only [hEq]
    exact (Bg.TorusDisintegration.proof n hn β R R).2 Q
  have hlin : (∫⁻ η, ENNReal.ofReal (f η) ∂ν) ≤ 1 := by
    rw [← hb, Measure.lintegral_bind κ.measurable.aemeasurable hme.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono_ae ?_).trans hE
    filter_upwards [hClass] with η hη
    rw [hEq, Bg.condUpdate, lintegral_map hme.ennreal_ofReal
      (continuous_glue Q η).measurable]
    have hLp : MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η) :=
      (memLp_congr_ae hη).mp (Lp.memLp (boxCls β Q V η).val)
    have hi := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
    change (∫⁻ q, ENNReal.ofReal (‖arr (boxArr Q V η q)‖ ^ 2)
      ∂condLaw β Q η) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
      ← FormCalc.Subdivision.class_norm_sq hη]
    unfold hodgeEnergy
    refine le_iInf fun P => le_iInf fun _ => le_iInf fun hP => ?_
    rw [← hP, WithLp.prod_norm_sq_eq_of_L2]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hi : Integrable f ν :=
    ⟨hme.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr (by
      have he (η : Config (Site R R) n) : ‖f η‖ = f η := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [he]
      exact hlin.trans_lt ENNReal.one_lt_top)⟩
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi

theorem test_extension {n R : ℕ} [NeZero R] (β : ℝ) (Q : Finset (Site R R))
    (V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (hV : MemLp (fun η => arr (fun I : Idx Q n 2 => V η fun j => ((I j).1, (I j).2)))
      2 (torusLaw β R R n)) :
    ∃ V' : Config (Site R R) n → Idx (Site R R) n 2 → ℝ,
      MemLp (fun η => arr (V' η)) 2 (torusLaw β R R n) ∧
        ∀ η, boxArr Q V' η = boxArr Q V η := by
  classical
  let V' (η : Config (Site R R) n) (I : Idx (Site R R) n 2) :=
    if ∀ j, (I j).1 ∈ Q then V η I else 0
  refine ⟨V', ?_, ?_⟩
  · apply scalar_memLp_arr
    intro I
    by_cases hI : ∀ j, (I j).1 ∈ Q
    · let I' : Idx Q n 2 := fun j => (⟨(I j).1, hI j⟩, (I j).2)
      have h := (memLp_piLp_iff.mp hV) I'
      have he : (fun η => (arr (fun I : Idx Q n 2 =>
          V η fun j => ((I j).1, (I j).2))).ofLp I') =
          fun η => (Real.sqrt 2)⁻¹ * V η I := by
        funext η
        simp [arr, I']
      rw [he] at h
      have h' := h.const_mul (Real.sqrt 2)
      simpa [V', hI, ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)] using h'
    · simp only [V', ite_eq_right hI]
      exact MemLp.zero
  · intro η
    funext q I
    simp [boxArr, V']

/-- The forward mean of a rotation field on a finite history has finite L² norm. -/
theorem hat_field_memLp {n J : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
    (hn : 3 ≤ n) (g : ℕ → StepGrid) (b A : ℕ → ℝ) (β : ℝ)
    (hreg : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (C : (rectChain t t).LocHistory J n →
      Matrix (LiftLabel (Site (t 0) (t 0)) n) (LiftLabel (Site (t 0) (t 0)) n) ℝ)
    (hC : ∀ a b', MemLp (fun ω => C ω a b') 2 ((rectChain t t).locHistoryLaw g b β J)) :
    MemLp (fun η => arr (fun I => (rectChain t t).liftHat g b
      (fun ω => pinTwo (C ω) (ω 0) I) η)) 2 (torusLaw β (t 0) (t 0) n) := by
  apply scalar_memLp_arr
  intro I
  have hp : MemLp (fun ω : (rectChain t t).LocHistory J n => pinTwo (C ω) (ω 0) I)
      (ENNReal.ofReal 2) ((rectChain t t).locHistoryLaw g b β J) := by
    apply pinTwo_memLp _ _ (fun ω => ω 0) (measurable_pi_apply _) C
    simpa using hC
  have h := (Tools.liftHat_memLp (rectChain t t) g b A (by omega : 2 ≤ n) β
    hreg 2 (by norm_num) _ hp).1
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega)] at h
  simpa using h

theorem hat_integral_sum {n J : ℕ} {X : TorusChain} {A : Type*} (s : Finset A)
    (hn : 2 ≤ n) (g : ℕ → StepGrid) (b a : ℕ → ℝ) (β : ℝ)
    (hr : ∀ i < J, (g i).IsRegular a ∧ 0 < b i)
    (f : A → X.LocHistory J n → ℝ)
    (hf : ∀ i, Integrable (f i) (X.locHistoryLaw g b β J)) :
    X.liftHat g b (fun ω => ∑ i ∈ s, f i ω) =ᵐ[X.locMarginal g b β 0]
      fun η => ∑ i ∈ s, X.liftHat g b (f i) η := by
  have hall : ∀ i : s, ∀ᵐ η ∂X.locMarginal g b β 0,
      Integrable (fun V => f i (Fin.cases η V)) (X.liftFutureLaw g b η) :=
    fun i => (Tools.liftHat_integrable X g b a hn β hr _ (hf i)).1
  filter_upwards [ae_all_iff.2 hall] with η hη
  unfold TorusChain.liftHat
  exact integral_finsetSum _ fun i hi => hη ⟨i, hi⟩

/-- Equality of forms almost surely gives equality of the exterior pairing. -/
theorem pairing_congr_ae {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site R R)) (v : Config (Site R R) n → ℝ)
    (U U' V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ)
    (h : U =ᵐ[torusLaw β R R n] U') :
    costBoxPairing β Q v U V = costBoxPairing β Q v U' V := by
  unfold costBoxPairing
  apply integral_congr_ae
  filter_upwards [CostBudget.ae_glue (Q := Q) hn h] with η hη
  have he : boxCls β Q U η = boxCls β Q U' η := by
    apply CostBudget.cls_congr_ae
    filter_upwards [hη] with q hq
    unfold boxArr
    rw [hq]
  rw [he]

end
end SigmaModel.CostLiftTwo
