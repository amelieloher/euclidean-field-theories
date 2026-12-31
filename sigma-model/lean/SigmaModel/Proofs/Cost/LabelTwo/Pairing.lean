module

public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools
public import SigmaModel.Proofs.Cost.Exterior.Fibre
public import SigmaModel.Proofs.Cost.Exterior.Dual
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing

/-! Pairing with the normalized joint-energy test of CostLabelTwoCopy,
L4827–L4840 and L4890–L4911. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n R : ℕ} [NeZero R] {β : ℝ} {Q : Finset (Site R R)} {m r : ℝ}
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n
local notation "Field" => Ω → Idx (Site R R) n 2 → ℝ

structure PairTest (n R : ℕ) [NeZero R] (β r m : ℝ)
    (Q : Finset (Site R R)) where
  weight : Config (Site R R) n → ℝ
  test : Config (Site R R) n → Idx (Site R R) n 2 → ℝ
  exterior : IsExteriorWeight (torusLaw β R R n) Q m weight
  measurable : Measurable test
  isClass : ∀ᵐ η ∂torusLaw β R R n, IsClass (boxCls β Q test η) (boxArr Q test η)
  energy : (∫⁻ η, hodgeEnergy (fun _ : Q => r / Real.sqrt β) (boxCls β Q test η)
    ∂torusLaw β R R n) ≤ 1

/-- The array restricted to the site labels in the testing region, at a full configuration. -/
@[expose] noncomputable def localArray (Q : Finset (Site R R)) (U : Field) (η : Ω) :
    Arr ℝ Q n 2 :=
  arr fun I : Idx Q n 2 => U η fun j => ((I j).1, (I j).2)

omit [NeZero R] in
theorem measurable_localArray {U : Field} (hU : Measurable U) :
    Measurable (localArray Q U) :=
  Bg.FibreFields.continuous_arr.measurable.comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp hU)

/-- The Hodge energy always dominates the squared form norm. -/
theorem normSq_le_hodgeEnergy {ι : Type} [Fintype ι] {μ : Measure (Config ι n)}
    {p : ℕ} (sp : ι → ℝ) (V : FormSp ℝ μ (p + 1)) :
    ENNReal.ofReal (‖V‖ ^ 2) ≤ hodgeEnergy sp V := by
  unfold hodgeEnergy
  refine le_iInf fun P => le_iInf fun _ => le_iInf fun hP => ?_
  rw [← hP, WithLp.prod_norm_sq_eq_of_L2]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

/-- The microscopic restricted array of a normalized test is square integrable,
with integrated squared norm bounded by one. -/
theorem PairTest.memLp (T : PairTest n R β r m Q) (hn : 0 < n) :
    MemLp (localArray Q T.test) 2 ν ∧
      (∫ η, ‖localArray Q T.test η‖ ^ 2 ∂ν) ≤ 1 := by
  let f (η : Ω) := ‖localArray Q T.test η‖ ^ 2
  have hm := measurable_localArray (Q := Q) T.measurable
  have hme : Measurable f := hm.norm.pow_const 2
  obtain ⟨κ, hκ, hEq⟩ := Bg.CondUpdateKernel.proof n R R hn β Q
  have hb : (torusLaw β R R n).bind κ = ν := by
    change (torusLaw β R R n).bind (fun η => κ η) = _
    simp only [hEq]
    exact (Bg.TorusDisintegration.proof n hn β R R).2 Q
  have hlin : (∫⁻ η, ENNReal.ofReal (f η) ∂ν) ≤ 1 := by
    rw [← hb, Measure.lintegral_bind κ.measurable.aemeasurable hme.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono_ae ?_).trans T.energy
    filter_upwards [T.isClass] with η hη
    rw [hEq, Bg.condUpdate, lintegral_map hme.ennreal_ofReal
      (continuous_glue Q η).measurable]
    have hLp : MemLp (fun q => arr (boxArr Q T.test η q)) 2 (condLaw β Q η) :=
      (memLp_congr_ae hη).mp (Lp.memLp (boxCls β Q T.test η).val)
    have hi := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
    change (∫⁻ q, ENNReal.ofReal (‖arr (boxArr Q T.test η q)‖ ^ 2)
      ∂condLaw β Q η) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
      ← FormCalc.Subdivision.class_norm_sq hη]
    exact normSq_le_hodgeEnergy _ _
  have hi : Integrable f ν :=
    ⟨hme.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr (by
      have he (η : Ω) : ‖f η‖ = f η := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [he]
      exact hlin.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi, ?_⟩
  exact (CostExterior.integrable_energy_le_one hme.aemeasurable
    (fun _ => sq_nonneg _) hlin).2

/-- The conditional pairing equals the integrated microscopic array pairing. -/
theorem PairTest.pairing_eq (T : PairTest n R β r m Q) (hn : 0 < n)
    (U : Field) (hU : Measurable U) (hLp : MemLp (localArray Q U) 2 ν) :
    costBoxPairing β Q T.weight U T.test =
      ∫ η, Real.sqrt (T.weight η) *
        ⟪localArray Q T.test η, localArray Q U η⟫_ℝ ∂ν := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn β R R
  let W := localArray Q T.test
  let H := localArray Q U
  let f (η : Ω) := Real.sqrt (T.weight η) * ⟪W η, H η⟫_ℝ
  have hW := (T.memLp hn).1
  have hm : Measurable (fun η => ⟪W η, H η⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp
      ((measurable_localArray (Q := Q) T.measurable).prodMk
        (measurable_localArray (Q := Q) hU))
  have hi0 : Integrable (fun η => ⟪W η, H η⟫_ℝ) ν :=
    (hW.norm.integrable_mul hLp.norm).mono' hm.aestronglyMeasurable
      (.of_forall fun _ => norm_inner_le_norm _ _)
  obtain ⟨C, hC⟩ := T.exterior.bounded
  have hi : Integrable f ν := hi0.bdd_mul (c := Real.sqrt C)
    (Real.continuous_sqrt.measurable.comp T.exterior.measurable).aestronglyMeasurable
    (.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hC η))
  have hb := (Bg.TorusDisintegration.proof n hn β R R).2 Q
  have hF := Bg.CondLawFubini.proof n R R hn β ν Q hb ℝ f hi
  have ha := (CostExterior.box_fibre_integrable hn β Q ν hb U hU hLp
    (fun _ => 0)).1
  unfold costBoxPairing
  rw [← hF.2.2]
  apply integral_congr_ae
  filter_upwards [T.isClass, ha] with η hv hu
  rw [real_inner_comm, boxCls,
    Bg.FibreFields.inner_cls_of_class _ _ _ hv, ite_eq_left hu]
  simp only [f, W, H, localArray]
  have hw (q : Config Q n) : T.weight (glue Q q η) = T.weight η :=
    T.exterior.exterior _ _ (fun x hx => glue_of_notMem q η hx)
  simp only [hw, ← integral_const_mul, real_inner_comm]
  rfl

/-- Cauchy–Schwarz for a two-label test, with the exterior weight on the input. -/
theorem PairTest.pairing_sq_le (T : PairTest n R β r m Q) (hn : 0 < n)
    (U : Field) (hU : Measurable U) (hLp : MemLp (localArray Q U) 2 ν) :
    |costBoxPairing β Q T.weight U T.test| ^ 2 ≤
      ∫ η, T.weight η * ‖localArray Q U η‖ ^ 2 ∂ν := by
  rw [T.pairing_eq hn U hU hLp]
  have hV := T.memLp hn
  obtain ⟨C, hC⟩ := T.exterior.bounded
  have hF : Integrable (fun η => T.weight η * ‖localArray Q U η‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp).bdd_mul
      (c := C) T.exterior.measurable.aestronglyMeasurable
      (.of_forall fun η => by simpa [Real.norm_of_nonneg (T.exterior.nonneg η)] using hC η)
  refine CostExterior.integral_pairing_sq_le hF
    ((memLp_two_iff_integrable_sq_norm hV.1.aestronglyMeasurable).mp hV.1)
    (fun η => mul_nonneg (T.exterior.nonneg η) (sq_nonneg _))
    (fun _ => sq_nonneg _) (.of_forall fun η => ?_) hV.2
  rw [Real.sqrt_mul (T.exterior.nonneg η), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (T.weight η) * (‖localArray Q T.test η‖ * ‖localArray Q U η‖) :=
      mul_le_mul_of_nonneg_left (by
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm (𝕜 := ℝ) _ _) (Real.sqrt_nonneg _)
    _ = _ := by ring

omit [NeZero R] in
/-- Restriction of the array commutes with finite sums. -/
theorem localArray_sum {ι : Type} (s : Finset ι) (U : ι → Field) (η : Ω) :
    localArray Q (fun η I => ∑ j ∈ s, U j η I) η =
      ∑ j ∈ s, localArray Q (U j) η := by
  apply PiLp.ext
  intro I
  let e := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx Q n 2 => ℝ) I
  change _ = e (∑ j ∈ s, localArray Q (U j) η)
  simp [e, localArray, arr, Finset.mul_sum]

/-- The raw integrated pairing is integrable for every square integrable restricted input. -/
theorem PairTest.integrable_pairing (T : PairTest n R β r m Q) (hn : 0 < n)
    {U : Field} (hU : Measurable U) (hLp : MemLp (localArray Q U) 2 ν) :
    Integrable (fun η => Real.sqrt (T.weight η) *
      ⟪localArray Q T.test η, localArray Q U η⟫_ℝ) ν := by
  have hV := (T.memLp hn).1
  have hm := (continuous_inner (𝕜 := ℝ)).measurable.comp
    ((measurable_localArray (Q := Q) T.measurable).prodMk
      (measurable_localArray (Q := Q) hU))
  have hi : Integrable (fun η => ⟪localArray Q T.test η, localArray Q U η⟫_ℝ) ν :=
    (hV.norm.integrable_mul hLp.norm).mono' hm.aestronglyMeasurable
      (.of_forall fun _ => norm_inner_le_norm _ _)
  obtain ⟨C, hC⟩ := T.exterior.bounded
  exact hi.bdd_mul (c := Real.sqrt C)
    (Real.continuous_sqrt.measurable.comp T.exterior.measurable).aestronglyMeasurable
    (.of_forall fun η => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hC η))

/-- A finite decomposition can be summed in the microscopic pairing. -/
theorem PairTest.pairing_sum (T : PairTest n R β r m Q) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (U : ι → Field)
    (hU : ∀ j ∈ s, Measurable (U j))
    (hLp : ∀ j ∈ s, MemLp (localArray Q (U j)) 2 ν) :
    costBoxPairing β Q T.weight (fun η I => ∑ j ∈ s, U j η I) T.test =
      ∑ j ∈ s, costBoxPairing β Q T.weight (U j) T.test := by
  have hm : Measurable (fun η I => ∑ j ∈ s, U j η I) :=
    Measurable.of_eval fun I => Finset.measurable_sum _ fun j hj =>
      (measurable_pi_apply I).comp (hU j hj)
  have hp : MemLp (localArray Q (fun η I => ∑ j ∈ s, U j η I)) 2 ν := by
    have he : localArray Q (fun η I => ∑ j ∈ s, U j η I) =
        fun η => ∑ j ∈ s, localArray Q (U j) η := funext (localArray_sum s U)
    rw [he]
    exact memLp_finsetSum s hLp
  rw [T.pairing_eq hn _ hm hp]
  have he (η : Ω) : Real.sqrt (T.weight η) *
        ⟪localArray Q T.test η, localArray Q (fun η I => ∑ j ∈ s, U j η I) η⟫_ℝ =
        ∑ j ∈ s, Real.sqrt (T.weight η) *
          ⟪localArray Q T.test η, localArray Q (U j) η⟫_ℝ := by
    rw [localArray_sum s U, inner_sum, Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j hj => T.integrable_pairing hn (hU j hj) (hLp j hj))]
  exact Finset.sum_congr rfl fun j hj => (T.pairing_eq hn _ (hU j hj) (hLp j hj)).symm

end SigmaModel.CostLabelTwo
