module

public import SigmaModel.Proofs.Cost.LiftOne.Moments
public import SigmaModel.Proofs.Cost.LabelOne.Pairing
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Loc.Reflection.Density

/-! Microscopic one-form pairings of copied lift differences, L4804 and L4915. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal InnerProductSpace

namespace SigmaModel.CostLiftOne

open FormCalc

noncomputable section

variable {n L J : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "G" => Site (t 0) (t 0)
local notation "Field" => Config G n → Idx G n 1 → ℝ

variable (g : ℕ → StepGrid) (b : ℕ → ℝ)

/-- A one-form in the history at the copied microscopic labels. -/
def copyForm (i : ℕ) (F : LiftLabel ((X).Grp i) n → Ξ → ℝ)
    (q : Ξ) : Idx G n 1 → ℝ :=
  pinOne (readCopy g i (fun a => F a q)) (q 0)

/-- Its forward conditional expectation. -/
def copyHat (i : ℕ) (F : LiftLabel ((X).Grp i) n → Ξ → ℝ) : Field :=
  fun η I => (X).liftHat g b (fun q => copyForm g i F q I) η

/-- The copied field agrees with the array used in the fixed copy statement. -/
theorem copyHat_eq (i : ℕ) (F : LiftLabel ((X).Grp i) n → Ξ → ℝ) :
    copyHat g b i F =
      fun η I => (X).liftHat g b
        (fun q => costOneAction ((X).liftCopy g 0 i)
          (fun a => F (cast (congrArg (X).Grp (Nat.zero_add i)) a.1, a.2) q) (q 0) I) η := by
  funext η I
  have he (q : Ξ) : copyForm g i F q I =
      costOneAction ((X).liftCopy g 0 i)
        (fun a => F (cast (congrArg (X).Grp (Nat.zero_add i)) a.1, a.2) q) (q 0) I := by
    unfold copyForm costOneAction pinOne
    rw [copy_apply g i (fun a => F a q)]
  exact congrFun (congrArg ((X).liftHat g b) (funext he)) η

/-- A fixed coordinate of the rotation generator is continuous in the spin. -/
private theorem coeff_continuous (τ : Bg.RotPlane n) (a : Fin n) :
    Continuous (fun s : Sph n => (Bg.planeGenerator τ (s : Amb n)) a) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
    ((Bg.planeGenerator τ).continuous.comp continuous_subtype_val)

private theorem pinOne_eq_sum {Y : Type*}
    (A : LiftLabel Y n → ℝ) (q : Config Y n) (I : Idx Y n 1) :
    pinOne A q I = ∑ τ : Bg.RotPlane n,
      A ((I 0).1, τ) * (Bg.planeGenerator τ (q (I 0).1 : Amb n)) (I 0).2 := by
  simp only [pinOne, oneArr, liftGenerator, sum_apply, smul_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) (I 0).2)
    (∑ τ : Bg.RotPlane n, A ((I 0).1, τ) • Bg.planeGenerator τ (q (I 0).1)) = _
  simp [map_sum, map_smul, smul_eq_mul]

private theorem copyForm_eq_sum {i : ℕ} (F : LiftLabel ((X).Grp i) n → Ξ → ℝ)
    (I : Idx G n 1) (q : Ξ) :
    copyForm g i F q I = ∑ τ : Bg.RotPlane n,
      F (cast (congrArg (X).Grp (Nat.zero_add i))
        ((X).liftAncestor g 0 i (I 0).1), τ) q *
        (Bg.planeGenerator τ (q 0 (I 0).1 : Amb n)) (I 0).2 := by
  exact pinOne_eq_sum (readCopy g i (fun a => F a q)) (q 0) I

theorem copyForm_measurable {i : ℕ} (F : LiftLabel ((X).Grp i) n → Ξ → ℝ)
    (hF : ∀ a, Measurable (F a)) (I : Idx G n 1) :
    Measurable (fun q => copyForm g i F q I) := by
  simp only [copyForm_eq_sum]
  apply Finset.measurable_fun_sum
  intro τ _
  exact (hF _).mul ((coeff_continuous τ (I 0).2).measurable.comp
    ((measurable_pi_apply _).comp (measurable_pi_apply 0)))

theorem copyForm_memLp {i : ℕ} (μ : Measure Ξ)
    (F : LiftLabel ((X).Grp i) n → Ξ → ℝ) (hF : ∀ a, MemLp (F a) 2 μ)
    (I : Idx G n 1) :
    MemLp (fun q => copyForm g i F q I) 2 μ := by
  simp only [copyForm_eq_sum]
  apply memLp_finsetSum
  intro τ _
  let f (q : Ξ) := (Bg.planeGenerator τ (q 0 (I 0).1 : Amb n)) (I 0).2
  have h := coeff_continuous τ (I 0).2
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Amb n) 1).exists_bound_of_continuousOn
    (f := fun s : Amb n => (Bg.planeGenerator τ s) (I 0).2)
    (((EuclideanSpace.proj (𝕜 := ℝ) (I 0).2).continuous.comp
      (Bg.planeGenerator τ).continuous).continuousOn)
  have hf : Measurable f := h.measurable.comp
    ((measurable_pi_apply _).comp (measurable_pi_apply 0))
  let a := (cast (congrArg (X).Grp (Nat.zero_add i)) ((X).liftAncestor g 0 i (I 0).1), τ)
  apply ((hF a).mul_const C).of_le
    ((hF a).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact .of_forall fun q => by
    change ‖F a q * f q‖ ≤ ‖F a q * C‖
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (hC (q 0 (I 0).1) (q 0 (I 0).1).property).trans (le_abs_self C)

variable {Ag : ℕ → ℝ} {β : ℝ}

theorem copyHat_measurable (hn : 3 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) {i : ℕ}
    (F : LiftLabel ((X).Grp i) n → Ξ → ℝ) (hF : ∀ a, Measurable (F a)) :
    Measurable (copyHat g b i F) := by
  obtain ⟨κ, hκ, heκ, _⟩ :=
    Tools.liftFutureLaw_kernel (X) g b Ag (by omega : 2 ≤ n) 0 hr
  apply Measurable.of_eval
  intro I
  have hcases : Measurable (fun z : Config G n ×
      (∀ j : Fin J, Config ((X).Grp (j.val+1)) n) => (Fin.cases z.1 z.2 : Ξ)) := by
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hm : Measurable (fun z : Config G n ×
      (∀ j : Fin J, Config ((X).Grp (j.val+1)) n) =>
        copyForm g i F (Fin.cases z.1 z.2) I) :=
    (copyForm_measurable g F hF I).comp hcases
  let _ := hκ
  have hh := hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have he : (fun η => copyHat g b i F η I) =
      fun η => ∫ V, copyForm g i F (Fin.cases η V) I ∂κ η := by
    funext η
    simp [copyHat, TorusChain.liftHat, heκ]
  rw [he]
  exact hh.measurable

theorem copyHat_memLp (hn : 3 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) {i : ℕ}
    (F : LiftLabel ((X).Grp i) n → Ξ → ℝ)
    (hF : ∀ a, MemLp (F a) 2 ((X).locHistoryLaw g b β J)) :
    MemLp (fun η => arr (copyHat g b i F η)) 2 (torusLaw β (t 0) (t 0) n) := by
  apply MemLp.of_eval_piLp
  intro I
  have h := (Tools.liftHat_memLp (X) g b Ag (by omega : 2 ≤ n) β hr 2 (by norm_num)
    (fun q => copyForm g i F q I) (by simpa using copyForm_memLp g _ F hF I)).1
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β (by omega : 0 < n)] at h
  simpa [arr, copyHat] using h

/-- The initial copy and all copied increments, indexed together. -/
def partForm (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : LiftLabel ((X).Grp k) n → Ξ → ℝ) : Option (Fin k) → Ξ → Idx G n 1 → ℝ
  | none => copyForm g k F
  | some i => copyForm g i (delta D g k F i)

def partHat (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : LiftLabel ((X).Grp k) n → Ξ → ℝ) : Option (Fin k) → Field
  | none => copyHat g b k F
  | some i => copyHat g b i (delta D g k F i)

theorem partForm_sum (D : ℕ → LiftStepData n L) (k : ℕ)
    (F : LiftLabel ((X).Grp k) n → Ξ → ℝ)
    (hg : ∀ i < k, (g i).IsLawful) (hc : (X).IsCompatible g k) (q : Ξ) (I : Idx G n 1) :
    pinOne (fun a => lifted D k F 0 a q) (q 0) I =
      ∑ i : Option (Fin k), partForm g D k F i q I := by
  rw [lifted_copy_telescope D g k F hg hc q, Fintype.sum_option]
  simp only [partForm, copyForm]
  let η : Config G n := q 0
  let a : LiftLabel G n → ℝ := readCopy g k (fun a => F a q)
  let d (i : Fin k) : LiftLabel G n → ℝ := readCopy g i (fun a => delta D g k F i a q)
  change pinOne (a + ∑ i, d i) η I = pinOne a η I + ∑ i, pinOne (d i) η I
  simp_rw [pinOne_eq_sum]
  simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

theorem partHat_sum (D : ℕ → LiftStepData n L) {k : ℕ}
    (F : LiftLabel ((X).Grp k) n → Ξ → ℝ)
    (hg : ∀ i < k, (g i).IsLawful) (hc : (X).IsCompatible g J) (hk : k ≤ J)
    (hn : 3 ≤ n) (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hf : ∀ a, MemLp (F a) 2 ((X).locHistoryLaw g b β J))
    (hd : ∀ i < k, ∀ a, MemLp (delta D g k F i a) 2 ((X).locHistoryLaw g b β J)) :
    (X).pinHatOne D g b k (fun q a => F a q) =ᵐ[torusLaw β (t 0) (t 0) n]
      fun η I => ∑ i, partHat g b D k F i η I := by
  have hν := LocReflectionProof.rectangular_marginal_zero t t g b β (by omega : 0 < n)
  rw [← hν]
  have hI (i : Option (Fin k)) (I : Idx G n 1) :
      MemLp (fun q => partForm g D k F i q I) 2 ((X).locHistoryLaw g b β J) := by
    cases i with
    | none => exact copyForm_memLp g _ F hf I
    | some i => exact copyForm_memLp g _ _ (hd i i.isLt) I
  let _ := (LocHistoryMarginals.proof n hn g Ag b β J (X) hc hr).1
  have hInt (i : Option (Fin k)) (I : Idx G n 1) :=
    (Tools.liftHat_integrable (X) g b Ag (by omega : 2 ≤ n) β hr _
      ((hI i I).integrable (by norm_num))).1
  have hall : ∀ᵐ η ∂(X).locMarginal (n := n) g b β 0, ∀ i I,
      Integrable (fun V => partForm g D k F i (Fin.cases η V) I) ((X).liftFutureLaw g b η) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun I => hInt i I
  filter_upwards [hall] with η hη
  funext I
  unfold TorusChain.pinHatOne TorusChain.liftHat
  have he (q : Ξ) : pinOne ((X).pinProduct D 0 k q *ᵥ (fun a => F a q)) (q 0) I =
      ∑ i, partForm g D k F i q I := partForm_sum g D k F hg
          (fun i hi => hc i (hi.trans_le hk)) q I
  simp_rw [he, integral_finsetSum _ (fun i _ => hη i I)]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> rfl

theorem costBoxPairing_congr (hn : 0 < n) (Q : Finset G)
    (v : Config G n → ℝ) (U U' V : Field)
    (h : U =ᵐ[torusLaw β (t 0) (t 0) n] U') :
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

end SigmaModel.CostLiftOne
