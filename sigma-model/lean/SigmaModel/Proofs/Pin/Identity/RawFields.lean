module

public import SigmaModel.Proofs.Pin.Identity.Averaged
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Componentwise square moments and support of the fields in L4694–L4710. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PinIdentity

open FormCalc

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
variable (R : PinRun n L) (k : Fin (J + 1))
variable (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)

local notation "μ" => R.law X J

/-- The individual microscopic error field, set to zero after the stopping level. -/
@[expose] noncomputable def errorTerm (i : Fin J) (q : X.LocHistory J n) :
    Idx (X.Grp 0) n 1 → ℝ :=
  if i.val < k.val then
    pinOne (X.pinProduct R.lift 0 i q *ᵥ R.error X k A i q) (q 0) else 0

/-- The individual microscopic tensor field, set to zero after the stopping level. -/
@[expose] noncomputable def twoTerm (i : Fin J) (q : X.LocHistory J n) :
    Idx (X.Grp 0) n 2 → ℝ :=
  if i.val < k.val then
    pinTwo (liftTensor (X.pinProduct R.lift 0 i q) (R.tensor X k A i q)) (q 0) else 0

/-- Smoothness of the one-step lifts gives bounded continuous microscopic lifts. -/
theorem bottom_product_continuous
    (h : ∀ (i : Fin J), i.val < k.val → ∀ a b,
      PinSmooth (fun q : Config (X.PinSite J) n =>
        X.liftHistoryStep R.lift (X.pinHistory q) i a b))
    (i : ℕ) (hi : i ≤ k.val) (a : LiftLabel (X.Grp 0) n) (b : LiftLabel (X.Grp i) n) :
    Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift 0 i q a b) :=
  CostCopied.pinProduct_continuous R.lift k
    (fun j hj a b => CostCopied.pinSmooth_continuous (h ⟨j, by omega⟩ hj a b)) i hi a b

/-- The raw fields inherit the component moments supplied in PinFibreReady. -/
theorem raw_component_moments [IsProbabilityMeasure μ]
    (h : ∀ (i : Fin J), i.val < k.val → ∀ a b,
      PinSmooth (fun q : Config (X.PinSite J) n =>
        X.liftHistoryStep R.lift (X.pinHistory q) i a b))
    (ha : ∀ a, PinSmooth (fun q => A (X.pinHistory q) a))
    (hc : ∀ (i : Fin J), i.val < k.val → ∀ a b,
      PinSmooth (fun q => R.tensor X k A i (X.pinHistory q) a b))
    (he : ∀ (i : Fin J), i.val < k.val → ∀ a, MemLp (fun q => R.error X k A i q a) 2 μ) :
    (∀ I, MemLp (fun q => rawOne R k A q I) 2 μ) ∧
      (∀ i I, MemLp (fun q => twoTerm R k A i q I) 2 μ) ∧
      (∀ i I, MemLp (fun q => errorTerm R k A i q I) 2 μ) := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨fun I => rawOne_memLp R k A (bottom_product_continuous R k h k le_rfl)
    (fun a => (CostCopied.pinSmooth_continuous (ha a)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) I, ?_, ?_⟩
  · intro i I
    by_cases hi : i.val < k.val
    · simp only [twoTerm, hi, ite_true]
      exact rawTwo_memLp R i (R.tensor X k A i) (bottom_product_continuous R k h i hi.le)
        (fun a b => (CostCopied.pinSmooth_continuous (hc i hi a b)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) I
    · simp only [twoTerm, hi, ite_false, Pi.zero_apply]
      exact memLp_const 0
  · intro i I
    by_cases hi : i.val < k.val
    · simp only [errorTerm, hi, ite_true]
      exact rawOne_memLp R i (R.error X k A i) (bottom_product_continuous R k h i hi.le)
        (he i hi) I
    · simp only [errorTerm, hi, ite_false, Pi.zero_apply]
      exact memLp_const 0

theorem rawTwo_sum_moments (h : ∀ i I, MemLp (fun q => twoTerm R k A i q I) 2 μ)
    (I : Idx (X.Grp 0) n 2) : MemLp (fun q => rawTwo R k A q I) 2 μ := by
  unfold rawTwo
  simp only [Finset.sum_apply]
  exact memLp_finsetSum _ fun i _ => h i I

theorem rawError_sum_moments (h : ∀ i I, MemLp (fun q => errorTerm R k A i q I) 2 μ)
    (I : Idx (X.Grp 0) n 1) : MemLp (fun q => rawError R k A q I) 2 μ := by
  unfold rawError
  simp only [Finset.sum_apply]
  exact memLp_finsetSum _ fun i _ => h i I

theorem rawOne_fibre (q : X.LocHistory J n) :
    arr (rawOne R k A q) ∈ fibre ℝ (q 0) 1 :=
  pinOne_fibre _ _

theorem rawTwo_fibre (q : X.LocHistory J n) :
    arr (rawTwo R k A q) ∈ fibre ℝ (q 0) 2 := by
  unfold rawTwo
  rw [arr_sum]
  apply Submodule.sum_mem
  intro i _
  split_ifs
  · exact pinTwo_fibre _ _
  · rw [arr_zero]
    exact Submodule.zero_mem _

theorem rawError_fibre (q : X.LocHistory J n) :
    arr (rawError R k A q) ∈ fibre ℝ (q 0) 1 := by
  unfold rawError
  rw [arr_sum]
  apply Submodule.sum_mem
  intro i _
  split_ifs
  · exact pinOne_fibre _ _
  · rw [arr_zero]
    exact Submodule.zero_mem _

theorem twoTerm_support (Q : Set (X.Grp 0)) (h : PinFits R X k A Q)
    (i : Fin J) (q : X.LocHistory J n) (I : Idx (X.Grp 0) n 2)
    (hI : ∃ j, (I j).1 ∉ Q) :
    twoTerm R k A i q I = 0 := by
  unfold twoTerm
  split_ifs with hi
  · exact pinTwo_support Q _ ((h q).2 i hi).2 _ I hI
  · rfl

end SigmaModel.PinIdentity
