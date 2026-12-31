module

public import SigmaModel.Proofs.Spin.Covariance.StepTransfer

/-! L3673 and L3708. Instantiate the scalar transfer at all centres and
contract its component fields. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinPredictionBounds SpinContraction
open scoped ENNReal

/-- Repackage the actual divergence transfer at a fixed level and p = 1. -/
theorem actual_step_transfer {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (D : SpinAuxiliary L (spinRadius 1 (b i)) n) (Cd c M : ℝ) (hCd : 0 ≤ Cd)
    (htrans : ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 (b i))
      let T := X.per i
      ∀ (f : (S → Amb n) → ℝ) (A : ℝ) (m : S → ℝ),
      0 ≤ A → SpinCOne f → (∀ q, |f (ambientConfig q)| ≤ A) →
      (∀ q y, 0 ≤ m y ∧ spinSiteDeriv f q y ≤ ENNReal.ofReal (m y)) →
      let Q := transferredPrediction X g b D o f
      let f₀ := fun q => f (ambientConfig (spinRestrict T S q))
      StronglyMeasurable Q ∧
      ∃ (U : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
        (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ),
        SpinLpLe (X.spinJoint g b β i) 1 err
          (Cd*(b i)^(-M)*(A+sSup (insert 0 (Set.range m)))) ∧
        (∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => U (q,V))
          (fun q => f₀ q-Q V-err (q,V))) ∧
        ∀ q V y, ‖U (q,V) y‖ ≤ transferEnvelope X b D o Cd c m y) :
    StepCovarianceTransfer X g b β D Cd c M := by
  constructor
  intro o f A m hA hf hB hm
  obtain ⟨hQ,U,err,he,hw,hU⟩ := htrans o f A m hA hf hB hm
  have hsup : 0 ≤ sSup (insert 0 (Set.range m)) := by
    classical
    apply le_csSup _ (Set.mem_insert _ _)
    exact ((Set.finite_range m).insert 0).bddAbove
  have hb : 0 < b i := (hr i (by omega)).2
  exact ⟨hQ,scalar_transfer_of_joint hn hX hr _ _ U err _ _
    (mul_nonneg (mul_nonneg hCd (Real.rpow_nonneg hb.le _)) (add_nonneg hA hsup)) he hw hU⟩

/-- Increasing a residual or spatial bound preserves the same scalar transfer. -/
def ScalarTransfer.mono {I Y : Type} [Fintype I] [MeasurableSpace Y] {n : ℕ}
    {μ : Measure Y} {π : ProbabilityTheory.Kernel Y (Config I n)}
    {f : Config I n → ℝ} {Q : Y → ℝ} {w w' : I → ℝ} {ε ε' : ℝ}
    (H : ScalarTransfer μ π f Q w ε) (hw : ∀ y, w y ≤ w' y) (he : ε ≤ ε') :
    ScalarTransfer μ π f Q w' ε' :=
  ⟨H.field,H.error,H.errorIntegrable,H.errorBound.trans he,H.weak,
    fun V q y => (H.envelope V q y).trans (hw y)⟩

/-- Transfer all finite tensor components of one local test. -/
theorem step_vector_transfer {L n i : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {D : SpinAuxiliary L (spinRadius 1 (b i)) n} {Cd c M : ℝ}
    (H : StepCovarianceTransfer X g b β D Cd c M)
    (o : Lattice) (F : (spinWindow o (spinRadius 1 (b i)) → Amb n) → Tensor n 1)
    (A : ℝ) (m : spinWindow o (spinRadius 1 (b i)) → ℝ)
    (hA : 0 ≤ A) (hF : SpinCOne F)
    (hB : ∀ q, ‖F (ambientConfig q)‖ ≤ A)
    (hm : ∀ q y, 0 ≤ m y ∧ spinSiteDeriv F q y ≤ ENNReal.ofReal (m y)) :
    Nonempty (VectorTransfer (X.locMarginal (n := n) g b β (i+1))
      (LocHistoryProof.bayesKernel X g b β i)
      (fun q => F (ambientConfig (spinRestrict (X.per i)
        (spinWindow o (spinRadius 1 (b i))) q)))
      (transferEnvelope X b D o Cd c m)
      (Cd*(b i)^(-M)*(A+sSup (insert 0 (Set.range m))))) := by
  have h (j : Fin 1 → Fin n) := (H.transfer o (fun v => F v j) A m hA (component_cOne F hF j)
    (fun q => (PiLp.norm_apply_le (F (ambientConfig q)) j).trans (hB q))
    (fun q y => ⟨(hm q y).1,(component_site_bound F hF q j y).trans (hm q y).2⟩)).2
  classical
  exact ⟨⟨fun j => transferredPrediction X g b D o (fun v => F v j),
    fun j => Classical.choice (h j)⟩⟩

/-- The vector transfer inherits the same enlargement of the bounds. -/
def VectorTransfer.mono {I Y : Type} [Fintype I] [MeasurableSpace Y] {n : ℕ}
    {μ : Measure Y} {π : ProbabilityTheory.Kernel Y (Config I n)}
    {f : Config I n → Tensor n 1} {w w' : I → ℝ} {ε ε' : ℝ}
    (H : VectorTransfer μ π f w ε) (hw : ∀ y, w y ≤ w' y) (he : ε ≤ ε') :
    VectorTransfer μ π f w' ε' :=
  ⟨H.predicted,fun j => (H.component j).mono hw he⟩

end SigmaModel.SpinCovarianceProof
