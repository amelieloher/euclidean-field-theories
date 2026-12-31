module

public import Phi44Eps.Proofs.S10.Compare.Index
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.LatticeOperations.Errors
import Phi44Eps.Proofs.S10.LateLaw.Continuity
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# The errors of the lattice

Paper `paper/phi44eps.tex`, lines 3650–3657. The laws that satisfy the bounds of Lemma 10.4 with the constant `C` are the elements of `LateIndex C`. Two families of measures are `Near` if they differ by `A R⁻²` in norm, with one
constant `A`. This is stable under the operations of the flow, and the contact and the join with `K_R` are near those with `K`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow

/-- A law at a late length. -/
structure LateIndex (C : ℝ≥0∞) where
  ε : ℝ
  g : ℝ≥0∞
  lam : ℝ
  R : ℝ
  param : IsFlowParam ε g lam
  one_le : 1 ≤ R
  finite : cutSusceptibility ε g lam R < ⊤
  sizes : Sizes C ε g lam R
  mass : |runningMass ε g lam R - 1| ≤ 1 / 10
  loop : massLoop ε g lam R ≤ 1 / 100
  coupling : ENNReal.ofReal (runningCoupling ε g lam R) ≤ C * ENNReal.ofReal ε
  quartic : configNorm (latticeMeasure R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ)) ≤ C * ENNReal.ofReal ε ^ 2
  scale : ‖(cutMass ε 1)⁻¹‖ₑ ≤ C
  kernel : siteSum R (smoothingKernel R) ≤ C

namespace LateIndex

variable {C : ℝ≥0∞}

/-- The data of the law. -/
@[expose] noncomputable def data (j : LateIndex C) : LateData := lateData j.ε j.g j.lam j.R

/-- The size `R⁻²` of the errors. -/
@[expose] noncomputable def err (j : LateIndex C) : ℝ≥0∞ := ENNReal.ofReal (j.R ^ (-2 : ℝ))

theorem pos (j : LateIndex C) : 0 < j.R := one_pos.trans_le j.one_le

theorem converge (j : LateIndex C) : ShapeSeriesConverge j.ε j.g j.lam j.R := (runningEquations _ _ _ _ j.param j.pos j.finite).1

theorem profile_summable (j : LateIndex C) : Summable fun x => |profileWeight j.ε j.g j.lam j.R x| := j.converge.profile.2.summable.abs

theorem defect_summable (j : LateIndex C) : Summable fun x => |profileDefect j.ε j.g j.lam j.R x| := (defect_dominated j.param j.pos j.finite).summable.abs

theorem shape_weight (j : LateIndex C) {k n : ℕ} (hn : 1 ≤ n) (hk : k = 2 * n) : IsShapeWeight (shapeWeight j.ε j.g j.lam j.R : (Fin k → Site) → ℝ) :=
  ⟨Present.shapeWeight_shift j.param j.pos, (shape_dominated j.param j.pos j.finite hn hk).summable.abs⟩

end LateIndex

variable {C : ℝ≥0∞} {m : ℕ}

/-- The two families differ by `A R⁻²` in norm. -/
@[expose] def Near (μ ν : LateIndex C → SignedMeasure (Fin m → Space)) : Prop := ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j, configNorm (μ j - ν j) ≤ A * j.err

/-- A bounded family of numbers. -/
@[expose] def Bdd (c : LateIndex C → ℝ) : Prop := ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j, ‖c j‖ₑ ≤ A

theorem Bdd.mul {c d : LateIndex C → ℝ} (h : Bdd c) (h' : Bdd d) : Bdd fun j => c j * d j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A * B, ENNReal.mul_ne_top hA hB, fun j => by rw [enorm_mul]; exact mul_le_mul' (h j) (h' j)⟩

theorem Bdd.add {c d : LateIndex C → ℝ} (h : Bdd c) (h' : Bdd d) : Bdd fun j => c j + d j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun j => (enorm_add_le _ _).trans (add_le_add (h j) (h' j))⟩

theorem Bdd.const (c : ℝ) : Bdd (C := C) fun _ => c := ⟨‖c‖ₑ, enorm_ne_top, fun _ => le_rfl⟩

variable {μ ν μ' ν' : LateIndex C → SignedMeasure (Fin m → Space)}

theorem Near.refl (μ : LateIndex C → SignedMeasure (Fin m → Space)) : Near μ μ := ⟨0, ENNReal.zero_ne_top, fun j => by rw [sub_self, configNorm_zero]; exact zero_le⟩

theorem Near.of_zero (h : ∀ j, configNorm (μ j - ν j) = 0) : Near μ ν := ⟨0, ENNReal.zero_ne_top, fun j => by rw [h]; exact zero_le⟩

theorem Near.trans (hm : 1 ≤ m) (h : Near μ ν) (h' : Near ν ν') : Near μ ν' := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun j => (configNorm_triangle hm _ _ _).trans ((add_le_add (h j) (h' j)).trans_eq (add_mul _ _ _).symm)⟩

theorem Near.add (hm : 1 ≤ m) (h : Near μ ν) (h' : Near μ' ν') : Near (fun j => μ j + μ' j) fun j => ν j + ν' j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun j => (configNorm_add_sub_le hm _ _ _ _).trans ((add_le_add (h j) (h' j)).trans_eq (add_mul _ _ _).symm)⟩

theorem Near.sub (hm : 1 ≤ m) (h : Near μ ν) (h' : Near μ' ν') : Near (fun j => μ j - μ' j) fun j => ν j - ν' j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  exact ⟨A + B, ENNReal.add_ne_top.2 ⟨hA, hB⟩, fun j => (configNorm_sub_sub_le hm _ _ _ _).trans ((add_le_add (h j) (h' j)).trans_eq (add_mul _ _ _).symm)⟩

theorem Near.smul {c : LateIndex C → ℝ} (hc : Bdd c) (h : Near μ ν) : Near (fun j => c j • μ j) fun j => c j • ν j := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, hc⟩ := hc
  refine ⟨B * A, ENNReal.mul_ne_top hB hA, fun j => ?_⟩
  have e : c j • μ j - c j • ν j = c j • (μ j - ν j) := VectorMeasure.ext fun s _ => by
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [e, mul_assoc]
  exact (configNorm_smul_le _ _).trans (mul_le_mul' (hc j) (h j))

theorem Near.sum (hm : 1 ≤ m) {κ : Type*} (s : Finset κ) {μ ν : κ → LateIndex C → SignedMeasure (Fin m → Space)} (h : ∀ k ∈ s, Near (μ k) (ν k)) :
    Near (fun j => ∑ k ∈ s, μ k j) fun j => ∑ k ∈ s, ν k j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Near.refl _
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add hm (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Near.pin [NeZero m] (μ : LateIndex C → SignedMeasure (Fin m → Space)) : Near (fun j => (μ j).map pinConfig) μ := Near.of_zero fun _ => configNorm_pin _

theorem Near.mass (hm : 1 ≤ m) (h : Near μ ν) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j, ‖μ j Set.univ - ν j Set.univ‖ₑ ≤ A * j.err := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨K, hK⟩ := kernelCalculusNorms m hm
  refine ⟨ENNReal.ofReal K * A, by finiteness, fun j => ?_⟩
  rw [← _root_.sub_apply, Real.enorm_eq_ofReal_abs, mul_assoc]
  exact (hK _).1.trans (mul_le_mul' le_rfl (h j))

/-- The contact with `k_R` is near the contact with `k`. -/
theorem Near.contact (hm : 1 ≤ m) {w : LateIndex C → (Fin (m + 2) → Site) → ℝ} (hw : ∀ j, IsShapeWeight (w j)) {A : ℝ≥0∞} (hA : A ≠ ⊤) (hs : ∀ j, cOne (latticeMeasure j.R (w j)) ≤ A) :
    Near (fun j => signedConfigTrace (latticeHeatDensity j.R) (latticeMeasure j.R (w j))) fun j => Compare.contact (latticeMeasure j.R (w j)) := by
  obtain ⟨K, hK⟩ := latticeKernelErrors.1 m hm
  refine ⟨ENNReal.ofReal K * A, by finiteness, fun j => (hK j.R j.one_le _ (hw j)).trans ?_⟩
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg j.pos.le _), mul_right_comm]
  exact mul_le_mul' (mul_le_mul' le_rfl (hs j)) le_rfl

/-- The join with `K_R` is near the join with `K`. -/
theorem Near.join {n l l' : ℕ} (hn : 1 ≤ n) {B : Finset (Fin n)} (hB : B.Nonempty) (hB' : Bᶜ.Nonempty) (h : #B + 1 = l) (h' : #Bᶜ + 1 = l') {α α' : LateIndex C → SignedMeasure (Fin l → Space)}
    {β β' : LateIndex C → SignedMeasure (Fin l' → Space)} {A : ℝ≥0∞} (hA : A ≠ ⊤) (h1 : ∀ j, cOne (α j) ≤ A ∧ cOne (β j) ≤ A) (e1 : ∀ j, configNorm (α j - α' j) = 0) (e2 : ∀ j, configNorm (β j - β' j) = 0) :
    Near (fun j => signedJoin (latticeHeatLaw j.R) B (α j) (β j)) fun j => Compare.join B (α' j) (β' j) := by
  have hl : 1 ≤ l := by omega
  have hl' : 1 ≤ l' := by omega
  obtain ⟨K, hK⟩ := latticeKernelErrors.2.1 n
  obtain ⟨D, hD, hj⟩ := exists_join_sub n
  obtain ⟨N, hN⟩ := kernelCalculusNorms l hl
  obtain ⟨N', hN'⟩ := kernelCalculusNorms l' hl'
  refine Near.trans hn (ν := fun j => Compare.join B (α j) (β j)) ⟨ENNReal.ofReal K * (A * A), by finiteness, fun j => ?_⟩ (Near.of_zero fun j => ?_)
  · refine (hK j.R j.one_le B hB hB' l l' h h' _ _).trans ?_
    rw [ENNReal.ofReal_mul' (Real.rpow_nonneg j.pos.le _), mul_right_comm]
    exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (h1 j).1 (h1 j).2)) le_rfl
  · refine le_antisymm ((hj B hB hB' l l' h h' _ _ _ _).2.trans ?_) zero_le
    rw [e1, e2, zero_mul, mul_zero, add_zero, mul_zero]

end Phi44Eps.Proofs.Compare
