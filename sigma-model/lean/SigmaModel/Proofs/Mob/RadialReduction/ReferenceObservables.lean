module

public import SigmaModel.Proofs.Mob.RadialReduction.InitialReference
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceTranslateRead
public import SigmaModel.Proofs.Mob.RadialReduction.CellMeans
public import SigmaModel.Proofs.Mob.RadialReduction.TupleOffsets
public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceScale

/-! L5188–L5192. Canonical normalized degree-one factors and cell weights. -/

public section

namespace SigmaModel.MobRadialReduction

open Bg
open scoped Matrix ENNReal

noncomputable section

/-- The degree-one tensor read as a vector, preserving the Euclidean norm. -/
@[expose] def readVector {n : ℕ} : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))

@[simp] theorem readVector_apply {n : ℕ} (v : Tensor n 1) (a : Fin n) :
    readVector v a = v (fun _ => a) := rfl

/-- Canonical weights use the target amplitude, including the normalization of
the reference test and the literal cell average. -/
def cellWeight {n l : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) (A Z : ℝ) (D : ℕ) (y : Lattice)
    (s : Fin 2 → Fin D) : ℝ :=
  A*T.amplitude l (cellOffset y s)/Z/((D:ℝ)^2)

theorem cellWeight_sum {n l D : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) {A Z : ℝ} (hA : 0 ≤ A) (hD : 0 < D)
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4) (y : Lattice) :
    ∑ s : Fin 2 → Fin D, |cellWeight (l := l) T A Z D y s| ≤ 4*A := by
  have hDpos : 0 < (D:ℝ)^2 := by positivity
  calc
    _ ≤ ∑ _s : Fin 2 → Fin D, 4*A/(D:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hh := hweight (cellOffset y s)
      unfold cellWeight
      rw [mul_div_assoc, abs_of_nonneg (div_nonneg (mul_nonneg hA hh.1) hDpos.le)]
      apply div_le_div_of_nonneg_right _ hDpos.le
      nlinarith only [mul_le_mul_of_nonneg_left hh.2 hA]
    _ = 4*A := by
      simp [div_eq_mul_inv]
      field_simp

/-- A reference vector in a translated cell is the weighted sum of the canonical
microscopic factors, read at their common translated reference level. -/
theorem reference_cell_read {n L i l c : ℕ} [NeZero L] (hli : l ≤ i)
    {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) (A Z : ℝ) (hA : 0 < A) (hZ : 0 < Z)
    (F : ∀ x, LocalTest (spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0 x l)
      (spinRadius 1 (b l))) n 1 1 1)
    (hF : ∀ x (q : Lattice → Amb n), (F x).test (fun v => q v.1) =
      A⁻¹ • T.test l x (fun v => q v.1))
    (htranslate : ∀ (x z : Lattice) (q : Config Lattice n),
      T.test l (x+((L:ℤ)^l) • z) (fun v => q v.1) =
        T.test l x (fun v => q (v.1+z)) ∧
      T.amplitude l (x+((L:ℤ)^l) • z) = T.amplitude l x)
    (y x : Lattice) (q : Config Lattice n) :
    Z⁻¹ • spinCellMean (L^i) (y+((L:ℤ)^c) • x) none (fun z =>
        T.amplitude l z • readVector (T.test l z (fun v => q v.1))) =
      ∑ s : Fin 2 → Fin (L^i), cellWeight (l := l) T A Z (L^i) y s •
        readVector ((F (cellOffset y s)).test
          (fun v => q (tupleShift φ L (i+c) l x+v.1))) := by
  rw [cellMean_offsets,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  let z := tupleShift φ L (i+c) l x
  have hz : (fun a => ((L^i:ℕ):ℤ)*(y+((L:ℤ)^c) • x) a+(s a:ℕ)) =
      cellOffset y s+((L:ℤ)^l) • z := by
    funext a
    simp only [cellOffset,Pi.add_apply,Pi.smul_apply,z,tupleShift,
      DriftSchur.ordinaryMat_apply,Nat.cast_pow]
    simp only [zsmul_eq_mul]
    have he : (L:ℤ)^l*(L:ℤ)^(i+c-l) = (L:ℤ)^i*(L:ℤ)^c := by
      rw [← pow_add,show l+(i+c-l) = i+c by omega,pow_add]
    push_cast
    rw [← mul_assoc,he]
    ring
  rw [hz,(htranslate _ _ q).1,(htranslate _ _ q).2]
  rw [hF _ (fun v => (q (z+v) : Amb n)),map_smul]
  simp only [add_comm z,smul_smul,cellWeight]
  congr 1
  field_simp [hA.ne',hZ.ne']

end

end SigmaModel.MobRadialReduction
