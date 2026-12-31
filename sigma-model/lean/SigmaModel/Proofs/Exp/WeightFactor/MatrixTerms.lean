module

public import SigmaModel.Proofs.Exp.WeightFactor.MatrixReadout

/-! # Finite readouts of ordinary and residual matrix insertions (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open scoped Matrix Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The insertion series converges whenever the matrix contraction is below one. -/
theorem tangentTerm_summable (b : ℝ) (H C N : Matrix ι ι ℝ)
    (T : ι → Sph n) (z : ι → Amb n) (x : ι) (h : ‖C*N‖ < 1) :
    Summable (fun k => tangentTerm b H C N T z k x) := by
  unfold tangentTerm
  apply Summable.mul_left
  apply summable_sum
  intro y _
  apply summable_sum
  intro w _
  apply summable_sum
  intro w' _
  exact (((geometric_entry_sum (C*N) C h w w').summable).mul_right _).mul_right _

/-- The ambient form of the chord matrix. -/
@[expose] noncomputable def ambientChord (H : Matrix ι ι ℝ) (T : ι → Amb n) :
    Matrix ι ι ℝ := fun x y => -(H x y) / 2 * ‖T x - T y‖ ^ 2

/-- The finite readout of all trace and tangent insertions with a common matrix. -/
@[expose] noncomputable def matrixTotal (b : ℝ) (H C : Matrix ι ι ℝ)
    (T z μ : ι → Amb n) (x : ι) : ℝ :=
  let Q := C * ambientChord H T
  let K := (1 + Q)⁻¹ * C
  NormedSpace.log (1+Q) x x / 2 +
    (tangentEval b H K T z x - tangentEval b H K T μ x)

/-- A single insertion expressed in ambient coordinates. -/
@[expose] noncomputable def matrixPartial (b : ℝ) (H C : Matrix ι ι ℝ)
    (T z μ : ι → Amb n) (x : ι) (j : ℕ) : ℝ :=
  let N := ambientChord H T
  let K := (-(C*N))^j*C
  traceTerm C N j x + (tangentEval b H K T z x - tangentEval b H K T μ x)

theorem matrixPartial_eq (b : ℝ) (H C : Matrix ι ι ℝ)
    (T : ι → Sph n) (z μ : ι → Amb n) (x : ι) (j : ℕ) :
    matrixPartial b H C (fun i => (T i : Amb n)) z μ x j =
      traceTerm C (chordMat H T) j x +
        (tangentTerm b H C (chordMat H T) T z j x -
          tangentTerm b H C (chordMat H T) T μ j x) := by
  unfold matrixPartial tangentEval ambientChord tangentTerm chordMat
  rfl

/-- Summing the ordinary insertions agrees with the finite matrix readout. -/
theorem matrixTotal_sum (b : ℝ) (H C : Matrix ι ι ℝ)
    (T : ι → Sph n) (z μ : ι → Amb n) (x : ι) (h : ‖C*chordMat H T‖ < 1) :
    HasSum (fun j => matrixPartial b H C (fun i => (T i : Amb n)) z μ x j)
      (matrixTotal b H C (fun i => (T i : Amb n)) z μ x) := by
  let N := chordMat H T
  have ht (v : ι → Amb n) := tangentTerm_summable b H C N T v x h
  have hs := (traceTerm_sum C N h x).add ((ht z).hasSum.sub (ht μ).hasSum)
  rw [tangentTerm_sum b H C N T z x h, tangentTerm_sum b H C N T μ x h] at hs
  have he : ambientChord H (fun i => (T i : Amb n)) = chordMat H T := by rfl
  rw [matrixTotal,he]
  simpa only [matrixPartial_eq,N] using hs

/-- The higher-order ordinary sum is the total minus the two explicit insertions. -/
theorem matrixTail_eq (b : ℝ) (H C : Matrix ι ι ℝ)
    (T : ι → Sph n) (z μ : ι → Amb n) (x : ι) (h : ‖C*chordMat H T‖ < 1) :
    (∑' j, matrixPartial b H C (fun i => (T i : Amb n)) z μ x (j+2)) =
      matrixTotal b H C (fun i => (T i : Amb n)) z μ x -
        matrixPartial b H C (fun i => (T i : Amb n)) z μ x 0 -
        matrixPartial b H C (fun i => (T i : Amb n)) z μ x 1 := by
  have hs := matrixTotal_sum b H C T z μ x h
  have h₁ := hs.summable.tsum_eq_zero_add
  have h₂ := ((summable_nat_add_iff 1).2 hs.summable).tsum_eq_zero_add
  rw [hs.tsum_eq] at h₁
  change (∑' j, matrixPartial b H C (fun i => (T i : Amb n)) z μ x (j+1)) =
    matrixPartial b H C (fun i => (T i : Amb n)) z μ x 1 +
      ∑' j, matrixPartial b H C (fun i => (T i : Amb n)) z μ x (j+2) at h₂
  linarith

end SigmaModel.WeightFactor
