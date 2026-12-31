module

public import SigmaModel.Statements.Bg.Forms.CostSmooth
public import SigmaModel.Proofs.Bg.Forms.MinimumSmooth.Proof
public import SigmaModel.Proofs.Bg.Forms.Penalty.LinkCosts
public import SigmaModel.Proofs.Bg.Forms.Penalty.PenaltySpeed
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Smoothness of the trace cost in the potential, for CostSmooth (L5869). -/

public section

open MeasureTheory

namespace SigmaModel.Bg.CostSmooth

open FormCalc

variable {ι Θ : Type} [Fintype ι] {n : ℕ}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

theorem plane_skew (i j : Fin n) : (planeGen i j).transpose = -planeGen i j := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem cost_as_projection (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (hcard : 0 < Fintype.card ι) (pen : ℝ) (hp : 0 < pen)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    rotCost ν pen A =
      ‖minPair (extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1)
        (oneCls ℝ ν (rotField A))‖ ^ 2 / Fintype.card ι := by
  have hc := ((LinkCosts.proof ι n ν hcard).1 A hA).2 pen hp.le
  rw [(PenaltySpeed.proof ℝ ι n 1 ν pen hp (oneCls ℝ ν (rotField A))).1] at hc
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hcard.ne'
  apply (eq_div_iff hd).2
  simpa [mul_comm] using hc

theorem smooth_rot_cost (hcard : 0 < Fintype.card ι)
    (U : Θ → (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Θ × (ι → Amb n) => U z.1 z.2))
    (pen : ℝ) (hp : 0 < pen) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun θ => rotCost (expLaw (U θ)) pen A) := by
  let C : Θ → Idx ι n 1 → (ι → Amb n) → ℝ :=
    fun _ I u => (Matrix.toEuclideanLin A (u (I 0).1)) (I 0).2
  have hC (I : Idx ι n 1) :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Θ × (ι → Amb n) => C z.1 I z.2) := by
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
    have h : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun z : Θ × (ι → Amb n) => z.2 (I 0).1) :=
      (contDiff_apply ℝ (Amb n) (I 0).1).comp contDiff_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) (I 0).2).contDiff.comp (L.contDiff.comp h)
  have hs := MinimumSmooth.proof ℝ ι n 1 Θ U C (fun _ => (Real.sqrt pen)⁻¹) hU hC
  apply contDiffOn_univ.1 ((hs.div_const (Fintype.card ι : ℝ)).contDiffOn.congr _)
  intro θ _
  have hf : Continuous (U θ) :=
    hU.continuous.comp (continuous_const.prodMk continuous_id)
  let := Codifferential.finite_expLaw hf
  exact cost_as_projection (expLaw (U θ)) hcard pen hp A hA

theorem smooth_trace_cost (hcard : 0 < Fintype.card ι)
    (U : Θ → (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Θ × (ι → Amb n) => U z.1 z.2))
    (pen : ℝ) (hp : 0 < pen) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun θ => traceCost (expLaw (U θ)) pen) := by
  unfold traceCost
  exact ContDiff.sum fun p _ =>
    smooth_rot_cost hcard U hU pen hp _ (plane_skew p.1 p.2)

end SigmaModel.Bg.CostSmooth
