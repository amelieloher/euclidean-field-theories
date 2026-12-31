module

public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth dependence on stiffness and mass

The matrix formulas at paper lines 592, 645 and 647 are smooth on the positive
quadrant by the determinant formula for the inverse.
-/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs

private def positiveQuadrant : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

private theorem contDiffOn_matrix_mul_entry {ι κ μ : Type*} [Fintype κ]
    {A : ℝ × ℝ → Matrix ι κ ℝ} {B : ℝ × ℝ → Matrix κ μ ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) positiveQuadrant)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p => B p i j) positiveQuadrant)
    (i : ι) (j : μ) : ContDiffOn ℝ ∞ (fun p => (A p * B p) i j) positiveQuadrant := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

private theorem contDiffOn_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ × ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) positiveQuadrant) :
    ContDiffOn ℝ ∞ (fun p => (A p).det) positiveQuadrant := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

private theorem contDiffOn_matrix_inv_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ × ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) positiveQuadrant)
    (hdet : ∀ p ∈ positiveQuadrant, (A p).det ≠ 0)
    (i j : ι) : ContDiffOn ℝ ∞ (fun p => (A p)⁻¹ i j) positiveQuadrant := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply (ContDiffOn.inv (contDiffOn_matrix_det hA) hdet).mul
  apply contDiffOn_matrix_det
  intro k l
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hA k l

private theorem refCov_contDiff (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    (x y : TorusSite N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => refCov b m N p.1 p.2 x y) positiveQuadrant := by
  have henergy (i j : TorusSite (b ^ m * N)) :
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => refEnergy b m N p.1 p.2 i j) positiveQuadrant := by
    simp only [refEnergy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiff_fst.contDiffOn.mul contDiffOn_const).add
      ((contDiff_snd.contDiffOn.div_const _).mul contDiffOn_const)
  let E (p : ℝ × ℝ) := refEnergy b m N p.1 p.2
  let T := blockAvg (b ^ m) N
  have hdet (p : ℝ × ℝ) (hp : p ∈ positiveQuadrant) : (E p).det ≠ 0 :=
    ne_of_gt ((referenceMatricesPosDef N).2 b m p.1 p.2 hp.1 hp.2).1.det_pos
  have hinv := contDiffOn_matrix_inv_entry (A := E) henergy hdet
  have hleft := contDiffOn_matrix_mul_entry (A := fun _ => T) (B := fun p => (E p)⁻¹)
    (fun _ _ => contDiffOn_const) hinv
  have hprod := contDiffOn_matrix_mul_entry (A := fun p => T * (E p)⁻¹) (B := fun _ => Tᵀ)
    hleft (fun _ _ => contDiffOn_const) x y
  unfold refCov
  simp only [Matrix.add_apply]
  exact hprod.add contDiffOn_const

private theorem refCov_inv_contDiff (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    (x y : TorusSite N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) positiveQuadrant := by
  let C (p : ℝ × ℝ) := refCov b m N p.1 p.2
  have hdet (p : ℝ × ℝ) (hp : p ∈ positiveQuadrant) : (C p).det ≠ 0 :=
    ne_of_gt ((referenceMatricesPosDef N).2 b m p.1 p.2 hp.1 hp.2).2.det_pos
  exact contDiffOn_matrix_inv_entry (A := C) (refCov_contDiff b N m) hdet x y

private theorem condMean_contDiff (b N : ℕ) [NeZero b] [NeZero N] (i m : ℕ)
    (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => condMean b i m N p.1 p.2 x y) positiveQuadrant := by
  let C (p : ℝ × ℝ) := refCov b m N p.1 p.2
  let d : ℝ := ((b : ℝ) ^ (m - i)) ^ 2
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 / d)) positiveQuadrant :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.div_const d)
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.1, p.2 / d)) positiveQuadrant positiveQuadrant :=
    fun _ hp => ⟨hp.1, div_pos hp.2 hd⟩
  let Ci (p : ℝ × ℝ) := refCov b i (b ^ (m - i) * N) p.1 (p.2 / d)
  let T := blockAvg (b ^ (m - i)) N
  have hrescaled (u v : TorusSite (b ^ (m - i) * N)) :
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ci p u v) positiveQuadrant := by
    change ContDiffOn ℝ ∞
      ((fun p : ℝ × ℝ => refCov b i (b ^ (m - i) * N) p.1 p.2 u v) ∘
        (fun p : ℝ × ℝ => (p.1, p.2 / d))) positiveQuadrant
    exact (refCov_contDiff b (b ^ (m - i) * N) i u v).comp
      (f := fun p : ℝ × ℝ => (p.1, p.2 / d)) hscale hmaps
  have hleft := contDiffOn_matrix_mul_entry (A := Ci) (B := fun _ => Tᵀ)
    hrescaled (fun _ _ => contDiffOn_const)
  exact contDiffOn_matrix_mul_entry (A := fun p => Ci p * Tᵀ) (B := fun p => (C p)⁻¹)
    hleft (refCov_inv_contDiff b N m) x y

/-- All entries of the reference covariance, precision and conditional mean are smooth. -/
public theorem referenceMatricesContDiff : Phi44.ReferenceMatrices.contDiff.Stmt := by
  intro b _ N _ m
  exact ⟨fun x y => ⟨refCov_contDiff b N m x y, refCov_inv_contDiff b N m x y⟩,
    fun i _ x y => condMean_contDiff b N i m x y⟩

end Phi44.Proofs
