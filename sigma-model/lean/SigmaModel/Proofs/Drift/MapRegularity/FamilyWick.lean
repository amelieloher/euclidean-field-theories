module

public import SigmaModel.Proofs.Drift.MapRegularity.VertexWick

/-!
# Integrating finite vertex families for `DriftMapRegularity`

L2262 and L2300. The first correction sums single-vertex moments.
The variance correction sums the connected contractions of two vertices.
-/

@[expose] public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapRegularity

open Bg

noncomputable section

variable {κ E ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def vertexFamilyEval (A : ι → WickVertex κ E) (c : ι → ℝ) (v : E) (z : κ → ℝ) : ℝ :=
  ∑ i, c i * (A i).eval v z

def vertexFamilyMean (S : Matrix κ κ ℝ) (A : ι → WickVertex κ E)
    (c : ι → ℝ) (v : E) : ℝ :=
  ∫ z, vertexFamilyEval A c v z ∂gaussianCoords 0 S

def vertexFamilyVariance (S : Matrix κ κ ℝ) (A : ι → WickVertex κ E)
    (c : ι → ℝ) (v : E) : ℝ :=
  ∫ z, (vertexFamilyEval A c v z - vertexFamilyMean S A c v) ^ 2 ∂gaussianCoords 0 S

theorem vertex_family_mean_eq (S : Matrix κ κ ℝ) (A : ι → WickVertex κ E)
    (c : ι → ℝ) (v : E) :
    vertexFamilyMean S A c v = ∑ i, c i * ∫ z, (A i).eval v z ∂gaussianCoords 0 S := by
  unfold vertexFamilyMean vertexFamilyEval
  rw [integral_finsetSum _ fun i _ => ((A i).integral_eval_integrable S v).const_mul _]
  simp only [integral_const_mul]

theorem vertex_family_variance_eq (S : Matrix κ κ ℝ) (A : ι → WickVertex κ E)
    (c : ι → ℝ) (v : E) :
    let μ := gaussianCoords 0 S
    vertexFamilyVariance S A c v =
      ∑ i, ∑ j, (c i * c j) * ∫ z,
        ((A i).eval v z - ∫ x, (A i).eval v x ∂μ) *
          ((A j).eval v z - ∫ x, (A j).eval v x ∂μ) ∂μ :=
  variance_sum (gaussianCoords 0 S) c (fun i => (A i).eval v)
    (fun i => (A i).integral_eval_integrable S v)
    (fun i j => (A i).covariance_integrable S (A j) v)

theorem vertexFamilyMean_smooth (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : ι → WickVertex κ E) (c : ι → ℝ) (m : ℕ) :
    ContDiff ℝ m (vertexFamilyMean S A c) := by
  simp_rw [show vertexFamilyMean S A c = _ from funext (vertex_family_mean_eq S A c)]
  exact ContDiff.sum fun i _ => contDiff_const.mul ((A i).moment_smooth S hS m)

theorem vertexFamilyVariance_smooth (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : ι → WickVertex κ E) (c : ι → ℝ) (m : ℕ) :
    ContDiff ℝ m (vertexFamilyVariance S A c) := by
  simp_rw [show vertexFamilyVariance S A c = _ from funext (vertex_family_variance_eq S A c)]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul ((A i).covariance_smooth S hS (A j) m)

private theorem constant_mul_jet {f : E → ℝ} {m : ℕ} (h : ContDiffAt ℝ m f 0)
    (c : ℝ) (w : Fin m → E) :
    iteratedFDeriv ℝ m (fun v => c * f v) 0 w = c * iteratedFDeriv ℝ m f 0 w := by
  rw [show (fun v => c * f v) = (fun v => c • f v) from rfl,
    iteratedFDeriv_const_smul_apply' (a := c) h]
  rfl

theorem vertex_family_mean_jet (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : ι → WickVertex κ E) (c : ι → ℝ) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (vertexFamilyMean S A c) 0 w =
      ∑ i, c i * (A i).momentJet S w := by
  rw [funext (vertex_family_mean_eq S A c)]
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => contDiffAt_const.mul ((A i).moment_smooth S hS m).contDiffAt), _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [constant_mul_jet ((A i).moment_smooth S hS m).contDiffAt,
    (A i).momentJet_eq S hS]

theorem vertex_family_variance_jet (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (A : ι → WickVertex κ E) (c : ι → ℝ) {m : ℕ} (w : Fin m → E) :
    iteratedFDeriv ℝ m (vertexFamilyVariance S A c) 0 w =
      ∑ i, ∑ j, (c i * c j) * (A i).covarianceJet S (A j) w := by
  rw [funext (vertex_family_variance_eq S A c)]
  have hs (i j : ι) : ContDiffAt ℝ m (fun v => (c i * c j) * ∫ z,
      ((A i).eval v z - ∫ x, (A i).eval v x ∂gaussianCoords 0 S) *
      ((A j).eval v z - ∫ x, (A j).eval v x ∂gaussianCoords 0 S)
        ∂gaussianCoords 0 S) 0 :=
    contDiffAt_const.mul ((A i).covariance_smooth S hS (A j) m).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => ContDiffAt.sum fun j _ => hs i j), _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun j _ => hs i j), _root_.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [constant_mul_jet ((A i).covariance_smooth S hS (A j) m).contDiffAt,
    (A i).covarianceJet_eq S hS (A j)]

end

end SigmaModel.DriftMapRegularity
