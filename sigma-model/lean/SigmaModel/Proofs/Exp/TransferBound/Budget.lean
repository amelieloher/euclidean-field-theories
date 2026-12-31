module

public import SigmaModel.Proofs.Lift.FlatScore.ScalarJets
public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-!
# Jet budgets for the moving-frame density (DensityTransferBound, L1509–L1514)

The derivatives of the standardized displacements cost the scaled rotation size divided
by the Gaussian scale. Chart heights stay on a compact positive interval.
-/

public section

namespace SigmaModel.DensityTransferBound

open Bg
local notation "PointJet" => LiftFlatScore.JetAt

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Convert the common bound for the individual derivative norms to a factorial jet bound. -/
theorem factorial_jet_le {r : ℕ} {f : E → V} {x : E} {B : ℝ} (h : PointJet r f x B) :
    jetNorm r f x ≤ (r + 1 : ℝ) * B := by
  unfold jetNorm jetNormOver
  calc
    _ ≤ ∑ _ ∈ Finset.range (r + 1), B := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (h.norm_le j hj')
      exact inv_le_one_of_one_le₀ hf
    _ = _ := by simp

/-- Matrix entries of a product cost one sum over the shared finite index. -/
theorem matrix_mul_pointJet {ι κ τ : Type*} [Fintype κ] {r : ℕ}
    (M : E → Matrix ι κ ℝ) (N : E → Matrix κ τ ℝ) (x : E) (A B : ℝ)
    (hM : ∀ i k, PointJet r (fun z => M z i k) x A)
    (hN : ∀ k j, PointJet r (fun z => N z k j) x B) (i : ι) (j : τ) :
    PointJet r (fun z => (M z * N z) i j) x (Fintype.card κ * (2 ^ r * A * B)) := by
  change PointJet r (fun z => ∑ k, M z i k * N z k j) x _
  have h (k : κ) : PointJet r (fun z => M z i k * N z k j) x (2 ^ r * A * B) :=
    (hM i k).mul (hN k j)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    LiftFlatScore.JetAt.sum Finset.univ (fun k _ => h k)

/-- A fixed matrix is a constant entrywise jet. -/
theorem constant_matrix_pointJet {ι κ : Type*} (M : Matrix ι κ ℝ)
    (r : ℕ) (x : E) (B : ℝ) (h : ∀ i j, |M i j| ≤ B) (i : ι) (j : κ) :
    PointJet r (fun _ => M i j) x B :=
  (LiftFlatScore.JetAt.const r (M i j) x).mono (by simpa only [Real.norm_eq_abs] using h i j)

/-- The real coordinate of a vector cannot increase its jet bound. -/
theorem ambient_coordinate_jet {n : ℕ} {r : ℕ} {f : E → Amb n} {x : E} {B : ℝ}
    (h : PointJet r f x B) (i : Fin n) :
    PointJet r (fun z => (f z).ofLp i) x B := by
  let v : Amb n := EuclideanSpace.single i 1
  let L : Amb n →L[ℝ] ℝ := innerSL ℝ v
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖inner ℝ v w‖ ≤ 1 * ‖w‖
    exact (norm_inner_le_norm v w).trans (by simp [v, PiLp.norm_single])
  have hh : PointJet r (L ∘ f) x B :=
    (h.map L).mono ((by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL h.nonneg))
  have heq : (fun z => (f z).ofLp i) = L ∘ f := by
    funext z
    change _ = inner ℝ v (f z)
    rw [show v = EuclideanSpace.single i 1 by rfl, EuclideanSpace.inner_single_left]
    simp
  rw [heq]
  exact hh

/-- The quadratic form in a Gaussian log density is a sum of products of three jets. -/
theorem gaussian_log_pointJet {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (G : E → Matrix ι ι ℝ) (y : E → ι → ℝ) (a : E → ℝ) (x : E)
    (C B M D : ℝ) (hlog : PointJet r (fun z => Real.log (G z).det) x C)
    (hinv : ∀ i j, PointJet r (fun z => (G z)⁻¹ i j) x B)
    (hy : ∀ i, PointJet r (fun z => y z i) x M)
    (ha : PointJet r a x D) :
    PointJet r (fun z => -(1 / 2 : ℝ) *
      (Real.log (G z).det + ∑ i, ∑ j, y z i * (G z)⁻¹ i j * y z j) + a z) x
      ((C + (Fintype.card ι : ℝ) ^ 2 * (2 ^ r * (2 ^ r * M * B) * M)) / 2 + D) := by
  have h (i j : ι) :
      PointJet r (fun z => y z i * (G z)⁻¹ i j * y z j) x (2 ^ r * (2 ^ r * M * B) * M) :=
    ((hy i).mul (hinv i j)).mul (hy j)
  have h₁ (i : ι) := LiftFlatScore.JetAt.sum Finset.univ (fun j _ => h i j)
  have h₂ := LiftFlatScore.JetAt.sum Finset.univ (fun i _ => h₁ i)
  have h₃ := (hlog.add h₂).smul (-(1 / 2 : ℝ))
  have h₄ := h₃.add ha
  refine h₄.mono ?_
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  exact le_rfl

end SigmaModel.DensityTransferBound

