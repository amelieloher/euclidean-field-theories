module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Integration of the unmarked moved term, MovedLong (L1818–L1823, L1871–L1883).
Local Gaussian domination permits the jet estimate to be integrated. -/

public section

namespace SigmaModel.MovedLongAux

open MeasureTheory
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n r : ℕ} (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
  (f : Config G n → 𝕜)

/-- Differentiate at the output spin configuration under the local common Gaussian majorant. -/
theorem integral_derivatives (V : Config G' n) (m : ℕ) (A : Fin m → G' → Skew n)
    (h : let μ := X.noise n (X.regionOf x Q) ∅
      let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
      ∃ ε : ℝ, 0 < ε ∧ ∃ N', Integrable N' μ ∧
        (∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
          AEStronglyMeasurable (fun Z => iteratedFDeriv ℝ j (fun t => W t Z) z) μ) ∧
        (∀ᵐ Z ∂μ, ContDiffOn ℝ r (fun t => W t Z) (Metric.ball 0 ε) ∧
          ∀ z : Fin m → ℝ, ‖z‖ < ε → ∀ j ≤ r,
            ‖iteratedFDeriv ℝ j (fun t => W t Z) z‖ ≤ N' Z)) :
    let μ := X.noise n (X.regionOf x Q) ∅
    let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
    ContDiffAt ℝ r (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 ∧
      Integrable (X.movedIntegrand x Q E f V) μ ∧
      ∀ j ≤ r, Integrable (fun Z => iteratedFDeriv ℝ j (fun t => W t Z) 0) μ ∧
        iteratedFDeriv ℝ j (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 =
          ∫ Z, iteratedFDeriv ℝ j (fun t => W t Z) 0 ∂μ := by
  dsimp only at h ⊢
  obtain ⟨ε, hε, B, hB, hmeas, hdom⟩ := h
  let μ := X.noise n (X.regionOf x Q) ∅
  let W := fun z Z => X.movedIntegrand x Q E f (rotateSpins A z V) Z
  have hball (z : Fin m → ℝ) : z ∈ Metric.ball 0 ε ↔ ‖z‖ < ε := by
    simp [Metric.mem_ball, dist_zero_right]
  have h := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ r (Metric.ball 0 ε) W B
    Metric.isOpen_ball hB (fun z hz => hmeas z ((hball z).mp hz))
    (hdom.mono fun Z hZ => ⟨hZ.1, fun z hz => hZ.2 z ((hball z).mp hz)⟩)
  have h0 := Metric.mem_ball_self (x := (0 : Fin m → ℝ)) hε
  have hs := h.1.contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hd := (h.2 0 h0).1
  have he : (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) =
      fun z => ∫ Z, W z Z ∂μ := by
    funext z
    rw [StepOn.moved_eq_integral, Measure.restrict_univ]
  rw [he]
  have hInt := (hd 0 (Nat.zero_le _)).1
  have hInt' : Integrable (fun Z => W 0 Z) μ := by
    have heval := ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 0 => (Fin m → ℝ)) 𝕜) (fun i => Fin.elim0 i)).integrable_comp hInt
    simpa only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply] using heval
  exact ⟨hs, by simpa only [W, ExpLogTuples.rotate_zero] using hInt', hd⟩

/-- A constant bound for each integrated mixed derivative gives the summed rotation budget. -/
theorem smoothLe_of_integral_bounds (C : ℝ)
    (h : ∀ V, (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      ∀ (m : ℕ) (A : Fin m → G' → Skew n),
      ContDiffAt ℝ r (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 ∧
        Integrable (X.movedIntegrand x Q E f V) (X.noise n (X.regionOf x Q) ∅) ∧
      ∀ j ≤ r,
        Integrable (fun Z => iteratedFDeriv ℝ j
          (fun t => X.movedIntegrand x Q E f (rotateSpins A t V) Z) 0)
          (X.noise n (X.regionOf x Q) ∅) ∧
        iteratedFDeriv ℝ j (fun z => X.moved x Q E f Set.univ (rotateSpins A z V)) 0 =
          ∫ Z, iteratedFDeriv ℝ j
            (fun t => X.movedIntegrand x Q E f (rotateSpins A t V) Z) 0
            ∂X.noise n (X.regionOf x Q) ∅)
    (hb : ∀ V, (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      ∀ m ≤ r, ∀ A : Fin m → G' → Skew n,
        (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          X.u' * (1 + (X.T'.graphDist y (X.T.blockOf X.g X.T' x) : ℝ)) ^ 8 * ‖v‖) →
        (∫ Z, ‖iteratedFDeriv ℝ m
          (fun t => X.movedIntegrand x Q E f (rotateSpins A t V) Z) 0‖
          ∂X.noise n (X.regionOf x Q) ∅) ≤ C) :
    (∀ V : Config G' n,
      (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      Integrable (X.movedIntegrand x Q E f V) (X.noise n (X.regionOf x Q) ∅)) ∧
    X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x) (X.T'.bondsIn (X.regionOf x Q))
      (X.moved x Q E f Set.univ) ((r + 1 : ℕ) * C) := by
  refine ⟨fun V hV => (h V hV 0 (fun i => Fin.elim0 i)).2.1,
    fun V hV m A => (h V hV m A).1, fun _ => C, by simp, ?_⟩
  intro m hm V hV A hA
  rw [((h V hV m A).2.2 m hm).2]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hv : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
          by_cases hij : j = i <;> simp [hij]
      _ = 1 := by simp
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((norm_integral_le_integral_norm _).trans (hb V hV m hm A hA))

end SigmaModel.MovedLongAux
