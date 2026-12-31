module

public import SigmaModel.Proofs.Spin.Source.ScalarProjection
public import SigmaModel.Proofs.Spin.Source.PolynomialRemainder
public import SigmaModel.Proofs.Spin.Source.ZeroCoefficient
public import SigmaModel.Proofs.Spin.Source.ReadoutBounds
public import SigmaModel.Proofs.Spin.Source.PolynomialGlobal

/-!
# Scalar Taylor expansion in the source chart
L3475, L3479–L3483. Project the tensor expansion through a contraction,
including the fixed longitudinal projection.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

/-- A finite scalar projection of the harmonic coefficient family. -/
structure ScalarChartJet {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (σ : ℝ)
    (p : X → ℝ) (L : Tensor n l →L[ℝ] ℝ) where
  tensor : (m : Fin 5) → (Fin l → Fin n) → (Fin m.val → X × Fin n) → ℝ
  scalar : (m : Fin 5) → (Fin m.val → X × Fin n) → ℝ
  tensorEq : ∀ m j z,
    (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (tensor m j) z = spinHarmonicJet (l := l) e σ p m.val z j
  scalarEq : ∀ m z, spinWickEval (scalar m) z = L (vectorWickEval (tensor m) z)

/-- Apply a scalar contraction to a family of tensor coefficients. -/
theorem scalar_chart_jet {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (σ : ℝ)
    (p : X → ℝ) (L : Tensor n l →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (A : (m : Fin 5) → (Fin l → Fin n) → (Fin m.val → X × Fin n) → ℝ)
    (hA : ∀ m j z,
      (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
        spinWickEval (A m j) z = spinHarmonicJet (l := l) e σ p m.val z j)
    (dist : X × Fin n → X × Fin n → ℝ) (o : X × Fin n) (η C : ℝ)
    (hC : ∀ m j, spinWickAnchor dist η o (A m j) ≤ C) :
    ∃ J : ScalarChartJet e σ p L,
      ∀ m, spinWickAnchor dist η o (J.scalar m) ≤ (Fintype.card (Fin l → Fin n) : ℝ) * C := by
  choose B hB hmass using fun m => scalar_polynomial_projection L hL (A m) dist η o C (hC m)
  exact ⟨⟨A, B, hA, hB⟩, hmass⟩

/-- The constant coefficient of the projected expansion. -/
theorem ScalarChartJet.zero {X : Type} [Fintype X] {n l : ℕ} {e : Sph n} {σ : ℝ}
    {p : X → ℝ} {L : Tensor n l →L[ℝ] ℝ} (J : ScalarChartJet e σ p L)
    (hσ : 0 < σ) (hp : ∑ x, p x = 1) (z : X × Fin n → ℝ) :
    spinWickEval (J.scalar 0) z = L (harmonic l (e : Amb n)) := by
  rw [J.scalarEq, harmonic_polynomial_zero e σ hσ p hp _ (J.tensorEq 0)]

/-- The odd coefficients vanish for the longitudinal projection. -/
theorem ScalarChartJet.odd {X : Type} [Fintype X] {n l : ℕ} {e : Sph n} {σ : ℝ}
    {p : X → ℝ} {L : Tensor n l →L[ℝ] ℝ} (J : ScalarChartJet e σ p L)
    (hn : 2 ≤ n) (hσ : 0 < σ)
    (hL : ∀ v, L v = inner ℝ v (harmonic l (e : Amb n)))
    (m : Fin 5) (hm : Odd m.val) (z : X × Fin n → ℝ) :
    spinWickEval (J.scalar m) z = 0 := by
  rw [J.scalarEq, hL]
  exact odd_vectorWickEval_parallel hn hm e σ hσ p _ (J.tensorEq m) z

/-- A scalar ordered polynomial is smooth. -/
theorem scalar_wick_smooth {I : Type} [Fintype I] {m : ℕ} (A : (Fin m → I) → ℝ) :
    ContDiff ℝ 2 (spinWickEval A) := by
  unfold spinWickEval
  fun_prop

/-- The derivative of the finite Taylor sum is the sum of the polynomial derivatives. -/
theorem scalar_taylor_direction {I : Type} [Fintype I]
    (A : (m : Fin 5) → (Fin m.val → I) → ℝ) (s : Finset (Fin 5)) (g : ℝ)
    (z h : I → ℝ) :
    fderiv ℝ (fun z => ∑ m ∈ s, g ^ m.val * spinWickEval (A m) z) z h =
      ∑ m ∈ s, g ^ m.val * fderiv ℝ (spinWickEval (A m)) z h := by
  have H (m : Fin 5) := ((scalar_wick_smooth (A m)).differentiable (by norm_num) z).hasFDerivAt
  have hd := HasFDerivAt.sum (u := s) (fun m _ => (H m).const_mul (g ^ m.val))
  have he : (fun z => ∑ m ∈ s, g ^ m.val * spinWickEval (A m) z) =
      ∑ m ∈ s, fun z => g ^ m.val * spinWickEval (A m) z := by
    funext z
    simp
  rw [he, hd.fderiv]
  simp

/-- The scalar Taylor error and its direction derivative on the uncut region. -/
theorem scalar_chart_local (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C b₀ : ℝ, ∃ d : ℕ, 0 < C ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 < σ → σ ≤ 2 * (1 + Real.log b) →
      |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 →
      ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ) (L : Tensor n l →L[ℝ] ℝ),
        (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K → ‖L‖ ≤ 1 →
        (J : ScalarChartJet e σ p L) →
        let F := fun z => L (spinLinear (n := n) l p
          (fun x => spinChartReadAmbient e (spinNoise b) σ z x))
        let err := fun z => F z - ∑ m : Fin 5, spinNoise b ^ m.val * spinWickEval (J.scalar m) z
        ∀ z h, (∀ x, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ ^ 18) →
          |err z| + |fderiv ℝ err z h| ≤ C * spinNoise b ^ 5 * σ ^ d * (1 + ‖h‖) := by
  obtain ⟨C, b₀, d, hC, hb₀, H⟩ := harmonic_polynomial_remainder n l hn hl K hK
  obtain ⟨B, hB, Hread⟩ := chart_readout_global n l (by omega) K hK
  refine ⟨C, b₀, d, hC, hb₀, ?_⟩
  intro b σ hb hσ hσ' hsmall X _ e p L hp hpabs hL J F err z h hz
  let G := fun z => spinLinear (n := n) l p
    (fun x => spinChartReadAmbient e (spinNoise b) σ z x)
  let errV := fun z => G z - ∑ m : Fin 5, spinNoise b ^ m.val • vectorWickEval (J.tensor m) z
  have he : err = L ∘ errV := by
    funext w
    simp [err, F, errV, G, J.scalarEq, map_sum, map_smul]
  have hbpos : 0 < b := by linarith
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hh := H b σ hb hσ hσ' e p hp hpabs J.tensor J.tensorEq z hz
  have hC₀ : 0 ≤ C * spinNoise b ^ 5 * σ ^ d := by positivity
  have hzero : |err z| ≤ C * spinNoise b ^ 5 * σ ^ d := by
    rw [he, Function.comp_apply, ← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh))
  have hGs : ContDiff ℝ 1 G := (Hread e (spinNoise b) σ (by linarith) hsmall p hpabs).1
  have hpoly (m : Fin 5) : ContDiff ℝ 1 (vectorWickEval (J.tensor m)) := by
    unfold vectorWickEval
    exact (PiLp.contDiff_toLp (p := 2)).comp
      (contDiff_pi.mpr fun j => (scalar_wick_smooth (J.tensor m j)).of_le (by norm_num))
  have herr : ContDiff ℝ 1 errV := hGs.sub (ContDiff.sum fun m _ =>
    (contDiff_const (c := spinNoise b ^ m.val)).smul (hpoly m))
  have hdir : |fderiv ℝ err z h| ≤ C * spinNoise b ^ 5 * σ ^ d * ‖h‖ := by
    rw [he, fderiv_comp z L.differentiableAt (herr.differentiable one_ne_zero z), L.fderiv]
    rw [ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans hh)
      (norm_nonneg _)
  nlinarith only [hzero, hdir]

end SigmaModel.SpinSource
