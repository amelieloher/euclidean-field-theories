module

public import SigmaModel.Proofs.Spin.Source.Parity

/-!
# Mixed parity of two harmonic chart tests

L3683. The pole-axis reflection acts on both Taylor coefficients,
regardless of whether their arguments or rows agree.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinContraction SpinSource
open scoped RealInnerProductSpace

/-- Odd total Taylor degree implies orthogonality even for different
coordinate arrays and different prediction rows. -/
theorem mixed_harmonic_parity {X Y : Type} [Fintype X] [Fintype Y]
    {n l : ℕ} (hn : 2 ≤ n) (e : Sph n) (σ τ : ℝ)
    (p : X → ℝ) (q : Y → ℝ) (m k : ℕ) (hodd : Odd (m+k))
    (z : X × Fin n → ℝ) (w : Y × Fin n → ℝ) :
    inner ℝ (spinHarmonicJet (l := l) e σ p m z)
      (spinHarmonicJet (l := l) e τ q k w) = 0 := by
  let R := (ℝ ∙ (e : Amb n)).reflection
  let T := tensorRotationIsometry (l := l) R
  let a := spinHarmonicJet (l := l) e σ p m z
  let b := spinHarmonicJet (l := l) e τ q k w
  have ha : T a = (-1 : ℝ)^m • a := harmonic_jet_reflection hn e σ p m z
  have hb : T b = (-1 : ℝ)^k • b := harmonic_jet_reflection hn e τ q k w
  have h := T.inner_map_map a b
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_add,
    hodd.neg_one_pow, neg_one_mul] at h
  change inner ℝ a b = 0
  linarith

end SigmaModel.SpinCovarianceProof
