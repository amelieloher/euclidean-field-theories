module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.Profiles
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.ProfileApproximation
import Phi44.Proofs.S1314.TwoGrad.MeanMap

/-!
# Tapered block profiles in spin coordinates

The block profile and its cutoff are transported to the native
spin torus. This combines the spatial estimates used in
lines 5275–5277 and 5285–5288.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.TwoGrad

private theorem cast_profile_geometry {L N k : ℕ} [NeZero L] [NeZero N]
    (hL : L = (k + 1) * N) (hN : 1 < N)
    (r : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    let p (y : TorusSite N) (x : TorusSite L) := innerProfile r w y (castSite hL x)
    let χ (y : TorusSite N) (x : TorusSite L) := interiorCutoff r w y (castSite hL x)
    (∀ y x, 0 ≤ p y x ∧ p y x ≤ (((k + 1 : ℕ) : ℝ)^2)⁻¹) ∧
    (∀ y, normSqSites (p y) ≤ 1) ∧
    (∀ y, gradSqSites (p y) ≤ 192 / (((k + 1 : ℕ) : ℝ) * w)) ∧
    (∀ y x, p y x ≠ 0 → χ y x = 1) ∧
    (∀ y x, χ y x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ y z, y ≠ z → ∀ x, χ y x = 0 ∨ χ z x = 0) ∧
    (∀ y z, y ≠ z → ∀ x i, p y x = 0 ∨ p z (x + unitSite i) = 0) ∧
    (∀ y x i, |χ y (x + unitSite i) - χ y x| ≤ w⁻¹) := by
  subst L
  intro p χ
  have hw₀ : 0 < w := by linarith
  refine ⟨innerProfile_nonneg_le r hw₀.le, innerProfile_normSq_le r hw₀.le,
    innerProfile_gradSq_le hN r hw, innerProfile_support r hw₀,
    ?_, ?_, innerProfiles_separated r w, interiorCutoff_bond_le hN r hw₀⟩
  · intro y x
    obtain ⟨_, _, h⟩ := interiorCutoff_range r hw₀.le x
    exact h y
  · intro y z hyz x
    obtain ⟨t, h, _⟩ := interiorCutoff_range r hw₀.le x
    by_cases hyt : y = t
    · exact Or.inr (h z (hyt ▸ hyz.symm))
    · exact Or.inl (h y hyt)

private theorem cast_profile_norm {I : Type*} [Fintype I] {μ : Measure (I → ℝ)}
    {L N k : ℕ} [NeZero L] [NeZero N] (hL : L = (k + 1) * N) (hN : 1 < N)
    (r : ℕ) (hr : k = 2 * r) {w : ℝ} (hw : 1 ≤ w)
    (θ : (I → ℝ) → TorusSite N → ℂ) (hθ : ∀ y, MemLp (fun φ => θ φ y) 2 μ) :
    let U := (((k + 1 : ℕ) : ℝ)) • (blockAvg (k + 1) N).submatrix id (castSite hL)
    let B := U * smoothing L
    let V (φ : I → ℝ) (x : TorusSite L) := ∑ y, (innerProfile r w y (castSite hL x) : ℂ) * θ φ y
    let V₀ (φ : I → ℝ) (x : TorusSite L) := ∑ y, (B y x : ℂ) * θ φ y
    (sqNormField μ V).toReal ≤ (sqNormField μ θ).toReal ∧
    (sqNormField μ (V - V₀)).toReal ≤
      ((256 * w + 1) / ((k + 1 : ℕ) : ℝ)) * (sqNormField μ θ).toReal := by
  subst L
  intro U B V V₀
  have he : U = (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N := by
    ext x y
    rfl
  change _ ∧ (sqNormField μ (fun φ x => V φ x - ∑ y, ((U * smoothing ((k + 1) * N)) y x : ℂ) * θ φ y)).toReal ≤ _
  rw [he]
  exact tapered_block_approximation hN r hr w hw θ hθ

/-- Step 3 on the actual spin torus, including the cutoffs with
disjoint supports and Lipschitz bound used in Step 4. -/
public theorem spin_tapered_profiles (C : ObservationChain) (hb : Odd C.b)
    (j : ℕ) (hj : j ≤ C.M) (hN : 1 < C.side j)
    (w : ℝ) (hw : 1 ≤ w) :
    ∃ (p χ : TorusSite (C.side j) → TorusSite (C.side 0) → ℝ),
      (∀ y x, 0 ≤ p y x ∧ p y x ≤ ((C.b : ℝ)^(2 * j))⁻¹) ∧
      (∀ y, normSqSites (p y) ≤ 1) ∧
      (∀ y, gradSqSites (p y) ≤ 192 / ((C.b : ℝ)^j * w)) ∧
      (∀ y x, p y x ≠ 0 → χ y x = 1) ∧
      (∀ y x, χ y x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y z, y ≠ z → ∀ x, χ y x = 0 ∨ χ z x = 0) ∧
      (∀ y z, y ≠ z → ∀ x i, p y x = 0 ∨ p z (x + unitSite i) = 0) ∧
      (∀ y x i, |χ y (x + unitSite i) - χ y x| ≤ w⁻¹) ∧
      ∀ (μ : Measure (TorusField (C.side 0)))
        (θ : TorusField (C.side 0) → TorusSite (C.side j) → ℂ),
        (∀ y, MemLp (fun φ => θ φ y) 2 μ) →
        let V (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
          ∑ y, (p y x : ℂ) * θ φ y
        let V₀ (φ : TorusField (C.side 0)) (x : TorusSite (C.side 0)) :=
          ∑ y, (C.spinBlockSum j hj y x : ℂ) * θ φ y
        (sqNormField μ V).toReal ≤ (sqNormField μ θ).toReal ∧
        (sqNormField μ (V - V₀)).toReal ≤
          ((256 * w + 1) / (C.b : ℝ)^j) * (sqNormField μ θ).toReal := by
  have hOdd := hb.pow (n := j)
  obtain ⟨r, hr⟩ := hOdd
  have he : 2 * r + 1 = C.b ^ j := by omega
  let hL : C.side 0 = (2 * r + 1) * C.side j := he.symm ▸ spinSide_eq C j hj
  let p (y : TorusSite (C.side j)) (x : TorusSite (C.side 0)) := innerProfile r w y (castSite hL x)
  let χ (y : TorusSite (C.side j)) (x : TorusSite (C.side 0)) := interiorCutoff r w y (castSite hL x)
  obtain ⟨hp, hn, hgrad, hc, hrange, hsep, hsep', hLip⟩ := cast_profile_geometry hL hN r hw
  have hs : (((2 * r + 1 : ℕ) : ℝ)) = (C.b : ℝ)^j := by rw [he, Nat.cast_pow]
  rw [hs, ← pow_mul, mul_comm j] at hp
  rw [hs] at hgrad
  refine ⟨p, χ, hp, hn, hgrad, hc, hrange, hsep, hsep', hLip, ?_⟩
  intro μ θ hθ V V₀
  have h := cast_profile_norm hL hN r rfl hw θ hθ
  let U := (((2 * r + 1 : ℕ) : ℝ)) • (blockAvg (2 * r + 1) (C.side j)).submatrix id (castSite hL)
  have hU {a b : ℕ} (hab : a = b) (ha : C.side 0 = a * C.side j) (hB : C.side 0 = b * C.side j) :
      (a : ℝ) • (blockAvg a (C.side j)).submatrix id (castSite ha) =
      (b : ℝ) • (blockAvg b (C.side j)).submatrix id (castSite hB) := by subst b; rfl
  have heU : C.spinBlockSum j hj = U * smoothing (C.side 0) := by
    calc
      _ = ((C.b : ℝ)^j) • ((blockAvg (C.b ^ j) (C.side j)).submatrix id
        (castSite (spinSide_eq C j hj)) * smoothing (C.side 0)) := spin_blockSum_eq C hb j hj
      _ = _ := by
        rw [← Matrix.smul_mul, ← Nat.cast_pow, ← hU he hL (spinSide_eq C j hj)]
  change (sqNormField μ V).toReal ≤ (sqNormField μ θ).toReal ∧
    (sqNormField μ (fun φ x => V φ x - ∑ y, ((U * smoothing (C.side 0)) y x : ℂ) * θ φ y)).toReal ≤
      ((256 * w + 1) / ((2 * r + 1 : ℕ) : ℝ)) * (sqNormField μ θ).toReal at h
  change _ ∧ (sqNormField μ (fun φ x => V φ x - ∑ y, (C.spinBlockSum j hj y x : ℂ) * θ φ y)).toReal ≤ _
  rw [← hs, heU]
  exact h

end Phi44.Proofs.TwoGrad
