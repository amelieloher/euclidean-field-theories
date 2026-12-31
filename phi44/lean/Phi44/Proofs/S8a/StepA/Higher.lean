module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Quadratic
import Phi44.Proofs.S8a.StepA.Quartic

/-!
# Higher-order jets of the second-order expansion

At orders three and four all retained nonquadratic terms contribute.
At higher orders the retained quartic drops out, leaving only the
remainder, variance and error at order (K' g_m^2).
-/

open Matrix

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t g r : ℝ}

private theorem stepA_expansion_jet (Q : Matrix (TorusSite N) (TorusSite N) ℝ)
    (F R V E : TorusField N → ℝ) (c : ℝ)
    (he : F = fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (Q *ᵥ φ)) + quarticPart b m N ν t g φ +
      R φ - (1 / 2) * V φ + E φ + c)
    {k : ℕ} (hk : 3 ≤ k) (hR : ContDiff ℝ k R) (hV : ContDiff ℝ k V) (hE : ContDiff ℝ k E)
    (φ : TorusField N) (xs : Fin k → TorusSite N) :
    derivEntry k F φ xs = derivEntry k (quarticPart b m N ν t g) φ xs + derivEntry k R φ xs -
      (1 / 2) * derivEntry k V φ xs + derivEntry k E φ xs := by
  let q : TorusField N → ℝ := fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (Q *ᵥ φ))
  let p := quarticPart b m N ν t g
  let d : TorusField N → ℝ := fun _ => c
  have he' : F = q + p + R - (1 / 2 : ℝ) • V + E + d := he
  have hq : ContDiff ℝ k q := (stepA_quad_smooth Q).of_le (by simp)
  have hp : ContDiff ℝ k p := by
    unfold p quarticPart
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hc : ContDiff ℝ k d := contDiff_const
  have hmv : ContDiff ℝ k ((1 / 2 : ℝ) • V) := hV.const_smul (1 / 2 : ℝ)
  have hqp : ContDiff ℝ k (q + p) := hq.add hp
  have hx : ContDiff ℝ k (q + p + R) := hqp.add hR
  have hy : ContDiff ℝ k (q + p + R - (1 / 2 : ℝ) • V) := hx.sub hmv
  have hz : ContDiff ℝ k (q + p + R - (1 / 2 : ℝ) • V + E) := hy.add hE
  have hq0 : iteratedFDeriv ℝ k q = 0 := stepA_quad_higher Q hk
  have hd0 : iteratedFDeriv ℝ k d = 0 := iteratedFDeriv_const_of_ne (by omega) _
  unfold derivEntry
  rw [he', iteratedFDeriv_add_apply hz.contDiffAt hc.contDiffAt,
    iteratedFDeriv_add_apply hy.contDiffAt hE.contDiffAt, iteratedFDeriv_sub_apply hx.contDiffAt hmv.contDiffAt,
    iteratedFDeriv_add_apply hqp.contDiffAt hR.contDiffAt,
    iteratedFDeriv_add_apply hq.contDiffAt hp.contDiffAt,
    iteratedFDeriv_const_smul_apply hV.contDiffAt, hq0, hd0]
  simp only [Pi.zero_apply, zero_add, add_zero, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rfl

/-- Entrywise bookkeeping for the derivative bounds of the expanded
energy. -/
public theorem stepA_higher_from_expansion (Q : Matrix (TorusSite N) (TorusSite N) ℝ)
    (F R V E : TorusField N → ℝ) (c : ℝ)
    (he : F = fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (Q *ᵥ φ)) + quarticPart b m N ν t g φ +
      R φ - (1 / 2) * V φ + E φ + c)
    (hR : ContDiff ℝ 8 R) (hV : ContDiff ℝ 8 V) (hE : ContDiff ℝ 8 E)
    {A B C D : ℝ}
    (hp : ∀ k ∈ ({3, 4} : Finset ℕ), DerivBound r k (quarticPart b m N ν t g) A)
    (hb : ∀ k, 3 ≤ k → k ≤ 8 → DerivBound r k R B)
    (hc : ∀ k, 3 ≤ k → k ≤ 8 → DerivBound r k V C)
    (hd : ∀ k, 3 ≤ k → k ≤ 8 → DerivBound r k E D) :
    (∀ k ∈ ({3, 4} : Finset ℕ), DerivBound r k F (A + B + C / 2 + D)) ∧
    ∀ k, 5 ≤ k → k ≤ 8 → DerivBound r k F (B + C / 2 + D) := by
  have hbig (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) (φ : TorusField N) (xs : Fin k → TorusSite N) :
      |derivEntry k F φ xs| ≤ |derivEntry k (quarticPart b m N ν t g) φ xs| +
        (B + C / 2 + D) * envGrowth r 1 xs φ := by
    rw [stepA_expansion_jet Q F R V E c he hk (hR.of_le (by exact_mod_cast hk'))
      (hV.of_le (by exact_mod_cast hk')) (hE.of_le (by exact_mod_cast hk'))]
    have hvar : |(1 / 2 : ℝ) * derivEntry k V φ xs| ≤ C / 2 * envGrowth r 1 xs φ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (hc k hk hk' φ xs) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
    calc
      _ ≤ |derivEntry k (quarticPart b m N ν t g) φ xs| + |derivEntry k R φ xs| +
          |(1 / 2 : ℝ) * derivEntry k V φ xs| + |derivEntry k E φ xs| :=
        (abs_add_le ..).trans (add_le_add_left ((abs_sub ..).trans
          (add_le_add_left (abs_add_le ..) _)) _)
      _ ≤ |derivEntry k (quarticPart b m N ν t g) φ xs| +
          B * envGrowth r 1 xs φ + C / 2 * envGrowth r 1 xs φ + D * envGrowth r 1 xs φ :=
        add_le_add (add_le_add (add_le_add_right (hb k hk hk' φ xs) _) hvar) (hd k hk hk' φ xs)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · intro k hk φ xs
    have hk₃ : 3 ≤ k := by simp at hk; omega
    have hk₈ : k ≤ 8 := by simp at hk; omega
    exact (hbig k hk₃ hk₈ φ xs).trans
      ((add_le_add_left (hp k hk φ xs) _).trans_eq (by ring))
  · intro k hk hk' φ xs
    simpa only [stepA_quartic_higher hk, abs_zero, zero_add] using hbig k (by omega) hk' φ xs

end Phi44.Proofs
