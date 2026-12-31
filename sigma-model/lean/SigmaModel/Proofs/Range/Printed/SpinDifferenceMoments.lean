module

public import SigmaModel.Statements.Range.Printed
import SigmaModel.Proofs.Model.Closable.PlaneGibbs
import SigmaModel.Proofs.Range.BondMoments.Moments
import SigmaModel.Proofs.Range.PlaneTests.Local

/-!
# `SpinDifferenceMoments.proof` (l.mass.local, P2:L801–808)

A real exponent is reduced to the next integer, since the norms increase with the exponent under a
probability measure. The bound passes to the plane limit, because the `p`-th power of the difference of
two spins is a continuous local function.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SigmaModel

private theorem toTorus_shift (R m : ℕ) (x : Site 0 0) (i : Fin 2) :
    toTorus R (x + m • step 0 0 i) = toTorus R x + m • step R R i := by
  have h (a b : ZMod 0) : ((coordInt (a + b) : ℤ) : ZMod R) = coordInt a + coordInt b :=
    Int.cast_add _ _
  have h₁ : ((coordInt (m : ZMod 0) : ℤ) : ZMod R) = m := Int.cast_natCast m
  fin_cases i <;> simp [toTorus, step, h, h₁]

theorem SpinDifferenceMoments.proof : SpinDifferenceMoments.Stmt := by
  intro n hn a ha p hp
  have hP2 : 2 ≤ ⌈p⌉₊ := by exact_mod_cast hp.trans (Nat.le_ceil p)
  have hpP : ENNReal.ofReal p ≤ ((⌈p⌉₊ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil p)
  set P := ⌈p⌉₊
  obtain ⟨C, hC, h⟩ := RelaxBondMoments.proof n hn a ha P hP2
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨β₀, hβ₀, hb⟩ := h m hm
  refine ⟨β₀, hβ₀, fun β hβ => ⟨?_, ?_⟩⟩
  · intro R _ hR haR x i
    have := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpP).trans (hb β hβ R hR haR x i)
  · intro μ hμ x i
    have : IsProbabilityMeasure μ := (PlaneGibbs.proof n hn β (hβ₀.trans_le hβ) μ hμ).1
    set M := C * √(Real.log (2 + m))
    have hM0 : 0 ≤ M := by positivity
    have hc : Continuous fun q : Config (Site 0 0) n => √β •
        ((q x : Amb n) - (q (x + m • step 0 0 i) : Amb n)) := by fun_prop
    refine (eLpNorm_le_eLpNorm_of_exponent_le hpP).trans ?_
    have ht := hμ.tendsto_local {x, x + m • step 0 0 i}
      (fun q => ‖√β • ((q x : Amb n) - (q (x + m • step 0 0 i) : Amb n))‖ ^ P) (hc.norm.pow P)
      (fun q q' hq => by
        rw [hq x (by simp), hq (x + m • step 0 0 i) (by simp)])
    have hP0 : ((P : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    have key : ∀ᶠ k : ℕ in atTop, ∫ q, ‖√β • (((q ∘ toTorus (k + 3)) x : Amb n) -
        ((q ∘ toTorus (k + 3)) (x + m • step 0 0 i) : Amb n))‖ ^ P
          ∂torusLaw β (k + 3) (k + 3) n ≤ M ^ P := by
      filter_upwards [eventually_ge_atTop ⌈a * rBeta n β⌉₊] with k hk
      have := isProbabilityMeasure_torusLaw (by omega : 0 < n) β (k + 3) (k + 3)
      have hle := hb β hβ (k + 3) (by omega)
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈a * rBeta n β⌉₊ ≤ k + 3)))
        (toTorus (k + 3) x) i
      have hcR : Continuous fun q : Config (Site (k + 3) (k + 3)) n => √β •
        ((q (toTorus (k + 3) x) : Amb n) -
          (q (toTorus (k + 3) x + m • step (k + 3) (k + 3) i) : Amb n)) := by fun_prop
      have hmem : MemLp (fun q : Config (Site (k + 3) (k + 3)) n => √β •
        ((q (toTorus (k + 3) x) : Amb n) -
          (q (toTorus (k + 3) x + m • step (k + 3) (k + 3) i) : Amb n))) P
          (torusLaw β (k + 3) (k + 3) n) :=
        hle.trans_lt ENNReal.ofReal_lt_top
      rw [hmem.eLpNorm_eq_integral_rpow_norm hP0 (ENNReal.natCast_ne_top P)] at hle
      have h2 := (ENNReal.ofReal_le_ofReal_iff hM0).mp hle
      simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at h2
      have hI : 0 ≤ ∫ q : Config (Site (k + 3) (k + 3)) n, ‖√β •
        ((q (toTorus (k + 3) x) : Amb n) -
          (q (toTorus (k + 3) x + m • step (k + 3) (k + 3) i) : Amb n))‖ ^ P
          ∂torusLaw β (k + 3) (k + 3) n := integral_nonneg fun q => by positivity
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hI _) h2 P
      rw [Real.rpow_inv_natCast_pow hI (by omega)] at h3
      simpa only [Function.comp, toTorus_shift] using h3
    have hlim := le_of_tendsto ht key
    have hmem : MemLp (fun q : Config (Site 0 0) n => √β •
        ((q x : Amb n) - (q (x + m • step 0 0 i) : Amb n))) P μ := by
      refine MemLp.of_bound hc.aestronglyMeasurable (√β * 2) (ae_of_all _ fun q => ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.sqrt_nonneg _)
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
      norm_num
    rw [hmem.eLpNorm_eq_integral_rpow_norm hP0 (ENNReal.natCast_ne_top P)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    refine (Real.rpow_le_rpow (integral_nonneg fun q => by positivity) hlim (by positivity)).trans ?_
    rw [Real.pow_rpow_inv_natCast hM0 (by omega)]

end SigmaModel
