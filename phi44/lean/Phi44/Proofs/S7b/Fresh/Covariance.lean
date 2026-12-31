module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Fresh.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Covariance from the one-index inverse estimate

The Helffer–Sjöstrand pairing and Cauchy–Schwarz give paper line 1608.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44.Proofs.Fresh

/-- Cauchy–Schwarz written with finite real upper bounds on the two
`eLpNorm`s. -/
public theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfa : eLpNorm f 2 μ ≤ ENNReal.ofReal A) (hgb : eLpNorm g 2 μ ≤ ENNReal.ofReal B) :
    |∫ x, f x * g x ∂μ| ≤ A * B := by
  have hint : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hnorm := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
    (μ := μ) (f := f) (g := g) (fun s t : ℝ => s * t) 1 (continuous_fst.mul continuous_snd)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp only [NNReal.coe_one, one_mul, norm_mul, le_refl])
  simp only [ENNReal.coe_one, one_mul] at hnorm
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm hint, ← eLpNorm_one_eq_lintegral_enorm hint.1,
    ENNReal.ofReal_mul hA]
  exact hnorm.trans (mul_le_mul' hfa hgb)

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Covariance estimate in terms of any real bounds on the coordinate
`L²` norms of the gradients. -/
public theorem covariance_bound (hExist : HSInverse.ExistsUnique.Stmt)
    (hCov : HelfferSjostrand.Covariance.Stmt)
    {V : TorusField (b * n) → ℝ} {p : TorusField n} {c C a : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hV : HasPolyHigherDerivs (conditionalPotential b V p))
    (hconv : HessianGE c (conditionalPotential b V p))
    (hInv : ∀ F u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) F u → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (kernel a (I 0) (I' 0)) * eLpNorm (fun φ => F φ I') 2 (conditionalLaw b V p))
    {F G : TorusField (b * n) → ℝ} (hF : HasExpGradient F) (hG : HasExpGradient G)
    (A B : TorusSite (b * n) → ℝ) (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x)
    (hfa : ∀ x, eLpNorm (sitePartial x F) 2 (conditionalLaw b V p) ≤ ENNReal.ofReal (A x))
    (hgb : ∀ x, eLpNorm (sitePartial x G) 2 (conditionalLaw b V p) ≤ ENNReal.ofReal (B x)) :
    |covariance F G (conditionalLaw b V p)| ≤
      C * (b : ℝ) ^ 2 * ∑ x, ∑ z, A x * kernel a x z * B z := by
  let W := conditionalPotential b V p
  let μ := conditionalLaw b V p
  have hCauchy := (hCov _ W c hc hV hconv).2 F G hF hG
  have hFG := hCauchy.2.2.1
  let D (φ : TorusField (b * n)) (I : Fin 1 → TorusSite (b * n)) := sitePartial (I 0) G φ
  have hD (I : Fin 1 → TorusSite (b * n)) : MemLp (fun φ => D φ I) 2 μ := hFG _
  obtain ⟨u, hu, _, _⟩ := (hExist _ W c hc hV hconv).2 1 le_rfl D hD
  have hFa (x : TorusSite (b * n)) : MemLp (sitePartial x F) 2 μ :=
    ((hCov _ W c hc hV hconv).2 G F hG hF).2.2.1 x
  obtain ⟨hint, hEq⟩ := hCauchy.2.2.2 u hu
  let S (x : TorusSite (b * n)) := C * (b : ℝ) ^ 2 * ∑ z, kernel a x z * B z
  have hS (x : TorusSite (b * n)) : 0 ≤ S x :=
    mul_nonneg (by positivity) (sum_nonneg fun z _ => mul_nonneg (kernel_nonneg _ _ _) (hB z))
  have hux (x : TorusSite (b * n)) :
      eLpNorm (fun φ => u φ fun _ => x) 2 μ ≤ ENNReal.ofReal (S x) := by
    refine (hInv D u hD hu (fun _ => x)).trans ?_
    rw [← (Equiv.funUnique (Fin 1) (TorusSite (b * n))).symm.sum_comp]
    calc
      _ ≤ ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ z, ENNReal.ofReal (kernel a x z * B z) := by
        apply mul_le_mul' le_rfl
        refine sum_le_sum fun z _ => ?_
        rw [ENNReal.ofReal_mul (kernel_nonneg _ _ _)]
        exact mul_le_mul' le_rfl (hgb z)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (kernel_nonneg _ _ _) (hB z)),
          ← ENNReal.ofReal_mul (show 0 ≤ C * (b : ℝ) ^ 2 by positivity)]
  change |covariance F G (gibbsLaw W)| ≤ _
  rw [hEq, integral_finsetSum _ (fun x _ => hint x)]
  calc
    _ ≤ ∑ x, |∫ φ, sitePartial x F φ * u φ (fun _ => x) ∂μ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, A x * S x := sum_le_sum fun x _ =>
      abs_integral_mul_le (hFa x) (hu.memLp _) (hA x) (hS x) (hfa x) (hux x)
    _ = _ := by
      simp only [S, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

end Phi44.Proofs.Fresh
