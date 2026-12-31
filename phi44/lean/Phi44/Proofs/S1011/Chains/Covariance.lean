module

public import Phi44.Defs.S1011.Chains
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S1011.Chains.Factors
import Phi44.Proofs.S1011.Chains.Pair
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S7b.Shift.Coercive
import Phi44.Proofs.S12.Metric.ConditionalMoments

/-! The covariance with an energy difference in terms of second norms and
summable fine-scale kernels (paper lines 3498–3503). -/

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem chains_lp_mono_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : eLpNorm U 2 μ ≤ ENNReal.ofReal a) : lpNorm U 2 μ ≤ a := by
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The covariance bound before integrating the coarse field. The function
U bounds the conditional second norm of the fine exponential at each site. -/
public theorem chains_covariance_bound (hHS : HelfferSjostrand.Covariance.Stmt)
    (hInv : HSInverse.ExistsUnique.Stmt)
    {V F G : TorusField (b * n) → ℝ} {f : TorusSite (b * n) → TorusSite (b * n) → ℝ}
    (p : TorusField n) {a c D r q : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hD : 0 ≤ D)
    (hV : HasBoundedHigherDerivs V) (hH : HessianGE c (conditionalPotential b V p))
    (hf : IsStarBound F f) (hG : ContDiff ℝ 1 G) (hG₁ : DerivBound r 1 G a)
    (hTransfer : ∀ B u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => B φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) B u →
      ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal D * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (exp (-q * ∑ j, torusDist (I j) (I' j))) *
              eLpNorm (fun φ => B φ I') 2 (conditionalLaw b V p))
    (U : TorusSite (b * n) → ℝ)
    (hU : ∀ z, MemLp (fun φ => exp (4 * |φ z|)) 2 (conditionalLaw b V p) ∧
      lpNorm (fun φ => exp (4 * |φ z|)) 2 (conditionalLaw b V p) ≤ U z) :
    |covariance F G (conditionalLaw b V p)| ≤
      D * a * ∑ x, ∑ z, f x z * (U z * ∑ x', exp (-q * torusDist x x') *
        ∑ y, exp (-r * torusDist y x') * ∑ w, exp (-r * torusDist y w) * U w) := by
  let X := TorusSite (b * n)
  let W := conditionalPotential b V p
  let μ := conditionalLaw b V p
  let dG (φ : TorusField (b * n)) (I : Fin 1 → X) := sitePartial (I 0) G φ
  have hW := (shift_conditional_bounded hV p).hasPolyHigherDerivs
  have hexpG := chains_star_exp_gradient (chains_derivBound_star ha hG hG₁)
  have hCov := (hHS X W c hc hW hH).2 F G (chains_star_exp_gradient hf) hexpG
  have hData (I : Fin 1 → X) : MemLp (fun φ => dG φ I) 2 μ := hCov.2.2.1 (I 0)
  obtain ⟨v, hv, _, _⟩ := (hInv X W c hc hW hH).2 1 (by decide) dG hData
  obtain ⟨hi, hFormula⟩ := hCov.2.2.2 v hv
  let S (x : X) := ∑ y, exp (-r * torusDist y x) * ∑ w, exp (-r * torusDist y w) * U w
  have hU₀ (z : X) : 0 ≤ U z := lpNorm_nonneg.trans (hU z).2
  have hS (x) : 0 ≤ S x := sum_nonneg fun y _ => mul_nonneg (exp_nonneg _)
    (sum_nonneg fun w _ => mul_nonneg (exp_nonneg _) (hU₀ w))
  have hE (z : X) : MemLp (fun φ => exp |(1 : ℝ) * φ z|) 2 μ ∧
      lpNorm (fun φ => exp |(1 : ℝ) * φ z|) 2 μ ≤ U z := by
    have hh (φ : TorusField (b * n)) : exp |(1 : ℝ) * φ z| ≤ exp (4 * |φ z|) := by
      rw [one_mul]
      exact exp_le_exp.mpr (by linarith only [abs_nonneg (φ z)])
    have hm : Continuous (fun φ : TorusField (b * n) => exp |(1 : ℝ) * φ z|) := by fun_prop
    refine ⟨(hU z).1.mono' hm.aestronglyMeasurable (ae_of_all _ fun φ => ?_), ?_⟩
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)] using hh φ
    · refine (lpNorm_mono_real (hU z).1 (fun φ => ?_)).trans (hU z).2
      simpa only [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)] using hh φ
  have hGnorm (I : Fin 1 → X) : lpNorm (fun φ => dG φ I) 2 μ ≤ a * S (I 0) := by
    obtain ⟨hm, hnorm⟩ := metric_conditional_envelope_two (a := 1) (r := r) I μ U hE
    simp only [one_mul, Fin.sum_univ_one] at hm hnorm
    let B (φ : TorusField (b * n)) := envGrowth r 1 I φ
    have hB (φ) : 0 ≤ B φ := by
      unfold B envGrowth
      simp only [Pi.one_apply, one_mul]
      exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
    have hpt (φ) : ‖dG φ I‖ ≤ ‖a • B φ‖ := by
      rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ha (hB φ)), Real.norm_eq_abs]
      simpa only [dG, chains_derivEntry_one, B] using hG₁ φ I
    calc
      _ ≤ lpNorm (a • B) 2 μ := lpNorm_mono_real (hm.const_smul a) (fun φ => by
        simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ha (hB φ))] using hpt φ)
      _ = a * lpNorm B 2 μ := by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm ha
  have hVnorm (x : X) : lpNorm (fun φ => v φ fun _ => x) 2 μ ≤
      D * a * ∑ x', exp (-q * torusDist x x') * S x' := by
    let e : (Fin 1 → X) ≃ X :=
      ⟨fun I => I 0, fun x _ => x, fun I => funext fun j => congrArg I (Subsingleton.elim 0 j), fun _ => rfl⟩
    have hh := hTransfer dG v hData hv (fun _ => x)
    rw [← e.symm.sum_comp] at hh
    simp only [Fin.sum_univ_one] at hh
    have he (x' : X) : e.symm x' = fun _ => x' := rfl
    simp only [he] at hh
    have hbound : (∑ x' : X, ENNReal.ofReal (exp (-q * torusDist x x')) *
          eLpNorm (fun φ => dG φ fun _ => x') 2 μ) ≤
        ENNReal.ofReal (∑ x' : X, exp (-q * torusDist x x') * (a * S x')) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x' _ => mul_nonneg (exp_nonneg _) (mul_nonneg ha (hS x')))]
      apply sum_le_sum
      intro x' _
      rw [ENNReal.ofReal_mul (exp_nonneg _), ← ofReal_lpNorm (hData fun _ => x')]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hGnorm (fun _ => x'))) _
    refine chains_lp_mono_ennreal (mul_nonneg (mul_nonneg hD ha) (sum_nonneg fun _ _ =>
      mul_nonneg (exp_nonneg _) (hS _))) (hh.trans ?_)
    have hb := mul_le_mul_right hbound (ENNReal.ofReal D)
    rw [← ENNReal.ofReal_mul hD] at hb
    convert hb using 1
    congr 1
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change |covariance F G (gibbsLaw W)| ≤ _
  rw [hFormula]
  have hPair := chains_star_pair hf (U := fun φ x => v φ (fun _ => x))
    (fun x => hv.memLp (fun _ => x)) (fun z => (hU z).1)
    (integrable_finsetSum univ fun x _ => by
      simpa only [mul_comm] using hi x)
  have hcomm : (fun φ : X → ℝ => ∑ x, sitePartial x F φ * v φ (fun _ => x)) =
      (fun φ : X → ℝ => ∑ x, v φ (fun _ => x) * sitePartial x F φ) :=
    funext fun _ => sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  refine hPair.trans ?_
  simp only [Finset.mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  calc
    _ ≤ f x z * ((D * a * ∑ x', exp (-q * torusDist x x') * S x') * U z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hVnorm x) (hU z).2 lpNorm_nonneg
        (mul_nonneg (mul_nonneg hD ha) (sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (hS _))))
        (hf.2.1 x z)
    _ = _ := by
      simp only [S, Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Phi44.Proofs
