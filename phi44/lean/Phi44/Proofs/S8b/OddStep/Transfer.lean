module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.OddStep.IntegralBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Interpolation and real components of the conditional mean

The covariance estimate is integrated over the interpolation parameter
as in paper lines 2539–2543.
-/

open Filter MeasureTheory
open scoped ContDiff Topology Matrix

namespace Phi44.Proofs.OddStep

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem gibbs_add_const {X : Type*} [Fintype X] (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext x
  simp_rw [neg_add, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos (-c)).ne']

public theorem law_interp_zero (m : ℕ) (ν t : ℝ) (H : TorusField (b * N) → ℝ) (p : TorusField N) :
    conditionalLaw b (interpEnergy b m (b * N) ν t H 0) p =
      conditionalLaw b (refQuad b m (b * N) ν t) p := by
  congr 1
  funext φ
  simp only [interpEnergy, zero_mul, add_zero]

public theorem law_interp_one (m : ℕ) (ν t : ℝ) (H : TorusField (b * N) → ℝ) (p : TorusField N) :
    conditionalLaw b (interpEnergy b m (b * N) ν t H 1) p = conditionalLaw b H p := by
  unfold conditionalLaw
  rw [← gibbs_add_const (conditionalPotential b H p) (-H 0)]
  congr 1
  funext φ
  simp only [conditionalPotential, interpEnergy, stepV, one_mul]
  ring

public theorem conditional_real_smooth (h : JointCumulant.DerivCoarse.Stmt)
    {H : TorusField (b * N) → ℝ} {c : ℝ} (hc : 0 < c)
    (hH : HasBoundedHigherDerivs H) (hco : ∀ p : TorusField N, HessianGE c (conditionalPotential b H p))
    {F : TorusField (b * N) → ℝ} (hF : HasExpGrowth F) :
    (∀ p : TorusField N, Integrable F (conditionalLaw b H p)) ∧
      ContDiff ℝ ∞ (fun p => ∫ φ, F φ ∂conditionalLaw b H p) := by
  let G : Fin 1 → TorusField (b * N) → ℝ := fun _ => F
  have hd := h b N H c hc hH hco 1 le_rfl G (fun _ => hF)
  refine ⟨fun p => ?_, ?_⟩
  · have hm := (hd.2.2 0 p Fin.elim0).1 {0}
    rw [show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl] at hm
    simpa only [Finset.prod_singleton, Fin.append_left, G] using hm
  · simpa only [jointCumulant_fin_one, G] using hd.2.1

public theorem envelope_growth {N : ℕ} [NeZero N] {a a' : ℝ} (ha : 0 ≤ a) (hle : a ≤ a')
    (r : ℝ) {k : ℕ} (ys : Fin k → TorusSite N) (p : TorusField N) :
    envGrowth r 1 ys (a • p) ≤ envGrowth r 1 ys (a' • p) := by
  simp only [envGrowth, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ha, abs_of_nonneg (ha.trans hle)]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) _)) (Real.exp_nonneg _)

public theorem envelope_pos {N : ℕ} [NeZero N] (r : ℝ) {k : ℕ} (ys : Fin k → TorusSite N)
    (p : TorusField N) : 0 < envGrowth r 1 ys p := by
  simp only [envGrowth, Pi.one_apply, one_mul]
  exact Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) Finset.univ_nonempty

public theorem covariance_integral_bound {f : ℝ → TorusField N → ℝ} {G : TorusField N → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (f u))
    (hG : ContDiff ℝ ∞ G)
    (hi : ∀ p, IntervalIntegrable (fun u => f u p) volume 0 1)
    (he : ∀ p, G p = ∫ u in (0 : ℝ)..1, f u p)
    {B R A : ℝ}
    (hb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ p (ys : Fin 3 → TorusSite N),
      |derivEntry 3 (f u) p ys| ≤ B * envGrowth R 1 ys (A • p))
    (p : TorusField N) (ys : Fin 3 → TorusSite N) :
    |derivEntry 3 G p ys| ≤ B * envGrowth R 1 ys (A • p) := by
  let W (q : TorusField N) := B * envGrowth R 1 ys (A • q)
  have hc : Continuous W := by
    unfold W envGrowth
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  refine le_of_forall_pos_le_add fun d hd => ?_
  have hnear : ∀ᶠ q in 𝓝 p, W q < W p + d :=
    hc.continuousAt.eventually_lt continuousAt_const (lt_add_of_pos_right _ hd)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  exact integral_entry_bound hf hG hi he (fun i => Pi.single (ys i) 1) hs
    (fun u hu q hq => ((hb u hu q ys).trans (hball hq).le))

public theorem complex_conditional_from_parts {H : TorusField (b * N) → ℝ}
    {F : TorusField (b * N) → ℂ}
    (I : (TorusField (b * N) → ℝ) → TorusField N → ℝ)
    (hI : ∀ L ∈ ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)),
      (∀ p, Integrable (L ∘ F) (conditionalLaw b H p)) ∧ ContDiff ℝ ∞ (I (L ∘ F)))
    (he : ∀ L ∈ ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)),
      ∀ p, I (L ∘ F) p = ∫ φ, L (F φ) ∂conditionalLaw b H p) :
    (∀ p, Integrable F (conditionalLaw b H p)) ∧ ContDiff ℝ ∞ (condExpStep b H F) ∧
      ∀ (p : TorusField N) (ys : Fin 3 → TorusSite N),
        ‖derivEntryC 3 (condExpStep b H F) p ys‖ ≤
          |derivEntry 3 (I (Complex.reCLM ∘ F)) p ys| + |derivEntry 3 (I (Complex.imCLM ∘ F)) p ys| := by
  have hr : Complex.reCLM ∈ ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)) := by simp
  have hi : Complex.imCLM ∈ ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)) := by simp
  let R := I (Complex.reCLM ∘ F)
  let J := I (Complex.imCLM ∘ F)
  let LR := Complex.ofRealCLM
  let LJ := Complex.I • Complex.ofRealCLM
  have hF (p : TorusField N) : Integrable F (conditionalLaw b H p) := by
    have hh := ((hI _ hr).1 p).ofReal.add (((hI _ hi).1 p).ofReal.const_mul Complex.I)
    convert hh using 1
    funext φ
    change F φ = ((F φ).re : ℂ) + Complex.I * ((F φ).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hEq : condExpStep b H F = (LR ∘ R) + (LJ ∘ J) := by
    funext p
    change (∫ φ, F φ ∂conditionalLaw b H p) = (R p : ℂ) + Complex.I * (J p : ℂ)
    dsimp only [R, J]
    rw [he _ hr, he _ hi, mul_comm Complex.I]
    exact (integral_re_add_im (hF p)).symm

  have hR : ContDiff ℝ ∞ R := (hI _ hr).2
  have hJ : ContDiff ℝ ∞ J := (hI _ hi).2
  have hLR := LR.contDiff.comp hR
  have hLJ := LJ.contDiff.comp hJ
  refine ⟨hF, by rw [hEq]; exact hLR.add hLJ, fun p ys => ?_⟩
  have hle : (3 : ℕ∞ω) ≤ ∞ := by simp
  rw [hEq, derivEntryC, iteratedFDeriv_add_apply (hLR.of_le hle).contDiffAt (hLJ.of_le hle).contDiffAt,
    LR.iteratedFDeriv_comp_left (hR.of_le hle).contDiffAt le_rfl,
    LJ.iteratedFDeriv_comp_left (hJ.of_le hle).contDiffAt le_rfl, add_apply]
  refine (norm_add_le _ _).trans_eq ?_
  change ‖(derivEntry 3 R p ys : ℂ)‖ + ‖Complex.I * (derivEntry 3 J p ys : ℂ)‖ = _
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

end Phi44.Proofs.OddStep
