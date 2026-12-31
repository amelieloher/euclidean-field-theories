module

public import YMFlow.M1.Proofs.Maxwell.Assemble
public import YMFlow.M1.Proofs.Maxwell.Fourier
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.XU1
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# Step 1 of Statement 4.18: the integrand on `[-π,π]⁴` (helper of Maxwell)

Where `|h(k)|² ≠ 0` (all of `[-π,π]⁴` but `0`), `C_m = Π Ĝ_m Π` (Statement 4.10); `Π` has entries
bounded by `2`, so the entries of `C_m` are integrable on `[-π,π]⁴` (`Ĝ_m` is, Statement 4.11(o)), and
the integrand of `⟨curl*1_p, C_m curl*1_{p+Re₄}⟩` is `I_m e_R` almost everywhere.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory Matrix

namespace YMFlow.M1.Maxwell

open YMFlow

theorem integrableOn_piGpi (G : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hG : ∀ i j, IntegrableOn (fun k => G k i j) kbox) (i j : Dir) :
    IntegrableOn (fun k => (piK k * G k * piK k) i j) kbox := by
  simp only [Matrix.mul_apply]
  refine integrable_finsetSum _ fun c _ => ?_
  refine Integrable.mul_bdd (c := 2) ?_ (Lib.Misc.measurable_piK c j).aestronglyMeasurable
    (Eventually.of_forall fun k => Lib.Misc.norm_piK_le k c j)
  refine integrable_finsetSum _ fun a _ => ?_
  exact (hG a c).bdd_mul (c := 2) (Lib.Misc.measurable_piK i a).aestronglyMeasurable
    (Eventually.of_forall fun k => Lib.Misc.norm_piK_le k i a)

theorem integrableOn_Cm (Cm G : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hCm : ∀ k, hsq k ≠ 0 → Cm k = piK k * G k * piK k)
    (hG : ∀ i j, IntegrableOn (fun k => G k i j) kbox) (i j : Dir) :
    IntegrableOn (fun k => Cm k i j) kbox := by
  refine (integrableOn_piGpi G hG i j).congr_fun_ae ?_
  filter_upwards [Lib.Gaussian.ae_kbox_ne] with k hk
  rw [hCm k hk.2]

/-- The integrand is `I_m e_R` almost everywhere on `[-π,π]⁴`. -/
theorem integral_eq_Gk (b r m : ℕ) (Cm : (Dir → ℝ) → Matrix Dir Dir ℂ)
    (hCm : ∀ k, hsq k ≠ 0 → Cm k = piK k * Ghat b r m (realK k) * piK k) (x : Pt ℤ) (R : ℤ) :
    ∫ k in kbox, star (fourierField (curlTest (x, plane12)) k) ⬝ᵥ
        (Cm k *ᵥ fourierField (curlTest (x + R • unit 3, plane12)) k) =
      ∫ k in kbox, Gk b r m k * Lib.Gaussian.wave (-(R : ℝ)) (k 3) := by
  refine integral_congr_ae ?_
  filter_upwards [Lib.Gaussian.ae_kbox_ne] with k hk
  rw [hCm k hk.2, integrand_eq x R k _ fun i j hij => Lib.Laplace.Ghat_offdiag b r m _ hij, mul_comm]
  rfl

theorem integrableOn_Gk (b r m : ℕ)
    (hG : ∀ i j, IntegrableOn (fun k => Ghat b r m (realK k) i j) kbox) (R : ℝ) :
    IntegrableOn (fun k => Gk b r m k * Lib.Gaussian.wave R (k 3)) kbox := by
  have hm : ∀ α : Dir, AEStronglyMeasurable (fun k : Dir → ℝ => (hsqc (k α) : ℂ))
      (volume.restrict kbox) := fun α =>
    (Complex.measurable_ofReal.comp
      (continuous_hsqc.measurable.comp (measurable_pi_apply α))).aestronglyMeasurable
  have h1 : IntegrableOn (fun k => (hsqc (k 1) : ℂ) * Ghat b r m (realK k) 0 0) kbox :=
    (hG 0 0).bdd_mul (c := 4) (hm 1) (Eventually.of_forall fun k => norm_hsqc_le _)
  have h2 : IntegrableOn (fun k => (hsqc (k 0) : ℂ) * Ghat b r m (realK k) 1 1) kbox :=
    (hG 1 1).bdd_mul (c := 4) (hm 0) (Eventually.of_forall fun k => norm_hsqc_le _)
  exact (h1.add h2).mul_bdd (c := 1) (measurable_wave3 R).aestronglyMeasurable
    (Eventually.of_forall fun k => by rw [Lib.Gaussian.norm_wave])

end YMFlow.M1.Maxwell
