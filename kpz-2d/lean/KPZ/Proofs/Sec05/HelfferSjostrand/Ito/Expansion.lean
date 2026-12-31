module

public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Taylor
import KPZ.Proofs.Sec05.HelfferSjostrand.Ito.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# The expectation of the Taylor expansion for (2.4)
-/

open Filter MeasureTheory ProbabilityTheory

namespace KPZ.Foundations.ItoMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {m : ℕ} {ψ : (Fin m → ℝ) → ℝ} {C : ℝ} {N : ℕ}
local notation "V" => Fin m → ℝ

/-- The Hessian evaluated on two vectors depends continuously on the three arguments. -/
public theorem continuous_hessian (hψ : ContDiff ℝ 3 ψ) :
    Continuous (fun z : V × V × V => iteratedFDeriv ℝ 2 ψ z.1 ![z.2.1, z.2.2]) := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by decide)).continuous_fderiv (by decide)
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply] using
    (((hc.comp (continuous_fst : Continuous (Prod.fst : V × V × V → V))).clm_apply
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))

/-- The expected increment equals the first-order drift term and the Hessian contracted with
the noise covariance, up to a cubic error bounded by a polynomial moment. -/
public theorem expectation_expansion (hψ : ContDiff ℝ 3 ψ) (hC : 0 ≤ C)
    (hgr : ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ C * (1 + ‖y‖) ^ N)
    {x y g r : Ω → V} {w : Ω → ℝ} {a : ℝ} {S : Fin m → Fin m → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hg : Measurable g) (hr : Measurable r)
    (hind : IndepFun g x P) (hcent : ∀ i, ∫ ω, g ω i ∂P = 0)
    (hcov : ∀ i j, ∫ ω, g ω i * g ω j ∂P = a ^ 2 * S i j)
    (heq : ∀ᵐ ω ∂P, y ω = x ω + (g ω + r ω))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : ∀ ω, 1 ≤ w ω)
    (hwx : ∀ ω, 1 + ‖x ω‖ ≤ w ω)
    (hwg : ∀ ω, ‖g ω‖ ≤ a * w ω) (hwr : ∀ ω, ‖r ω‖ ≤ a ^ 2 * w ω)
    (hwi : Integrable (fun ω => w ω ^ (N + 3)) P) :
    ‖(∫ ω, ψ (y ω) ∂P) - (∫ ω, ψ (x ω) ∂P) -
      (∫ ω, fderiv ℝ ψ (x ω) (r ω) ∂P) -
      a ^ 2 * (∫ ω, (∑ i, ∑ j, S i j *
        iteratedFDeriv ℝ 2 ψ (x ω) ![Pi.single i 1, Pi.single j 1]) / 2 ∂P)‖ ≤
      C * (3 ^ N * 8 + 2) * a ^ 3 * ∫ ω, w ω ^ (N + 3) ∂P := by
  let L := fderiv ℝ ψ
  let H := iteratedFDeriv ℝ 2 ψ
  have hL : Continuous L := hψ.continuous_fderiv (by decide)
  have heval {u v : Ω → V} (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun ω => L (u ω) (v ω)) := by
    have hc : Continuous (fun z : V × V => L z.1 z.2) :=
      (hL.comp continuous_fst).clm_apply continuous_snd
    exact hc.measurable.comp (hu.prodMk hv)
  have hH {u v : Ω → V} (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun ω => H (x ω) ![u ω, v ω]) :=
    (continuous_hessian hψ).measurable.comp (hx.prodMk (hu.prodMk hv))
  have hnorm (ω : Ω) : 0 ≤ w ω := zero_le_one.trans (hw ω)
  have hgm (ω : Ω) : ‖g ω‖ ≤ w ω :=
    (hwg ω).trans (mul_le_of_le_one_left (hnorm ω) ha')
  have hrm (ω : Ω) : ‖r ω‖ ≤ w ω :=
    (hwr ω).trans (mul_le_of_le_one_left (hnorm ω) (by nlinarith))
  have hdom {F : Ω → ℝ} (hF : Measurable F) {K : ℝ} {k : ℕ} (hK : 0 ≤ K) (hk : k ≤ 3)
      (hb : ∀ᵐ ω ∂P, ‖F ω‖ ≤ K * w ω ^ (N + k)) : Integrable F P := by
    apply (hwi.const_mul K).mono' hF.aestronglyMeasurable
    filter_upwards [hb] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw ω)
      (Nat.add_le_add_left hk _)) hK)
  have hl (ω : Ω) : ‖L (x ω)‖ ≤ C * w ω ^ N := by
    rw [← norm_iteratedFDeriv_one]
    exact (hgr 1 (by decide) _).trans (by gcongr; exact hwx ω)
  have hh (ω : Ω) : ‖H (x ω)‖ ≤ C * w ω ^ N :=
    (hgr 2 (by decide) _).trans (by gcongr; exact hwx ω)
  have hli {u : Ω → V} (hu : Measurable u) (hb : ∀ ω, ‖u ω‖ ≤ w ω) :
      Integrable (fun ω => L (x ω) (u ω)) P := by
    apply hdom (heval hx hu) hC (k := 1) (by decide)
    exact ae_of_all _ fun ω => (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul (hl ω) (hb ω) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hnorm ω) _)))
  have hhi {u v : Ω → V} (hu : Measurable u) (hv : Measurable v)
      (hbu : ∀ ω, ‖u ω‖ ≤ w ω) (hbv : ∀ ω, ‖v ω‖ ≤ w ω) :
      Integrable (fun ω => H (x ω) ![u ω, v ω]) P := by
    apply hdom (hH hu hv) hC (k := 2) (by decide)
    exact ae_of_all _ fun ω => (hessian_le (x ω) (u ω) (v ω)).trans (by
      have h := mul_le_mul (mul_le_mul (hh ω) (hbu ω) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg (hnorm ω) _))) (hbv ω) (norm_nonneg _) (by
          exact mul_nonneg (mul_nonneg hC (pow_nonneg (hnorm ω) _)) (hnorm ω))
      exact h.trans_eq (by rw [pow_add]; ring))
  have hs (i : Fin m) (ω : Ω) : ‖(Pi.single i (1 : ℝ) : V)‖ ≤ w ω := by
    simpa only [Pi.norm_single, norm_one] using hw ω
  have hlin := centered_integral hg hx hL hind hcent (fun i => by
    apply hdom (((measurable_pi_apply i).comp hg).mul (heval hx measurable_const))
      hC (k := 1) (by decide)
    exact ae_of_all _ fun ω => by
      simp only [Pi.mul_apply, Function.comp_apply, norm_mul, pow_succ]
      calc
        _ ≤ w ω * (C * w ω ^ N) := by
          refine mul_le_mul ((norm_le_pi_norm _ _).trans (hgm ω)) ?_ (norm_nonneg _) (hnorm ω)
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by
            have hi : ‖(Pi.single i (1 : ℝ) : V)‖ = 1 := by rw [Pi.norm_single, norm_one]
            rw [hi, mul_one]
            exact hl ω)
        _ = _ := by ring)
  have hentries (i j : Fin m) :
      Integrable (fun ω => H (x ω) ![Pi.single i 1, Pi.single j 1]) P :=
    hhi measurable_const measurable_const (hs i) (hs j)
  have hquad := covariance_integral hg hx hψ hind hcov (fun i j => by
    apply hdom ((((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply j).comp hg)).mul
      (hH measurable_const measurable_const)) hC (k := 2) (by decide)
    exact ae_of_all _ fun ω => by
      simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
      have hentry : ‖H (x ω) ![Pi.single i 1, Pi.single j 1]‖ ≤ C * w ω ^ N := by
        exact (hessian_le (ψ := ψ) (x ω) (Pi.single i 1) (Pi.single j 1)).trans
          (by simpa only [Pi.norm_single, norm_one, mul_one] using hh ω)
      calc
        _ ≤ w ω * w ω * (C * w ω ^ N) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul
            ((norm_le_pi_norm _ _).trans (hgm ω)) ((norm_le_pi_norm _ _).trans (hgm ω))
            (norm_nonneg _) (hnorm ω)) (norm_nonneg _) |>.trans
            (mul_le_mul_of_nonneg_left hentry (mul_nonneg (hnorm ω) (hnorm ω)))
        _ = _ := by rw [pow_add]; ring) hentries
  have hxi : Integrable (fun ω => ψ (x ω)) P := by
    apply hdom (hψ.continuous.measurable.comp hx) hC (k := 0) (by decide)
    exact ae_of_all _ fun ω => by
      simp only [Function.comp_apply, Nat.add_zero]
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := ψ) (x := x ω)]
      exact (hgr 0 (by decide) _).trans (by gcongr; exact hwx ω)
  let F (ω : Ω) := ψ (y ω) - (ψ (x ω) + L (x ω) (g ω) + L (x ω) (r ω) +
    H (x ω) ![g ω, g ω] / 2)
  have hF : Measurable F := (hψ.continuous.measurable.comp hy).sub
    ((((hψ.continuous.measurable.comp hx).add (heval hx hg)).add (heval hx hr)).add
      ((hH hg hg).div_const 2))
  have hFb : ∀ᵐ ω ∂P, ‖F ω‖ ≤ C * (3 ^ N * 8 + 2) * a ^ 3 * w ω ^ (N + 3) := by
    filter_upwards [heq] with ω hω
    dsimp [F, L, H]
    rw [hω]
    exact split_taylor_bound hψ hC hgr _ _ _ ha ha' (hw ω) (hwx ω) (hwg ω) (hwr ω)
  have hFi := (hwi.const_mul (C * (3 ^ N * 8 + 2) * a ^ 3)).mono' hF.aestronglyMeasurable hFb
  have hpoly := ((hxi.add (hli hg hgm)).add (hli hr hrm)).add ((hhi hg hg hgm hgm).div_const 2)
  have hyi : Integrable (fun ω => ψ (y ω)) P :=
    (hFi.add hpoly).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  have hb := (norm_integral_le_integral_norm F).trans
    (integral_mono_ae hFi.norm (hwi.const_mul _) hFb)
  rw [integral_const_mul] at hb
  have hidentity :
      (∫ ω, F ω ∂P) = (∫ ω, ψ (y ω) ∂P) - (∫ ω, ψ (x ω) ∂P) -
        (∫ ω, L (x ω) (r ω) ∂P) -
        a ^ 2 * (∫ ω, (∑ i, ∑ j, S i j * H (x ω) ![Pi.single i 1, Pi.single j 1]) / 2 ∂P) := by
    have hsum₁ := integral_add hxi (hli hg hgm)
    have hsum₂ := integral_add (hxi.add (hli hg hgm)) (hli hr hrm)
    have hsum₃ := integral_add ((hxi.add (hli hg hgm)).add (hli hr hrm))
      ((hhi hg hg hgm hgm).div_const 2)
    have hsub := integral_sub hyi hpoly
    simp only [Pi.add_apply] at hsum₁ hsum₂ hsum₃ hsub
    dsimp only [F]
    rw [hsub, hsum₃, hsum₂, hsum₁, hlin, integral_div, hquad, integral_div]
    ring
  exact hidentity ▸ hb

end KPZ.Foundations.ItoMean
