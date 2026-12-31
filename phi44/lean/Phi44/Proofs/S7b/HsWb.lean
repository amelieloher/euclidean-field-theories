module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsWb.Energy
import Phi44.Proofs.S7b.HsWb.Graph
import Phi44.Proofs.S7b.HsWb.Hinge
import Phi44.Proofs.S7b.HsWb.Norm
import Phi44.Proofs.S7b.HsWb.Pass
import Phi44.Proofs.S7b.HsWb.Radial
import Phi44.Proofs.S7b.HsWb.Weights
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted inverse bound for the Helffer–Sjöstrand operator

For Proposition 7.10 (paper lines 1308–1314), we conjugate the Hessian
and use radial tests on the weak equation. The tests give comparison of
integrated positive parts and hence the estimate in every Lᵖ.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hsWb_compact_comparison {W : (X → ℝ) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W)
    (w : (Fin k → X) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hH : ∀ y (v : (Fin k → X) → ℝ), lam * ∑ I, (w I * v I) ^ 2 ≤
      ∑ I, w I ^ 2 * v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)))
    (v : (X → ℝ) → (Fin k → X) → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (n : ℕ) (t : ℝ) :
    (∫ y, hsWb_gate n t (hsWb_size (fun I => w I * v y I)) *
      (hsWb_size (fun I => w I * v y I) -
        lam⁻¹ * hsWb_size (fun I => w I * hsOperator W v y I)) ∂gibbsLaw W) ≤ 0 := by
  let := hP
  let μ := gibbsLaw W
  let r (y : X → ℝ) := hsWb_size (fun I => w I * v y I)
  let s (y : X → ℝ) := hsWb_size (fun I => w I * hsOperator W v y I)
  let Q (y : X → ℝ) := ∑ I, (w I * v y I) ^ 2
  let a := hsWb_radial n t
  let z (y : X → ℝ) (I : Fin k → X) := a (Q y) * (w I ^ 2 * v y I)
  have hQ : ContDiff ℝ ∞ Q :=
    ContDiff.sum fun I _ => (contDiff_const.mul (smooth_component hv I)).pow 2
  have ha := hsWb_radial_comp_smooth hQ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) n t
  have hz : ContDiff ℝ ∞ z :=
    (contDiff_pi).mpr fun I => ha.mul (contDiff_const.mul (smooth_component hv I))
  have hzc : HasCompactSupport z := by
    apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
    intro y hy
    by_contra hn
    have he : v y = 0 := image_eq_zero_of_notMem_tsupport hn
    exact hy (funext fun I => by simp [z, he])
  have hpair : Integrable (fun y => ∑ I, z y I * hsOperator W v y I) μ :=
    integrable_finsetSum _ fun I _ =>
      (hsTest_memLp hz hzc I).integrable_mul (hsTest_operator_memLp hW hv hc I)
  have hr : Integrable r μ := (hsWb_memLp_size (p := 2) (by norm_num) (fun I =>
    (hsTest_memLp (μ := μ) hv hc I).const_mul' (w I))).integrable (by norm_num)
  have hs : Integrable s μ := (hsWb_memLp_size (p := 2) (by norm_num) (fun I =>
    (hsTest_operator_memLp (μ := μ) hW hv hc I).const_mul' (w I))).integrable (by norm_num)
  let χ (y : X → ℝ) := hsWb_gate n t (r y)
  have hχm := (hsWb_gate_continuous n t).comp_aestronglyMeasurable hr.aestronglyMeasurable
  have hχb : ∀ᵐ y ∂μ, ‖χ y‖ ≤ 1 :=
    ae_of_all _ fun y => by
      obtain ⟨hb₀, hb₁⟩ := hsWb_gate_bounds n t (r y) (hsWb_size_nonneg _)
      simpa only [χ, Real.norm_eq_abs, abs_of_nonneg hb₀] using hb₁
  have hχr : Integrable (fun y => χ y * r y) μ := hr.bdd_mul hχm hχb
  have hχs : Integrable (fun y => χ y * s y) μ := hs.bdd_mul hχm hχb
  have htest := hsWb_compact_radial hP hW w lam hH v hv hc a (deriv a)
    (fun q _ => hsWb_radial_nonneg_of_nonneg n t q)
    (fun q hq => (hsWb_radial_deriv n t q hq).2)
    (fun q hq => (hsWb_radial_deriv n t q hq).1) ha
  have hsq (y) : r y ^ 2 = Q y := hsWb_size_sq _
  have he (y) : hsWb_gate n t (r y) = r y * a (Q y) := by
    rw [hsWb_gate, hsq]
  have hleft : (∫ y, a (Q y) * (lam * Q y) ∂μ) =
      lam * ∫ y, χ y * r y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    change a (Q y) * (lam * Q y) = lam * (hsWb_gate n t (r y) * r y)
    rw [he, ← hsq]
    ring
  have hright : (∫ y, ∑ I, z y I * hsOperator W v y I ∂μ) ≤
      ∫ y, χ y * s y ∂μ := by
    refine integral_mono hpair hχs fun y => ?_
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
      (f := fun I => w I * v y I) (g := fun I => w I * hsOperator W v y I)
    have hh := mul_le_mul_of_nonneg_left hcs (hsWb_radial_nonneg_of_nonneg n t (Q y))
    change a (Q y) * (∑ I, (w I * v y I) * (w I * hsOperator W v y I)) ≤
      a (Q y) * (r y * s y) at hh
    calc
      _ = a (Q y) * ∑ I, (w I * v y I) * (w I * hsOperator W v y I) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by dsimp [z]; ring
      _ ≤ _ := hh.trans_eq (by change _ = hsWb_gate n t (r y) * s y; rw [he]; ring)
  have hbound : lam * (∫ y, χ y * r y ∂μ) ≤ ∫ y, χ y * s y ∂μ :=
    (hleft.symm.trans_le htest).trans hright
  have hχs' : Integrable (fun y => χ y * (lam⁻¹ * s y)) μ := by
    simpa only [mul_left_comm] using hχs.const_mul lam⁻¹
  have hsub : (∫ y, χ y * (r y - lam⁻¹ * s y) ∂μ) =
      (∫ y, χ y * r y ∂μ) - lam⁻¹ * ∫ y, χ y * s y ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hχr hχs']
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  change (∫ y, χ y * (r y - lam⁻¹ * s y) ∂μ) ≤ 0
  rw [hsub, sub_nonpos, ← div_eq_inv_mul]
  exact (le_div_iff₀ hlam).mpr (by simpa only [mul_comm] using hbound)

private theorem hsWb_weighted_size (h1 : HSInverse.ExistsUnique.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] {W : (X → ℝ) → ℝ} {c : ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hc : 0 < c)
    (hW : HasPolyHigherDerivs W) (hH : HessianGE c W)
    {k : ℕ} (hk : 1 ≤ k) {F u : (X → ℝ) → (Fin k → X) → ℝ} (hu : IsHSInverse W F u)
    (w : (Fin k → X) → ℝ) (hw : ∀ I, 0 ≤ w I) {lam : ℝ} (hlam : 0 < lam)
    (hHess : ∀ y (v : (Fin k → X) → ℝ), lam * ∑ I, (w I * v I) ^ 2 ≤
      ∑ I, w I ^ 2 * v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
        v (Function.update I j x)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun y => hsWb_size (fun I => w I * u y I)) p (gibbsLaw W) ≤
      ENNReal.ofReal lam⁻¹ * eLpNorm (fun y => hsWb_size (fun I => w I * F y I)) p (gibbsLaw W) := by
  let := hP
  let μ := gibbsLaw W
  obtain ⟨v, hv, hvt, hFt⟩ := hsWb_graph_approx h1 hc hW hH hk hu
  let V (n : ℕ) := hsOperator W (v n)
  let r (y : X → ℝ) := hsWb_size (fun I => w I * u y I)
  let s (y : X → ℝ) := lam⁻¹ * hsWb_size (fun I => w I * F y I)
  let rN (n : ℕ) (y : X → ℝ) := hsWb_size (fun I => w I * v n y I)
  let sN (n : ℕ) (y : X → ℝ) := lam⁻¹ * hsWb_size (fun I => w I * V n y I)
  have hvLp (n I) := hsTest_memLp (μ := μ) (hv n).1 (hv n).2 I
  have hVLp (n I) := hsTest_operator_memLp (μ := μ) hW.contDiff (hv n).1 (hv n).2 I
  have h₁₂ : 1 ≤ (2 : ℝ≥0∞) := by norm_num
  have hr : MemLp r 2 μ := hsWb_memLp_size h₁₂ (fun I => (hu.memLp I).const_mul' (w I))
  have hs : MemLp s 2 μ :=
    (hsWb_memLp_size h₁₂ (fun I => (hu.rhsMemLp I).const_mul' (w I))).const_mul' lam⁻¹
  have hrN (n) : MemLp (rN n) 2 μ :=
    hsWb_memLp_size h₁₂ (fun I => (hvLp n I).const_mul' (w I))
  have hsN (n) : MemLp (sN n) 2 μ :=
    (hsWb_memLp_size h₁₂ (fun I => (hVLp n I).const_mul' (w I))).const_mul' lam⁻¹
  have hrT : Tendsto (fun n => eLpNorm (rN n - r) 2 μ) atTop (𝓝 0) :=
    hsWb_tendsto_size hvLp hu.memLp hvt w hw
  have hsT : Tendsto (fun n => eLpNorm (sN n - s) 2 μ) atTop (𝓝 0) := by
    have ht := hsWb_tendsto_size hVLp hu.rhsMemLp hFt w hw
    have hh := ENNReal.Tendsto.const_mul ht (a := ENNReal.ofReal lam⁻¹) (by simp)
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    change _ = eLpNorm (fun y => lam⁻¹ * hsWb_size (fun I => w I * V n y I) -
      lam⁻¹ * hsWb_size (fun I => w I * F y I)) 2 μ
    simp_rw [← mul_sub]
    rw [hsWb_eLpNorm_mul _ (inv_nonneg.mpr hlam.le)]
  let qN (n : ℕ) := rN n - sN n
  let q := r - s
  have hq : Integrable q μ := (hr.sub hs).integrable h₁₂
  have hqN (n) : Integrable (qN n) μ := ((hrN n).sub (hsN n)).integrable h₁₂
  have hqT : Tendsto (fun n => eLpNorm (qN n - q) 1 μ) atTop (𝓝 0) := by
    have ht := hrT.add hsT
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) fun n => ?_
    have hnorm := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := qN n - q) h₁₂
    refine hnorm.trans ?_
    change eLpNorm (rN n - sN n - (r - s)) 2 μ ≤ _
    rw [show rN n - sN n - (r - s) = (rN n - r) + -(sN n - s) by abel]
    exact (eLpNorm_add_le h₁₂).trans_eq (by rw [eLpNorm_neg])
  have hhinge (t : ℝ) (ht : 0 ≤ t) :
      (∫ y, max (r y - t) 0 ∂μ) ≤ ∫ y, max (s y - t) 0 ∂μ := by
    have hb (m) : (∫ y, hsWb_gate m t (r y) * q y ∂μ) ≤ 0 :=
      hsWb_pass_radial (fun n => (hrN n).aestronglyMeasurable) hrT hqN hq hqT
        (hsWb_gate_continuous m t) (fun n y => by
          obtain ⟨ha, hb⟩ := hsWb_gate_bounds m t (rN n y) (hsWb_size_nonneg _)
          simpa only [abs_of_nonneg ha] using hb)
        (fun n => hsWb_compact_comparison hP hW.contDiff w hlam hHess (v n) (hv n).1 (hv n).2 m t)
    have hlim : Tendsto (fun m => ∫ y, hsWb_gate m t (r y) * q y ∂μ) atTop
        (𝓝 (∫ y, (if t < r y then 1 else 0) * q y ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => |q y|)
        (fun m => ((hsWb_gate_continuous m t).comp_aestronglyMeasurable hr.aestronglyMeasurable).mul
          hq.aestronglyMeasurable) hq.abs (fun m => ae_of_all _ fun y => ?_)
        (ae_of_all _ fun y => (hsWb_gate_tendsto t (r y) ht (hsWb_size_nonneg _)).mul_const _)
      obtain ⟨ha, hb⟩ := hsWb_gate_bounds m t (r y) (hsWb_size_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
      exact mul_le_of_le_one_left (abs_nonneg _) hb
    exact hsWb_hinge_of_superlevel (hr.integrable h₁₂) (hs.integrable h₁₂) t
      (le_of_tendsto hlim (Eventually.of_forall hb))
  have hf := hsWb_eLpNorm_of_hinge (hr.integrable h₁₂) (hs.integrable h₁₂)
    (fun _ => hsWb_size_nonneg _) (fun _ => mul_nonneg (inv_nonneg.mpr hlam.le) (hsWb_size_nonneg _))
    hhinge hp
  rwa [hsWb_eLpNorm_mul _ (inv_nonneg.mpr hlam.le)] at hf

/-- Proposition 7.10, paper lines 1308–1314, in the scale-free formulation. -/
public theorem hsInverseWeightedBound_of (h1 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h2 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.HSInverse.WeightedBound.Stmt := by
  intro X _ _ W c κ d hc hκ hW hH hd hConj
  have hW₂ : ContDiff ℝ 2 W := hW.contDiff.of_le (by simp)
  obtain ⟨hρ, hP, _⟩ := h2 X W c hc hW₂ hH
  refine ⟨hρ, ?_⟩
  intro k hk p hp F u _ hFp hu T
  let w (I : Fin k → X) := Real.exp (-∑ j, d (I j) (T j))
  have hw (I) : 0 ≤ w I := (Real.exp_pos _).le
  have hwT : w T = 1 := by simp [w, hd]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκk : κ ≤ k * κ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hκ.le
  have hpos : 0 < (k : ℝ) * κ := hκ.trans_le hκk
  have hHess (y : X → ℝ) (v : (Fin k → X) → ℝ) :
      (k * κ) * ∑ I, (w I * v I) ^ 2 ≤
        ∑ I, w I ^ 2 * v I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y *
          v (Function.update I j x)) := by
    refine (hsWb_tensor_ge hW₂ κ d hConj T y (fun I => w I * v I)).trans_eq ?_
    have hcancel (I : Fin k → X) : Real.exp (∑ i, d (I i) (T i)) * (w I * v I) = v I := by
      dsimp only [w]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    simp only [hcancel]
    refine Finset.sum_congr rfl fun I _ => ?_
    change w I * v I * (w I * _) = _
    ring
  have hf := hsWb_weighted_size h1 hP hc hW.hasPolyHigherDerivs hH hk hu w hw hpos hHess hp
  have hs := hsWb_eLpNorm_size_le hp
    (fun I => ((hFp I).const_mul' (w I)).aestronglyMeasurable)
  have hcoord : eLpNorm (fun y => u y T) p (gibbsLaw W) ≤
      eLpNorm (fun y => hsWb_size (fun I => w I * u y I)) p (gibbsLaw W) := by
    apply eLpNorm_mono_real (hu.memLp T).aestronglyMeasurable
    intro y
    simpa only [Real.norm_eq_abs, hwT, one_mul] using hsWb_abs_le_size (fun I => w I * u y I) T
  refine hcoord.trans (hf.trans ((mul_le_mul_right hs _).trans ?_))
  simp_rw [hsWb_eLpNorm_mul _ (hw _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hκ hκk)) _

end Phi44.Proofs
