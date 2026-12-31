module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Free.Sizes
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Kernel
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Lemma 20.9, Comparison with the free chain

Paper `paper/phi44eps.tex`, `l.lower.free` (line 8964). The target is `lowerFreeComparison`. The six bounds are assembled from

* `Free/Defect.lean` and `Free/Pathwise.lean`: the bound of the differences along each path by the time integral `Z_t(x)`;
* `Free/Moments.lean`: the moments of `Z_t(x)`;
* `Free/Law.lean` and `Free/Sizes.lean`: the means and the variances.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerFree

open LowerKernel MovingWeights

variable {B : LowerBlock}

/-! ### From the bound along a path to the moments -/

private theorem moment_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {A C ρ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hX : AEMeasurable X P)
    (h : ∀ᵐ ω ∂P, |X ω| ≤ A * Z ω) (n : ℕ) (hZ : Integrable (fun ω => Z ω ^ (n + 1)) P ∧ ∫ ω, Z ω ^ (n + 1) ∂P ≤ 2 ^ (n + 1) * (C * (2 * ρ) ^ (9 * (n + 1)))) :
    Integrable (fun ω => |X ω| ^ (n + 1)) P ∧ ∫ ω, |X ω| ^ (n + 1) ∂P ≤ (2 ^ 10 * (1 + C) * A * ρ ^ 9) ^ (n + 1) := by
  have h1 : ∀ᵐ ω ∂P, |X ω| ^ (n + 1) ≤ A ^ (n + 1) * Z ω ^ (n + 1) := h.mono fun ω hω => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have h2 : Integrable (fun ω => |X ω| ^ (n + 1)) P := by
    refine Integrable.mono' (hZ.1.const_mul (A ^ (n + 1))) ((continuous_abs.measurable.comp_aemeasurable hX).pow_const _).aestronglyMeasurable (h1.mono fun ω hω => ?_)
    rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  refine ⟨h2, ?_⟩
  have h3 : C ≤ (1 + C) ^ (n + 1) := (by linarith : C ≤ 1 + C).trans (le_self_pow₀ (by linarith) n.succ_ne_zero)
  calc _ ≤ ∫ ω, A ^ (n + 1) * Z ω ^ (n + 1) ∂P := integral_mono_ae h2 (hZ.1.const_mul _) h1
    _ ≤ A ^ (n + 1) * (2 ^ (n + 1) * (C * (2 * ρ) ^ (9 * (n + 1)))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hZ.2 (pow_nonneg hA _)
    _ ≤ A ^ (n + 1) * (2 ^ (n + 1) * ((1 + C) ^ (n + 1) * (2 * ρ) ^ (9 * (n + 1)))) := by gcongr
    _ = _ := by
        rw [pow_mul (2 * ρ), ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        ring

/-! ### The kernel `f_t` -/

/-- The weighted sum of `f_t`, from Lemma 20.5(i). -/
private theorem wsum_fKer_le {t E : ℝ} (hlt : 1 ≤ B.len t) (hE : 0 ≤ E)
    (h : ∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ E * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ 15) : wsum (B.len t) 9 (B.fKer t) ≤ 64 * E := by
  have hl := one_pos.trans_le hlt
  refine (wsum_le_of_abs_le hlt 9 (B := E * B.len t ^ (-3 : ℝ)) (by positivity) fun x => ?_).trans_eq ?_
  · have h1 : 0 ≤ B.len t * B.gradAt (B.kKer t) x := mul_nonneg hl.le (Real.sqrt_nonneg _)
    rw [← div_eq_mul_inv]
    exact le_trans (by linarith [abs_nonneg (B.kKer t x)]) (h x)
  · rw [Real.rpow_neg hl.le, Real.rpow_ofNat]
    field_simp

/-! ### One block -/

/-- The bounds that are used at one level `t` of a block. -/
private structure Level (B : LowerBlock) (t D E F M : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  t_nonneg : 0 ≤ t
  D_nonneg : 0 ≤ D
  M_nonneg : 0 ≤ M
  F_nonneg : 0 ≤ F
  defect : ∀ s ∈ Icc 0 t, ∀ (k : B.Fld) (x : TorusSite B.N), |(B.mat (B.symHeat s) *ᵥ freeDefect B s k) x| ≤ D * B.ε * B.len s ^ (-((3 + B.α) / 2)) * B.ρ s k x ^ 9
  free : ∀ s ∈ Icc 0 t, wsum (B.len s) 9 (B.op (B.symU s t)) ≤ E
  inv_d : ∀ s, (B.d s)⁻¹ ≤ M * B.len s ^ B.α
  fKer : wsum (B.len t) 9 (B.fKer t) ≤ 64 * F
  fU : wsum (B.len 0) 1 (B.op (B.symF t * B.symU 0 t)) ≤ F * Real.exp (-(B.α * t))
  cov : ∀ x, |B.op (B.symCov t t) x| ≤ F * B.len t ^ (-3 : ℝ)

namespace Level

variable {t D E F M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {k : B.Fld} {Q : Ω → ℝ → B.Fld}

private theorem E_nonneg (h : Level B t D E F M) : 0 ≤ E := (wsum_nonneg (B.len_pos h.r_pos t) 9 _).trans (h.free t ⟨h.t_nonneg, le_rfl⟩)

private theorem aemeasurable_free (h : Level B t D E F M) (hch : B.IsChainFrom 0 k φ H P) (hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) (x : TorusSite B.N) : AEMeasurable (fun ω => Q ω t x) P :=
  ((freeChain B h.ε_pos h.ε_le h.param h.r_pos).2 k Ω P φ H hch Q hQ).1.aemeasurable (⟨t, h.t_nonneg⟩, x)

private theorem aemeasurable_u {q : Ω → B.Fld} (hq : ∀ x, AEMeasurable (fun ω => q ω x) P) (t : ℝ) (x : TorusSite B.N) : AEMeasurable (fun ω => B.u t (q ω) x) P := by
  change AEMeasurable (fun ω => (B.d t)⁻¹ * ∑ y, B.mat (B.symF t) x y * q ω y) P
  exact (Finset.aemeasurable_fun_sum _ fun y _ => (hq y).const_mul _).const_mul _

/-- The two differences, for `m = n + 1`. -/
private theorem moments (h : Level B t D E F M) (hch : B.IsChainFrom 0 k φ H P) (hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (x : TorusSite B.N)
    (hS : ∀ s ∈ Icc 0 t, Integrable (fun k' => B.ρ s k' x ^ (9 * (n + 1))) (B.stepLaw 0 s k) ∧
      ∫ k', B.ρ s k' x ^ (9 * (n + 1)) ∂B.stepLaw 0 s k ≤ C * (1 + Real.exp (-((3 - B.α) * (s - 0) / 2)) * B.ρ 0 k x) ^ (9 * (n + 1))) :
    (Integrable (fun ω => |B.path H ω t x - Q ω t x| ^ (n + 1)) P ∧
      ∫ ω, |B.path H ω t x - Q ω t x| ^ (n + 1) ∂P ≤ (2 ^ 11 * (1 + C) * (E * D) * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9) ^ (n + 1)) ∧
    (Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ (n + 1)) P ∧
      ∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ (n + 1) ∂P ≤
        (2 ^ 17 * (1 + C) * (E * D) * M * F * B.ε * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ (n + 1)) := by
  have hP := hch.isProbabilityMeasure
  obtain ⟨hε, hε1, hg, hr, ht, hD, hM, hF, hdef, hfree, hinv, hf, -, -⟩ := id h
  have hE := h.E_nonneg
  have hl := B.len_pos hr t
  have hd := d_pos hε hε1 hr t
  have hρ : 0 ≤ B.ρ 0 k x := zero_le_one.trans (one_le_rho hr 0 k x)
  obtain ⟨β, -, hrep⟩ := exists_representation hε hε1 hg hr hch
  have hc : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0) := hrep.mono fun ω hω => hω.1
  have hZ := moment_weightInt_le hε hε1 hg hr hch hc ht hC n x hS
  have hpm (y : TorusSite B.N) : AEMeasurable (fun ω => B.path H ω t y) P := ((measurable_pi_apply y).comp (map_path hε hε1 hg hr hch ht).1).aemeasurable
  have hqm := h.aemeasurable_free hch hQ
  set A : ℝ := 2 * E * D * B.ε * B.len t ^ (-((3 + B.α) / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hb : ∀ᵐ ω ∂P, ∀ y, |B.path H ω t y - Q ω t y| ≤ A * weightInt B (B.path H ω) t y := by
    filter_upwards [hc, hQ] with ω h1 h2 y using abs_sub_le hε hε1 hg hr h1 h2 ht hD hdef hfree y
  have hb' : ∀ᵐ ω ∂P, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ≤ (B.d t)⁻¹ * (64 * F) * A * weightInt B (B.path H ω) t x := by
    filter_upwards [hc, hb] with ω h1 h2 using abs_u_sub_le hr h1 ht hA0 hd h2 hf x
  have h1 := moment_of_ae_le hA0 hC hρ ((hpm x).sub (hqm x)) (hb.mono fun ω hω => hω x) n hZ
  have h2 := moment_of_ae_le (by positivity) hC hρ ((aemeasurable_u hpm t x).sub (aemeasurable_u hqm t x)) hb' n hZ
  refine ⟨⟨h1.1, h1.2.trans_eq ?_⟩, h2.1, h2.2.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
  · congr 1
    rw [hA]
    ring
  · have h3 : B.len t ^ B.α * B.len t ^ (-((3 + B.α) / 2)) = B.len t ^ (-((3 - B.α) / 2)) := by
      rw [← Real.rpow_add hl]
      congr 1
      ring
    calc _ = 2 ^ 17 * (1 + C) * (E * D) * F * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9 * (B.d t)⁻¹ := by rw [hA]; ring
      _ ≤ 2 ^ 17 * (1 + C) * (E * D) * F * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9 * (M * B.len t ^ B.α) := mul_le_mul_of_nonneg_left (hinv t) (by positivity)
      _ = _ := by rw [← h3]; ring

/-- The means and the variances. -/
private theorem means (h : Level B t D E F M) (hch : B.IsChainFrom 0 k φ H P) (hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) (x : TorusSite B.N) :
    |∫ ω, Q ω t x ∂P| ≤ E * Real.exp (-((3 - B.α) * t / 2)) * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ∧
    |∫ ω, B.u t (Q ω t) x ∂P| ≤ M * F * Real.exp (-(B.α * t)) * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ∧
    Var[fun ω => Q ω t x; P] = B.op (fun X => (B.symD t X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X) 0 ∧
    Var[fun ω => B.u t (Q ω t) x; P] ≤ M * (64 * F) * F * B.len t ^ (-(3 - B.α)) := by
  have hP := hch.isProbabilityMeasure
  obtain ⟨hε, hε1, hg, hr, ht, -, hM, hF, -, hfree, hinv, hf, hfU, hcov⟩ := id h
  obtain ⟨hG, hmean, hc1, hc2⟩ := (freeChain B hε hε1 hg hr).2 k Ω P φ H hch Q hQ
  have hqm := h.aemeasurable_free hch hQ
  have hqi (y : TorusSite B.N) : Integrable (fun ω => Q ω t y) P := (hG.hasGaussianLaw_eval (⟨t, ht⟩, y)).integrable
  have hu : ∫ ω, B.u t (Q ω t) x ∂P = B.u t (fun y => ∫ ω, Q ω t y ∂P) x := by
    change ∫ ω, (B.d t)⁻¹ * ∑ y, B.mat (B.symF t) x y * Q ω t y ∂P = (B.d t)⁻¹ * ∑ y, B.mat (B.symF t) x y * ∫ ω, Q ω t y ∂P
    rw [integral_const_mul, integral_finsetSum _ fun y _ => (hqi y).const_mul _]
    simp only [integral_const_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmean t ht x]
    exact mean_le hε1 hr (hfree 0 ⟨le_rfl, ht⟩) k x
  · rw [hu, funext (hmean t ht)]
    exact mean_u_le hε hε1 hr ht hF hM (hinv 0) hfU k x
  · rw [← covariance_self (hqm x), (hc1 t t ht le_rfl x x).1, sub_self]
  · rw [← covariance_self (aemeasurable_u hqm t x), hc2 t t ht ht x x, sub_self]
    exact (le_abs_self _).trans (variance_u_le hε hε1 hr hM hF (hinv t) hf hcov)

end Level

/-- The bounds at one level hold in the setting of Section 20. -/
private theorem level_of {Cl Ch Cu M D₀ D₁ t : ℝ} (hCh : 0 ≤ Ch) (hM : 0 ≤ M) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hΞ : 0 < B.Ξ) (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam))
    (hr : 0 < B.r₀) (ht : t ∈ Icc 0 B.last) (hlast : 1 ≤ B.len B.last)
    (hl : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
      (∀ x, |B.fKer t x| + |B.kKer t x| + B.len t * B.gradAt (B.kKer t) x ≤ B.Ξ ^ Cl * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ 15) ∧
      ∑ x, |B.op (B.symF t * B.symU s t) x| * (1 + torusNorm x / B.len s) ^ 15 ≤ B.Ξ ^ Cl * Real.exp (-(B.α * (t - s))) ∧
      ∀ x, |B.op (B.symKer s t) x| + |B.op (B.symCov s t) x| + B.len s * B.gradAt (B.op (B.symCov s t)) x ≤
        B.Ξ ^ Cl * Real.exp (-((0 : ℕ) * (t - s))) * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ 15)
    (hh : ∀ s, 1 ≤ B.len s → wsum (B.len s) 9 (B.op (B.symHeat s)) ≤ Ch) (hU : ∀ s t : ℝ, s ≤ t → 1 ≤ B.len t → wsum (B.len s) 9 (B.op (B.symU s t)) ≤ Cu)
    (hd : ∀ s, (B.d s)⁻¹ ≤ M * B.len s ^ B.α)
    (h0 : ∀ s ∈ Icc (-1) B.last, ∀ x y : TorusSite B.N, |(B.mat (B.symHeat s) * B.thetaFree s) x y| ≤ D₀ * B.ε * B.len s ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len s) ^ 100)
    (h1 : ∀ s ∈ Icc (-1) B.last, ∀ (k : B.Fld) (x : TorusSite B.N), (∀ y, 0 ≤ B.theta s k x y) ∧
      ∑ y, (1 + torusNorm (x - y) / B.len s) ^ 60 * B.theta s k x y ≤ D₁ * B.ε * B.ρ s k x ^ 8) : Level B t (Ch * D₁ + 64 * D₀) Cu (B.Ξ ^ Cl) M := by
  have hlen (s : ℝ) (hs : s ≤ B.last) : 1 ≤ B.len s := hlast.trans (len_anti hr hs)
  have hlt := hlen t ht.2
  have hF : 0 ≤ B.Ξ ^ Cl := (Real.rpow_pos_of_pos hΞ _).le
  refine ⟨hε, hε1, hg, hr, ht.1, by positivity, hM, hF, fun s hs k x => ?_, fun s hs => hU s t hs.2 hlt, hd, wsum_fKer_le hlt hF (hl t t ht.1 le_rfl ht.2).1, ?_, fun x => ?_⟩
  · have hs' : s ∈ Icc (-1) B.last := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
    exact abs_heat_defect_le hε hε1 hg hr hD₁ hD₀ (hlen s hs'.2) (fun k x y => (h1 s hs' k x).1 y) (fun k x => (h1 s hs' k x).2) (h0 s hs') (hh s (hlen s hs'.2)) k x
  · have h2 := (hl 0 t le_rfl ht.1 ht.2).2.1
    rw [sub_zero] at h2
    exact (wsum_mono_pow (B.len_pos hr 0) (by norm_num : 1 ≤ 15) _).trans h2
  · have hlt0 := B.len_pos hr t
    have h2 := (hl t t ht.1 le_rfl ht.2).2.2 x
    rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
    have h3 : 0 ≤ B.len t * B.gradAt (B.op (B.symCov t t)) x := mul_nonneg hlt0.le (Real.sqrt_nonneg _)
    have h4 : B.Ξ ^ Cl * B.len t ^ (-3 : ℝ) / (1 + torusNorm x / B.len t) ^ 15 ≤ B.Ξ ^ Cl * B.len t ^ (-3 : ℝ) := div_le_self (by positivity) (one_le_pow₀ (one_le_wt hlt0 x))
    linarith [abs_nonneg (B.op (B.symKer t t) x)]

end LowerFree

open LowerFree LowerKernel MovingWeights

/-- **Lemma 20.9, Comparison with the free chain** (`Phi44Eps.LowerFreeComparison.Stmt`, `l.lower.free`, line 8964). -/
theorem lowerFreeComparison : Phi44Eps.LowerFreeComparison.Stmt := by
  obtain ⟨Cl, hCl, hl⟩ := lowerKernels 15 0
  obtain ⟨Cu, hCu, hU⟩ := symU_moments
  obtain ⟨Ch, hCh, hh⟩ := symHeat_moments 9
  obtain ⟨Cv, hCv, hv⟩ := variance_le
  obtain ⟨M, hM, hd⟩ := exists_d_bounds
  filter_upwards [eventually_facts, thetaFreeBound, thetaBounds, weightSize] with Cw h1 h2 h3 h4 G
  refine ((h1 G).and ((h2 G).and ((h3 G).and (h4 G)))).mono fun S _ h m => ?_
  obtain ⟨⟨hS, c, C, ε₁, -, hC, hε₁, h1⟩, ⟨D₀, hD₀, h2⟩, ⟨D₁, hD₁, h3⟩, h4⟩ := h
  obtain ⟨Cm, hCm, h4⟩ := h4 (9 * m)
  set D : ℝ := Ch * D₁ + 64 * D₀ with hD
  have hD0 : 0 < D := by positivity
  set q₁ : ℝ := 2 ^ 11 * (1 + Cm) * (Cu * D) with hq₁
  set q₂ : ℝ := 2 ^ 17 * (1 + Cm) * (Cu * D) * M with hq₂
  have hq₁0 : 0 < q₁ := by positivity
  have hq₂0 : 0 < q₂ := by positivity
  set q : ℝ := q₁ + q₂ + Cu + Cv + 64 * M with hq
  have hq0 : 0 < q := by positivity
  refine ⟨2 * q + 2 * Cl, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨ε₂, hε₂, h2⟩ := h2 cΞ hcΞ
  obtain ⟨ε₃, hε₃, h3⟩ := h3 cΞ hcΞ
  obtain ⟨ε₄, hε₄, h4⟩ := h4 cΞ hcΞ
  obtain ⟨ε₅, hε₅, hl⟩ := hl cΞ hcΞ
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ (min 1 (2 ^ (-cΞ⁻¹) : ℝ))), by positivity, fun B R hBc hB t ht k x Ω _ P φ H hch Q hQ => ?_⟩
  have hF := h1 B R (hB.mono ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hT := h2 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hT' := h3 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hW := h4 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hlen, hside⟩ := hB.lengths hS ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hK := hl B hBc hB.ε_pos (hB.ε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hlen hside
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) hB.ε_pos (hBc ▸ hB.ε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  obtain ⟨hε, hε1, hr⟩ := (⟨hF.ε_pos, hF.ε_le, hF.r_pos⟩ : 0 < B.ε ∧ B.ε ≤ 1 / 5 ∧ 0 < B.r₀)
  have hP := hch.isProbabilityMeasure
  have hL : Level B t D Cu (B.Ξ ^ Cl) M := level_of hCh.le hM.le hD₀.le hD₁.le hΞ0 hε hε1 hF.param hr ht hlen (fun s t h1 h2 h3 => ⟨(hK s t h1 h2 h3).1, (hK s t h1 h2 h3).2.1, (hK s t h1 h2 h3).2.2.1⟩)
    (fun s hs => (hh B s hs).2) (fun s t => hU B hε hε1 hr s t) (fun s => (hd B hε hε1 hr s).1) hT (fun s hs k x => ⟨fun y => ((hT' s hs k x).1 y).1, (hT' s hs k x).2.2⟩)
  have hlt0 := B.len_pos hr t
  have hρ : 0 ≤ B.ρ 0 k x := zero_le_one.trans (one_le_rho hr 0 k x)
  -- the constants
  have hΞ1 : 1 ≤ B.Ξ ^ Cl := Real.one_le_rpow (by linarith) hCl.le
  have hX : q * (B.Ξ ^ Cl * B.Ξ ^ Cl) ≤ B.Ξ ^ (2 * q + 2 * Cl) := by
    rw [Real.rpow_add hΞ0, two_mul Cl, Real.rpow_add hΞ0]
    exact mul_le_mul_of_nonneg_right (le_rpow_self hΞ hq0.le) (by positivity)
  have hX1 {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ q) : a * B.Ξ ^ Cl ≤ B.Ξ ^ (2 * q + 2 * Cl) :=
    (mul_le_mul ha (le_mul_of_one_le_right (by positivity) hΞ1) (by positivity) hq0.le).trans hX
  have hqC : q ≤ 2 * q + 2 * Cl := by linarith
  have e1 : q₁ ≤ q := by rw [hq]; linarith
  have e2 : q₂ ≤ q := by rw [hq]; linarith
  have e3 : Cu ≤ q := by rw [hq]; linarith
  have e4 : Cv ≤ q := by rw [hq]; linarith
  have e5 : 64 * M ≤ q := by rw [hq]; linarith
  have hr1 := Real.rpow_nonneg hlt0.le (-((3 + B.α) / 2))
  have hr2 := Real.rpow_nonneg hlt0.le (-((3 - B.α) / 2))
  have hmom : (Integrable (fun ω => |B.path H ω t x - Q ω t x| ^ m) P ∧
        ∫ ω, |B.path H ω t x - Q ω t x| ^ m ∂P ≤ ((2 * q + 2 * Cl) * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9) ^ m) ∧
      (Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ m) P ∧
        ∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ m ∂P ≤ (B.Ξ ^ (2 * q + 2 * Cl) * B.ε * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ m) := by
    rcases m with _ | n
    · simp
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hL.moments hch hQ hCm.le n x fun s hs => (hW s (by linarith [hs.1]) (hs.2.trans ht.2) x).1 0 (by norm_num) hs.1 k
      refine ⟨⟨a1, a2.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩, a3, a4.trans (pow_le_pow_left₀ (by positivity) ?_ _)⟩
      · have := e1.trans hqC
        gcongr
      · have := hX1 hq₂0.le e2
        gcongr
  obtain ⟨b1, b2, b3, b4⟩ := hL.means hch hQ x
  refine ⟨hmom.1, hmom.2, b1.trans ?_, b2.trans ?_, ?_, b4.trans ?_⟩
  · have := e3.trans hqC
    gcongr
  · have := hX1 hM.le (by linarith : M ≤ q)
    gcongr
  · rw [b3]
    refine (le_abs_self _).trans ((hv B hε hε1 hr (by rwa [LowerBlock.len_zero]) t ht.1 (hlen.trans (len_anti hr ht.2))).trans ?_)
    exact mul_le_mul_of_nonneg_right (e4.trans hqC) (Real.rpow_nonneg hlt0.le _)
  · refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right e5 (by positivity)).trans hX)) (Real.rpow_nonneg hlt0.le _)
    ring

end Phi44Eps.Proofs
