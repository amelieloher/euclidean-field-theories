module

public import Phi44Eps.Proofs.S20.Mixed.Bounds
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Mixed.Pairing
import Phi44Eps.Proofs.S20.Reduction.Response
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S15.Fluctuations.Size

/-!
# The conditional mean at two levels

Paper `paper/phi44eps.tex`, lines 9081–9092 (e.lower.wick), in the proof of Lemma 20.11, together with (e.lower.shape). For the chain that starts at `(r_0,k)` the mean of `σ_t u_t(x)² β_{s,t}(x)` is `6 g_* σ_t r_t^{-ε} ∑ (G_s⁰𝒦_{s,t})(G_s⁰𝒞_{s,t})²` up to
`Ξ^C e^{-(t-s)} ε² (ε + e^{-(3-α)s/2}) ρ_0(x)^{36}` (`fibre_le`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : LowerBlock} {F : ℝ}

/-- The quartic form and the mean. -/
private theorem quad_integral {s : ℝ} {K : B.Fld} {x : TorusSite B.N} {f : Ω → TorusSite B.N → TorusSite B.N → ℝ} (hf : ∀ z z', Integrable (fun ω => f ω z z') P) :
    Integrable (fun ω => quad B s K x (f ω)) P ∧ ∫ ω, quad B s K x (f ω) ∂P = quad B s K x fun z z' => ∫ ω, f ω z z' ∂P := by
  simp only [quad]
  have h1 (y y' z z' : TorusSite B.N) : Integrable (fun ω => signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0) ![y, y', z, z'] * (K (x - y) * f ω z z')) P := ((hf z z').const_mul _).const_mul _
  have h2 (y y' z : TorusSite B.N) := integrable_finsetSum univ fun z' _ => h1 y y' z z'
  have h3 (y y' : TorusSite B.N) := integrable_finsetSum univ fun z _ => h2 y y' z
  have h4 (y : TorusSite B.N) := integrable_finsetSum univ fun y' _ => h3 y y'
  refine ⟨(integrable_finsetSum univ fun y _ => h4 y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun y _ => h4 y]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun y' _ => h3 y y']
  refine sum_congr rfl fun y' _ => ?_
  rw [integral_finsetSum _ fun z _ => h2 y y' z]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun z' _ => h1 y y' z z']
  refine sum_congr rfl fun z' _ => ?_
  rw [integral_const_mul, integral_const_mul]

private theorem pow_mul_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 * y ^ 16 ≤ x ^ 18 + y ^ 18 := by
  rcases le_total x y with h | h
  · calc x ^ 2 * y ^ 16 ≤ y ^ 2 * y ^ 16 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) (pow_nonneg hy _)
      _ = y ^ 18 := by ring
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hx _)
  · calc x ^ 2 * y ^ 16 ≤ x ^ 2 * x ^ 16 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 16) (pow_nonneg hx _)
      _ = x ^ 18 := by ring
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hy _)

private theorem three_terms {σ I q a b D₁ D₂ D₃ T : ℝ} (hσ : 0 ≤ σ) (h1 : |I - q| ≤ D₁) (h2 : |q - a| ≤ D₂) (h3 : |a - b| ≤ D₃) (hT : T = σ * b) :
    |σ * I - T| ≤ σ * D₁ + σ * D₂ + σ * D₃ := by
  rw [hT, ← mul_sub, abs_mul, abs_of_nonneg hσ, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

section

variable {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} {s t : ℝ}

/-- The part with the quartic form. -/
private theorem quad_part (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => quad B s (B.op (B.symKer s t)) x fun z z' => B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z')) P ∧
      |∫ ω, quad B s (B.op (B.symKer s t)) x (fun z z' => B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z')) ∂P -
        2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.op (B.symCov s t) (x - z) * B.op (B.symCov s t) (x - z'))| ≤
      F * Real.exp (-(2 * (t - s))) * B.ε * (501 * (B.ε + Real.exp (-((3 - B.α) * s / 2))) * (F ^ 4 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 36)) := by
  obtain ⟨a, ha⟩ := pairing h hch hs hst ht x
  obtain ⟨i1, e1⟩ := quad_integral (s := s) (K := B.op (B.symKer s t)) (x := x) (f := fun ω z z' => B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z')) fun z z' => (ha z z').1
  refine ⟨i1, ?_⟩
  rw [e1]
  set M : TorusSite B.N → TorusSite B.N → ℝ := fun z z' => ∫ ω, B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z') ∂P with hM
  set N : TorusSite B.N → TorusSite B.N → ℝ := fun z z' => B.op (B.symCov s t) (x - z) * B.op (B.symCov s t) (x - z') with hN
  have e2 : M = fun z z' => (M z z' - (a (z - z') + 2 * N z z')) + (a (z - z') + 2 * N z z') := by
    funext z z'
    ring
  have e3 := quad_add s (B.op (B.symKer s t)) x (fun z z' => M z z' - (a (z - z') + 2 * N z z')) fun z z' => a (z - z') + 2 * N z z'
  rw [← e2, quad_add, quad_translate s (h.ker_sum s t hs hst ht), quad_const_mul, zero_add] at e3
  rw [e3, add_sub_cancel_right]
  have hρ := one_pos.trans_le (one_le_rho h.r_pos 0 k x)
  have hl : 0 < B.len t ^ (-(3 - B.α)) := Real.rpow_pos_of_pos (B.len_pos h.r_pos t) _
  have hF := one_pos.trans_le h.one_le
  have h0 := h.ε_pos
  exact h.quad s t hs hst ht x _ _ (by positivity) fun z z' => (ha z z').2

/-- The part of the error of `β`. -/
private theorem rest_part (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.u t (B.path H ω t) x ^ 2 * (B.responseRow s t (B.path H ω s) x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.path H ω s z * B.path H ω s z'))) P ∧
      |∫ ω, B.u t (B.path H ω t) x ^ 2 * (B.responseRow s t (B.path H ω s) x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.path H ω s z * B.path H ω s z')) ∂P| ≤
      F * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * (2 * F ^ 3 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 18) := by
  have hr := h.r_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have h0 := h.ε_pos
  have hF := one_pos.trans_le h.one_le
  have hb : IsChainBase (ENNReal.ofReal (B.len 0)) k := ⟨ENNReal.ofReal_pos.2 (B.len_pos hr 0), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have hmem {τ : ℝ} (hτ : 0 ≤ τ) : B.len τ ∈ chainLengths (ENNReal.ofReal (B.len 0)) := ⟨B.len_pos hr τ, ENNReal.ofReal_le_ofReal (len_anti hr hτ)⟩
  have hmeas {τ : ℝ} (hτ : 0 ≤ τ) : Measurable (H (B.len τ)) := hch.measurable_obs _ (hmem hτ)
  have size {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ B.last) : Integrable (fun ω => B.ρ τ (B.path H ω τ) x ^ 18) P ∧ ∫ ω, B.ρ τ (B.path H ω τ) x ^ 18 ∂P ≤ F * B.ρ 0 k x ^ 18 := by
    obtain ⟨g1, g2⟩ := h.size τ ⟨hτ, hτ'⟩ k x
    have hm : Measurable fun k' : B.Fld => B.ρ τ k' x ^ 18 := (measurable_rho B τ x).pow_const 18
    rw [LowerBlock.stepLaw, ← Fluctuations.chain_map_obs h0.le hε1 h.param hb hch (hmem hτ)] at g1 g2
    rw [integral_map (hmeas hτ).aemeasurable hm.aestronglyMeasurable] at g2
    exact ⟨(integrable_map_measure hm.aestronglyMeasurable (hmeas hτ).aemeasurable).1 g1, g2⟩
  obtain ⟨g1, g2⟩ := size (hs.trans hst) ht
  obtain ⟨g3, g4⟩ := size hs (hst.trans ht)
  have hlt : 0 < B.len t ^ (-(3 - B.α)) := Real.rpow_pos_of_pos (B.len_pos hr t) _
  set E := F * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * (F ^ 2 * B.len t ^ (-(3 - B.α))) with hE
  have hE0 : 0 < E := by positivity
  have hpt (ω : Ω) : ‖B.u t (B.path H ω t) x ^ 2 * (B.responseRow s t (B.path H ω s) x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.path H ω s z * B.path H ω s z'))‖ ≤
      E * (B.ρ t (B.path H ω t) x ^ 18 + B.ρ s (B.path H ω s) x ^ 18) := by
    have h1 := h.usize t ⟨hs.trans hst, ht⟩ (B.path H ω t) x
    have h2 := h.expand s t hs hst ht (B.path H ω s) x
    have r1 := one_pos.trans_le (one_le_rho hr t (B.path H ω t) x)
    have r2 := one_pos.trans_le (one_le_rho hr s (B.path H ω s) x)
    have h3 : B.u t (B.path H ω t) x ^ 2 ≤ F ^ 2 * B.len t ^ (-(3 - B.α)) * B.ρ t (B.path H ω t) x ^ 2 := by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h5 : (B.len t ^ (-((3 - B.α) / 2))) ^ 2 = B.len t ^ (-(3 - B.α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (B.len_pos hr t).le]
        congr 1
        push_cast
        ring
      rwa [sq_abs, mul_pow, mul_pow, h5] at h4
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ (F ^ 2 * B.len t ^ (-(3 - B.α)) * B.ρ t (B.path H ω t) x ^ 2) * (F * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * B.ρ s (B.path H ω s) x ^ 16) := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = E * (B.ρ t (B.path H ω t) x ^ 2 * B.ρ s (B.path H ω s) x ^ 16) := by rw [hE]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_pow_le r1.le r2.le) hE0.le
  have hm : AEStronglyMeasurable (fun ω => B.u t (B.path H ω t) x ^ 2 * (B.responseRow s t (B.path H ω s) x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.path H ω s z * B.path H ω s z'))) P := by
    have m1 : Measurable fun k' : B.Fld => B.u t k' x := by
      change Measurable fun k' : B.Fld => (B.d t)⁻¹ * ∑ w, B.mat (B.symF t) x w * k' w
      fun_prop
    have m2 : Measurable fun k' : B.Fld => B.responseRow s t k' x :=
      ((LowerReduction.continuous_responseRow h0 hε1 hr h.param x).comp (by fun_prop : Continuous fun k' : B.Fld => ((s, t, k') : ℝ × ℝ × B.Fld))).measurable
    have m3 : Measurable fun k' : B.Fld => quad B s (B.op (B.symKer s t)) x fun z z' => k' z * k' z' := by
      simp only [quad]
      fun_prop
    exact (((m1.comp (hmeas (hs.trans hst))).pow_const 2).mul ((m2.comp (hmeas hs)).sub ((m3.comp (hmeas hs)).const_mul _))).aestronglyMeasurable
  have hi := (g1.add g3).const_mul E
  refine ⟨hi.mono' hm (.of_forall hpt), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hpt)).trans ?_
  have e : ∫ ω, E * (B.ρ t (B.path H ω t) x ^ 18 + B.ρ s (B.path H ω s) x ^ 18) ∂P = E * (∫ ω, B.ρ t (B.path H ω t) x ^ 18 ∂P + ∫ ω, B.ρ s (B.path H ω s) x ^ 18 ∂P) := by
    rw [integral_const_mul, integral_add g1 g3]
  refine e.trans_le ((mul_le_mul_of_nonneg_left (add_le_add g2 g4) hE0.le).trans_eq ?_)
  rw [hE]
  ring

/-- **Step 2** (e.lower.wick, line 9091), before the multiplication by `σ_t`. -/
private theorem wick_step (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x) P ∧
      |∫ ω, B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x ∂P - quad B s (B.op (B.symKer s t)) x (fun z z' => B.op (B.symCov s t) (x - z) * B.op (B.symCov s t) (x - z'))| ≤
      253 * F ^ 5 * (Real.exp (-(2 * (t - s))) * B.ε * (B.ε + Real.exp (-((3 - B.α) * s / 2))) * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 36) := by
  obtain ⟨i1, b1⟩ := quad_part h hch hs hst ht x
  obtain ⟨i2, b2⟩ := rest_part h hch hs hst ht x
  have e (ω : Ω) : B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x =
      B.u t (B.path H ω t) x ^ 2 * (B.responseRow s t (B.path H ω s) x - 1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.path H ω s z * B.path H ω s z')) +
        1 / 2 * quad B s (B.op (B.symKer s t)) x (fun z z' => B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z')) := by
    rw [quad_const_mul]
    ring
  simp only [e]
  refine ⟨i2.add (i1.const_mul _), ?_⟩
  rw [integral_add i2 (i1.const_mul _), integral_const_mul]
  have hρ := one_le_rho h.r_pos 0 k x
  have hρ0 := one_pos.trans_le hρ
  have hl : 0 < B.len t ^ (-(3 - B.α)) := Real.rpow_pos_of_pos (B.len_pos h.r_pos t) _
  have hF1 := h.one_le
  have hF := one_pos.trans_le hF1
  have h0 := h.ε_pos
  set η := Real.exp (-((3 - B.α) * s / 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  set X := Real.exp (-(2 * (t - s))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set l := B.len t ^ (-(3 - B.α)) with hl'
  have b3 : F * X * B.ε ^ 2 * (2 * F ^ 3 * l * B.ρ 0 k x ^ 18) ≤ 2 * F ^ 5 * (X * B.ε * (B.ε + η) * l * B.ρ 0 k x ^ 36) := by
    have q1 : B.ρ 0 k x ^ 18 ≤ B.ρ 0 k x ^ 36 := pow_le_pow_right₀ hρ (by norm_num)
    have q2 : F ^ 4 ≤ F ^ 5 := pow_le_pow_right₀ hF1 (by norm_num)
    have q3 : B.ε ≤ B.ε + η := by linarith
    calc _ = 2 * F ^ 4 * (X * B.ε * B.ε * l * B.ρ 0 k x ^ 18) := by ring
      _ ≤ _ := by gcongr
  rw [abs_le] at b1 b2 ⊢
  constructor <;> nlinarith only [b1.1, b1.2, b2.1, b2.2, b3]

/-- Replacing `r_s^{-ε}` by `r_t^{-ε}` in the main term (line 9113). -/
private theorem star_part (h : Bounds B F) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    |6 * B.gStar * B.len s ^ (-B.ε) * cubicSum B s t - 6 * B.gStar * B.len t ^ (-B.ε) * cubicSum B s t| ≤ 6 * F ^ 2 * (B.ε ^ 2 * Real.exp (-(t - s)) * B.len s ^ (-(3 - B.α))) := by
  have h0 := h.ε_pos
  have h1 := h.ε_le
  have hF := one_pos.trans_le h.one_le
  have hl := B.len_pos h.r_pos s
  have hl' := B.len_pos h.r_pos t
  have hu : 0 ≤ t - s := sub_nonneg.2 hst
  have e1 : B.len t ^ (-B.ε) = B.len s ^ (-B.ε) * Real.exp (B.ε * (t - s)) := by
    rw [len_eq_mul B s t, Real.mul_rpow hl'.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add, show (t - s) * -B.ε + B.ε * (t - s) = 0 by ring, Real.exp_zero, mul_one]
  have e2 : B.len s ^ (-B.ε) * B.len s ^ (3 * B.α - 6) = B.len s ^ (-(3 - B.α)) := by
    rw [← Real.rpow_add hl]
    congr 1
    rw [LowerBlock.α, alphaExp]
    ring
  have b1 : |1 - Real.exp (B.ε * (t - s))| ≤ B.ε * (t - s) * Real.exp (B.ε * (t - s)) := by
    have q := Real.add_one_le_exp (-(B.ε * (t - s)))
    have q1 := Real.one_le_exp (mul_nonneg h0.le hu)
    have q2 : Real.exp (-(B.ε * (t - s))) * Real.exp (B.ε * (t - s)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith only [q, q1, q2]
  have b2 : (t - s) * Real.exp (B.ε * (t - s)) * Real.exp (-(2 * (t - s))) ≤ Real.exp (-(t - s)) := by
    have q1 := Real.add_one_le_exp (9 / 20 * (t - s))
    have q2 : Real.exp (9 / 10 * (t - s)) = Real.exp (9 / 20 * (t - s)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have q3 : t - s ≤ Real.exp (9 / 10 * (t - s)) := by
      rw [q2]
      nlinarith only [q1, hu, sq_nonneg (t - s - 1)]
    rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right q3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith only [h1, hu])
  have b3 := h.cubic s t hs hst ht
  have hq := h.star
  have ha : 0 < B.len s ^ (-B.ε) := Real.rpow_pos_of_pos hl _
  have hb : 0 < B.len s ^ (3 * B.α - 6) := Real.rpow_pos_of_pos hl _
  have hc : 0 < B.len s ^ (-(3 - B.α)) := Real.rpow_pos_of_pos hl _
  rw [e1, show 6 * B.gStar * B.len s ^ (-B.ε) * cubicSum B s t - 6 * B.gStar * (B.len s ^ (-B.ε) * Real.exp (B.ε * (t - s))) * cubicSum B s t = 6 * B.gStar * B.len s ^ (-B.ε) * ((1 - Real.exp (B.ε * (t - s))) * cubicSum B s t) by ring,
    abs_mul (6 * B.gStar * B.len s ^ (-B.ε)), abs_mul (1 - Real.exp (B.ε * (t - s))), abs_of_pos (by have := hq.1; positivity)]
  calc _ ≤ 6 * (F * B.ε) * B.len s ^ (-B.ε) * (B.ε * (t - s) * Real.exp (B.ε * (t - s)) * (F * Real.exp (-(2 * (t - s))) * B.len s ^ (3 * B.α - 6))) := by
        gcongr
        exact hq.2
    _ = 6 * F ^ 2 * B.ε ^ 2 * (B.len s ^ (-B.ε) * B.len s ^ (3 * B.α - 6)) * ((t - s) * Real.exp (B.ε * (t - s)) * Real.exp (-(2 * (t - s)))) := by ring
    _ ≤ 6 * F ^ 2 * B.ε ^ 2 * B.len s ^ (-(3 - B.α)) * Real.exp (-(t - s)) := by
        rw [e2]
        gcongr
    _ = _ := by ring

/-- **The mean at two levels** (e.lower.wick with e.lower.shape, lines 9091 and 9113). -/
theorem fibre_le (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.σ t * (B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x)) P ∧
      |∫ ω, B.σ t * (B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x) ∂P - 6 * B.gStar * B.σ t * B.len t ^ (-B.ε) * cubicSum B s t| ≤
      300 * F ^ 6 * (Real.exp (-(t - s)) * B.ε ^ 2 * (B.ε + Real.exp (-((3 - B.α) * s / 2)))) * B.ρ 0 k x ^ 36 := by
  obtain ⟨i, b1⟩ := wick_step h hch hs hst ht x
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul]
  have b2 := h.shape s t hs hst ht x
  have b3 := star_part h hs hst ht
  obtain ⟨s0, s1⟩ := h.sigma t ⟨hs.trans hst, ht⟩
  have hρ := one_le_pow₀ (one_le_rho h.r_pos 0 k x) (n := 36)
  have hl' := B.len_pos h.r_pos t
  have hl : 0 < B.len t ^ (-(3 - B.α)) := Real.rpow_pos_of_pos hl' _
  have hF1 := h.one_le
  have hF := one_pos.trans_le hF1
  have h0 := h.ε_pos
  have hα : 0 ≤ 3 - B.α := by
    have := h.ε_le
    rw [LowerBlock.α, alphaExp]
    linarith
  have hll : B.len s ^ (-(3 - B.α)) ≤ B.len t ^ (-(3 - B.α)) := Real.rpow_le_rpow_of_nonpos hl' (len_anti h.r_pos hst) (neg_nonpos.2 hα)
  have hsl : B.σ t * B.len t ^ (-(3 - B.α)) ≤ F * B.ε := by
    refine (mul_le_mul_of_nonneg_right s1 hl.le).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hl', add_neg_cancel, Real.rpow_zero, mul_one]
  set η := Real.exp (-((3 - B.α) * s / 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  set X := Real.exp (-(t - s)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hX2 : Real.exp (-(2 * (t - s))) ≤ X := Real.exp_le_exp.2 (by linarith)
  set r := B.ρ 0 k x ^ 36 with hr
  have hr0 := one_pos.trans_le hρ
  set l := B.len t ^ (-(3 - B.α)) with hl0
  have hT0 : 0 ≤ X * B.ε ^ 2 * (B.ε + η) := by positivity
  have c1 : B.σ t * (253 * F ^ 5 * (Real.exp (-(2 * (t - s))) * B.ε * (B.ε + η) * l * r)) ≤ 253 * F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) * r := by
    calc _ = 253 * F ^ 5 * (Real.exp (-(2 * (t - s))) * B.ε * (B.ε + η) * r) * (B.σ t * l) := by ring
      _ ≤ 253 * F ^ 5 * (X * B.ε * (B.ε + η) * r) * (F * B.ε) := by gcongr
      _ = _ := by ring
  have c0 : F ^ 2 * (X * B.ε ^ 3) ≤ F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) * r := by
    have q1 : F ^ 2 ≤ F ^ 6 := pow_le_pow_right₀ hF1 (by norm_num)
    have q2 : X * B.ε ^ 3 ≤ X * B.ε ^ 2 * (B.ε + η) := by
      have : 0 ≤ X * B.ε ^ 2 * η := by positivity
      nlinarith only [this]
    calc _ ≤ F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hρ
  have c2 : B.σ t * (F * X * B.ε ^ 2 * B.len s ^ (-(3 - B.α))) ≤ F ^ 2 * (X * B.ε ^ 3) := by
    calc _ ≤ B.σ t * (F * X * B.ε ^ 2 * l) := by gcongr
      _ = F * X * B.ε ^ 2 * (B.σ t * l) := by ring
      _ ≤ F * X * B.ε ^ 2 * (F * B.ε) := by gcongr
      _ = _ := by ring
  have c0' : F ^ 3 * (X * B.ε ^ 3) ≤ F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) * r := by
    have q1 : F ^ 3 ≤ F ^ 6 := pow_le_pow_right₀ hF1 (by norm_num)
    have q2 : X * B.ε ^ 3 ≤ X * B.ε ^ 2 * (B.ε + η) := by
      have : 0 ≤ X * B.ε ^ 2 * η := by positivity
      nlinarith only [this]
    calc _ ≤ F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hρ
  have c3 : B.σ t * (6 * F ^ 2 * (B.ε ^ 2 * X * B.len s ^ (-(3 - B.α)))) ≤ 6 * (F ^ 3 * (X * B.ε ^ 3)) := by
    calc _ ≤ B.σ t * (6 * F ^ 2 * (B.ε ^ 2 * X * l)) := by gcongr
      _ = 6 * F ^ 2 * (B.ε ^ 2 * X) * (B.σ t * l) := by ring
      _ ≤ 6 * F ^ 2 * (B.ε ^ 2 * X) * (F * B.ε) := by gcongr
      _ = _ := by ring
  have hW : 0 ≤ F ^ 6 * (X * B.ε ^ 2 * (B.ε + η)) * r := by positivity
  refine (three_terms s0 b1 b2 b3 ?_).trans ((add_le_add (add_le_add c1 c2) c3).trans ?_)
  · ring
  · linarith only [c0, c0', hW]

end

end Phi44Eps.Proofs.LongWave
