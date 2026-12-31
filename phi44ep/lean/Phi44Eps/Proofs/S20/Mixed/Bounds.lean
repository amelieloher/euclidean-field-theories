module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S20.Mixed.Quartic
import Phi44Eps.Proofs.S20.Free.Main
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Mixed.Conv
import Phi44Eps.Proofs.S20.Mixed.Expand
import Phi44Eps.Proofs.S20.Mixed.Level
import Phi44Eps.Proofs.S20.Mixed.Shape
import Phi44Eps.Proofs.S20.Smoothing.Pointwise
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated

/-!
# The bounds used in Steps 2 and 4 of the proof of Lemma 20.11

Paper `paper/phi44eps.tex`, lines 9074–9122. `Bounds B F` collects, with one constant `F` (a power of `Ξ`): (e.lower.usize), (e.lower.size), Lemma 20.9 in `L⁴`, the bound of the quartic form, the coefficient `β` to second order,
(e.lower.shape), and the size of the kernels. `eventually_bounds` proves them in the setting of the section.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

/-- `∑_z (G_s⁰ 𝒦_{s,t})(z) (G_s⁰ 𝒞_{s,t})(z)²`. -/
@[expose] noncomputable def cubicSum (B : LowerBlock) (s t : ℝ) : ℝ := ∑ z, B.op (B.symG s * B.symKer s t) z * B.op (B.symG s * B.symCov s t) z ^ 2

/-- Lemma 20.9 in `L⁴`, for one chain that starts at `(r_0,k)` and its free chain. -/
structure FreeBounds (B : LowerBlock) (F : ℝ) (k : B.Fld) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (H : ℝ → Ω → B.Fld) (Q : Ω → ℝ → B.Fld) (t : ℝ) (x : TorusSite B.N) : Prop where
  obs : Integrable (fun ω => |B.path H ω t x - Q ω t x| ^ 4) P ∧ ∫ ω, |B.path H ω t x - Q ω t x| ^ 4 ∂P ≤ (F * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 4
  u : Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4) P ∧ ∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4 ∂P ≤ (F * B.ε * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 4
  mean : |∫ ω, Q ω t x ∂P| ≤ F * Real.exp (-((3 - B.α) * t / 2)) * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x
  mean_u : |∫ ω, B.u t (Q ω t) x ∂P| ≤ F * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x
  var : Var[fun ω => Q ω t x; P] ≤ F * B.len t ^ (-(3 + B.α))
  var_u : Var[fun ω => B.u t (Q ω t) x; P] ≤ F * B.len t ^ (-(3 - B.α))

/-- All bounds, with one constant. -/
structure Bounds (B : LowerBlock) (F : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 10
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  one_le : 1 ≤ F
  star : 0 < B.gStar ∧ B.gStar ≤ F * B.ε
  sigma : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t ∧ B.σ t ≤ F * B.ε * B.len t ^ (3 - B.α)
  usize : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), |B.u t k x| ≤ F * B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x
  size : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), Integrable (fun k' => B.ρ t k' x ^ 18) (B.stepLaw 0 t k) ∧ ∫ k', B.ρ t k' x ^ 18 ∂B.stepLaw 0 t k ≤ F * B.ρ 0 k x ^ 18
  free : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
    ∀ Q : Ω → ℝ → B.Fld, (∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) → FreeBounds B F k P H Q t x
  ker_sum : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∑ x, B.op (B.symKer s t) x = 0
  cov : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ x, |B.op (B.symCov s t) x| ≤ F * B.len s ^ (-3 : ℝ)
  quad : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ (x : TorusSite B.N) (M : TorusSite B.N → TorusSite B.N → ℝ) (A : ℝ), 0 ≤ A →
    (∀ z z', |M z z'| ≤ A * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20)) → |quad B s (B.op (B.symKer s t)) x M| ≤ F * Real.exp (-(2 * (t - s))) * B.ε * A
  expand : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ (k : B.Fld) (x : TorusSite B.N),
    |B.responseRow s t k x - 1 / 2 * Phi44Eps.Proofs.LongWave.quad B s (B.op (B.symKer s t)) x (fun z z' => k z * k z')| ≤ F * Real.exp (-(2 * (t - s))) * B.ε ^ 2 * B.ρ s k x ^ 16
  shape : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ x : TorusSite B.N,
    |Phi44Eps.Proofs.LongWave.quad B s (B.op (B.symKer s t)) x (fun z z' => B.op (B.symCov s t) (x - z) * B.op (B.symCov s t) (x - z')) - 6 * B.gStar * B.len s ^ (-B.ε) * cubicSum B s t| ≤
      F * Real.exp (-(t - s)) * B.ε ^ 2 * B.len s ^ (-(3 - B.α))
  cubic : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → |cubicSum B s t| ≤ F * Real.exp (-(2 * (t - s))) * B.len s ^ (3 * B.α - 6)

variable {S : StaticConstants} {G : GoodTorusConstants} {c C c₁ D : ℝ} {B : LowerBlock} {R : ℝ}

/-- The size of the cubic sum (line 9112). -/
private theorem exists_cubic_le (hD : 1 ≤ D) : ∃ E : ℝ, 0 < E ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c c₁ : ℝ) (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
    |cubicSum B s t| ≤ E * B.Ξ ^ (3 * D) * (Real.exp (-(2 * (t - s))) * B.len s ^ (3 * B.α - 6)) := by
  obtain ⟨E, hE, hsize⟩ := exists_sizes (C := C) hD
  have hE0 : 0 < E := one_pos.trans_le hE
  refine ⟨64 * E ^ 3, by positivity, fun S G c c₁ B R h s t hs hst ht => ?_⟩
  obtain ⟨-, -, -, l4, -⟩ := hsize S G c c₁ B R h s ⟨hs, hst.trans ht⟩
  obtain ⟨k1, k2, -⟩ := kernel_bounds h hs hst ht
  have hl := B.len_pos h.r_pos s
  have hΞ : 0 < B.Ξ := by linarith [h.two_le]
  have t0 (U : ℝ → ℝ) (w : TorusSite B.N) : B.op (B.symG s * U) w = ∑ y, B.op U (w - y) * B.op (B.symG s) y := by
    refine (torusLaplaceKernel_mul (N := B.N) (B.symG s) U w).trans ?_
    rw [conv_comm]
    exact sum_congr rfl fun y _ => mul_comm _ _
  set M := B.Ξ ^ D with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hΞ _
  set p := B.len s ^ B.α with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hl _
  set q := B.len s ^ (-3 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hl _
  have a1 : ∑ w, |∑ y, B.op (B.symKer s t) (w - y) * B.op (B.symG s) y| ≤ 64 * (M * Real.exp (-(2 * (t - s)))) * (E * p) := (sum_abs_conv_le _ _).trans (by gcongr)
  have a2 (w : TorusSite B.N) : |∑ y, B.op (B.symCov s t) (w - y) * B.op (B.symG s) y| ≤ M * q * (E * p) := (abs_conv_le_sup k2 w).trans (by gcongr)
  have h1 := abs_cubic_le a1 a2
  have e1 : B.len s ^ (3 * B.α - 6) = p ^ 3 * q ^ 2 := by
    rw [hp, hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1
    push_cast
    ring
  have e2 : B.Ξ ^ (3 * D) = M ^ 3 := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hΞ.le]
    congr 1
    push_cast
    ring
  simp only [cubicSum, t0]
  refine h1.trans_eq ?_
  rw [e1, e2]
  ring

/-- `σ_t ≤ Ξ^C ε r_t^{3-α}` (e.lower.usize). -/
private theorem sigma_le (h : Late S G c C c₁ D B R) (t : ℝ) : 0 ≤ B.σ t ∧ B.σ t ≤ 5 * D * B.Ξ ^ (2 : ℝ) * (B.ε * B.len t ^ (3 - B.α)) := by
  have hl := B.len_pos h.r_pos t
  have hα := alpha_bounds h.ε_pos h.ε_le
  have hΞ : 1 ≤ B.Ξ := by linarith [h.two_le]
  have hΞ0 : 0 < B.Ξ := by linarith
  have h0 := h.ε_pos
  have hs := h.star
  have hD : 0 < D := one_pos.trans_le h.one_le_D
  have e : B.σ t = 3 * B.α * B.gStar * (B.Ξ ^ B.α * B.len t ^ (3 - B.α)) := by
    rw [LowerBlock.σ, Real.mul_rpow hΞ0.le hl.le, show 3 - B.α = -B.ε + B.α by unfold LowerBlock.α alphaExp; ring, Real.rpow_add hl]
    ring
  have h1 : 0 < B.len t ^ (3 - B.α) := Real.rpow_pos_of_pos hl _
  have h2 : 0 < B.Ξ ^ B.α := Real.rpow_pos_of_pos hΞ0 _
  have h3 : B.Ξ ^ B.α ≤ B.Ξ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΞ (by linarith)
  have hα0 : 0 < B.α := by linarith
  have hs1 := hs.1
  rw [e]
  refine ⟨by positivity, ?_⟩
  calc 3 * B.α * B.gStar * (B.Ξ ^ B.α * B.len t ^ (3 - B.α)) ≤ 3 * (5 / 3) * (D * B.ε) * (B.Ξ ^ (2 : ℝ) * B.len t ^ (3 - B.α)) := by
        have := hs.2
        have h4 : B.α ≤ 5 / 3 := by linarith
        gcongr
    _ = _ := by ring

private theorem absorb {Ξ k a T : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k + a ≤ T) : k * Ξ ^ a ≤ Ξ ^ T := by
  have hΞ0 : 0 < Ξ := by linarith
  calc k * Ξ ^ a ≤ Ξ ^ (2 * k) * Ξ ^ a := mul_le_mul_of_nonneg_right (le_rpow_self hΞ hk) (Real.rpow_nonneg hΞ0.le _)
    _ = Ξ ^ (2 * k + a) := (Real.rpow_add hΞ0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) h

private theorem absorb_one {Ξ k T : ℝ} (hΞ : 2 ≤ Ξ) (hk : 0 ≤ k) (h : 2 * k ≤ T) : k ≤ Ξ ^ T := by
  have := absorb (a := 0) hΞ hk (by linarith : 2 * k + 0 ≤ T)
  rwa [Real.rpow_zero, mul_one] at this

/-- One exponent for all constants. -/
private theorem exists_exponent {Cu a₁ a₂ Cs a₃ a₄ Cf a₅ D : ℝ} (h0 : 0 < Cu) (h1 : 0 < a₁) (h2 : 0 < a₂) (h3 : 0 < Cs) (h4 : 0 < a₃) (h5 : 0 < a₄) (h6 : 0 < Cf) (h7 : 0 < a₅) (h8 : 0 < D) :
    ∃ T : ℝ, 0 < T ∧ ∀ Ξ : ℝ, 2 ≤ Ξ → Ξ ^ Cu ≤ Ξ ^ T ∧ a₁ ≤ Ξ ^ T ∧ a₂ * Ξ ^ (2 : ℝ) ≤ Ξ ^ T ∧ Ξ ^ Cs ≤ Ξ ^ T ∧ a₃ * Ξ ^ D ≤ Ξ ^ T ∧ a₄ * Ξ ^ D ≤ Ξ ^ T ∧ (Cf ≤ Ξ ^ T ∧ Ξ ^ Cf ≤ Ξ ^ T) ∧ a₅ * Ξ ^ (3 * D) ≤ Ξ ^ T ∧
      D ≤ Ξ ^ T ∧ Ξ ^ D ≤ Ξ ^ T := by
  refine ⟨Cu + 2 * a₁ + (2 * a₂ + 2) + Cs + 2 * a₃ + 2 * a₄ + 2 * Cf + 2 * a₅ + 3 * D, by linarith, fun Ξ hΞ => ?_⟩
  have hp (a : ℝ) (ha : a ≤ Cu + 2 * a₁ + (2 * a₂ + 2) + Cs + 2 * a₃ + 2 * a₄ + 2 * Cf + 2 * a₅ + 3 * D) := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Ξ) ha
  exact ⟨hp _ (by linarith), absorb_one hΞ h1.le (by linarith), absorb hΞ h2.le (by linarith), hp _ (by linarith), absorb hΞ h4.le (by linarith), absorb hΞ h5.le (by linarith),
    ⟨absorb_one hΞ h6.le (by linarith), hp _ (by linarith)⟩, absorb hΞ h7.le (by linarith), absorb_one hΞ h8.le (by linarith), hp _ (by linarith)⟩

section

variable {F : ℝ}

private theorem size_step (h : Late S G c C c₁ D B R) {Cr t : ℝ} (hCr : 0 < Cr) (hF : Cr * 2 ^ 18 ≤ F) (ht : 0 ≤ t) (k : B.Fld) (x : TorusSite B.N) :
    Cr * (1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x) ^ 18 ≤ F * B.ρ 0 k x ^ 18 := by
  have hα := alpha_bounds h.ε_pos h.ε_le
  have g4 := one_le_rho h.r_pos 0 k x
  have g6 : 0 ≤ (3 - B.α) * (t - 0) / 2 := by
    have := mul_nonneg (by linarith : 0 ≤ 3 - B.α) ht
    linarith
  have g3 : Real.exp (-((3 - B.α) * (t - 0) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have g5 : 1 + Real.exp (-((3 - B.α) * (t - 0) / 2)) * B.ρ 0 k x ≤ 2 * B.ρ 0 k x := by
    have := mul_le_mul_of_nonneg_right g3 (by linarith : 0 ≤ B.ρ 0 k x)
    linarith
  calc _ ≤ Cr * (2 * B.ρ 0 k x) ^ 18 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g5 18) hCr.le
    _ = Cr * 2 ^ 18 * B.ρ 0 k x ^ 18 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)

private theorem mul_three_le {a a' b x y : ℝ} (h : a ≤ a') (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : a * b * x * y ≤ a' * b * x * y := by gcongr

private theorem mul_two_le {a a' x y : ℝ} (h : a ≤ a') (hx : 0 ≤ x) (hy : 0 ≤ y) : a * x * y ≤ a' * x * y := by gcongr

private theorem free_step (h : Late S G c C c₁ D B R) {Cf t : ℝ} (hCf : 0 < Cf) (c1 : Cf ≤ F) (c2 : B.Ξ ^ Cf ≤ F) (ht : 0 ≤ t) {k : B.Fld} {x : TorusSite B.N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ → Ω → B.Fld} {Q : Ω → ℝ → B.Fld}
    (hf : (Integrable (fun ω => |B.path H ω t x - Q ω t x| ^ 4) P ∧ ∫ ω, |B.path H ω t x - Q ω t x| ^ 4 ∂P ≤ (Cf * B.ε * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 4) ∧
      (Integrable (fun ω => |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4) P ∧ ∫ ω, |B.u t (B.path H ω t) x - B.u t (Q ω t) x| ^ 4 ∂P ≤ (B.Ξ ^ Cf * B.ε * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 4) ∧
      |∫ ω, Q ω t x ∂P| ≤ Cf * Real.exp (-((3 - B.α) * t / 2)) * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x ∧
      |∫ ω, B.u t (Q ω t) x ∂P| ≤ B.Ξ ^ Cf * Real.exp (-(B.α * t)) * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ∧
      Var[fun ω => Q ω t x; P] ≤ Cf * B.len t ^ (-(3 + B.α)) ∧ Var[fun ω => B.u t (Q ω t) x; P] ≤ B.Ξ ^ Cf * B.len t ^ (-(3 - B.α))) : FreeBounds B F k P H Q t x := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6, a7, a8⟩ := hf
  have hl (b : ℝ) : 0 ≤ B.len t ^ b := (Real.rpow_pos_of_pos (B.len_pos h.r_pos t) _).le
  have r1 : 0 ≤ B.ρ 0 k x := zero_le_one.trans (one_le_rho h.r_pos 0 k x)
  have r5 : 0 ≤ B.Ξ ^ Cf := Real.rpow_nonneg (by linarith [h.two_le]) _
  have r4 : Real.exp (-(B.α * t)) ≤ 1 := by
    have := mul_nonneg (by linarith [(alpha_bounds h.ε_pos h.ε_le).1] : 0 ≤ B.α) ht
    exact Real.exp_le_one_iff.2 (by linarith)
  refine ⟨⟨a1, a2.trans (pow_le_pow_left₀ ?_ (mul_three_le c1 h.ε_pos.le (hl _) (pow_nonneg r1 9)) 4)⟩, ⟨a3, a4.trans (pow_le_pow_left₀ ?_ (mul_three_le c2 h.ε_pos.le (hl _) (pow_nonneg r1 9)) 4)⟩,
    a5.trans (mul_three_le c1 (Real.exp_pos _).le (hl _) r1), a6.trans (mul_two_le ((mul_le_of_le_one_right r5 r4).trans c2) (hl _) r1), a7.trans (mul_le_mul_of_nonneg_right c1 (hl _)), a8.trans (mul_le_mul_of_nonneg_right c2 (hl _))⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg hCf.le h.ε_pos.le) (hl _)) (pow_nonneg r1 9)
  · exact mul_nonneg (mul_nonneg (mul_nonneg r5 h.ε_pos.le) (hl _)) (pow_nonneg r1 9)

end

/-- **All bounds in the setting of the section.** -/
theorem eventually_bounds (h1 : Phi44Eps.LowerMixedReduction.Stmt) (h2 : Phi44Eps.FixedPointData.Stmt) :
    ForLowerConstants fun S G => ForLowerBlocks S G fun C B => 2 ≤ B.Ξ ∧ Bounds B (B.Ξ ^ C) := by
  obtain ⟨Cu, hCu, hu⟩ := LowerSmoothing.lowerUSize
  filter_upwards [eventually_late h2, lowerFourthCumulantShape_of h1 h2, lowerFreeComparison, weightSize] with Cw f1 f2 f3 f4 G
  refine (((f1 G).and (f2 G)).and ((f3 G).and (f4 G))).mono fun S _ h => ?_
  obtain ⟨⟨⟨hS, c, C, c₁, D, hc, hC, hD, f1⟩, Cs, hCs, f2⟩, f3, f4⟩ := h
  obtain ⟨Cf, hCf, f3⟩ := f3 4
  obtain ⟨Cr, hCr, f4⟩ := f4 18
  obtain ⟨Ec, hEc, hcub⟩ := exists_cubic_le (C := C) hD
  have hD0 : 0 < D := one_pos.trans_le hD
  have hG := G.Ck_pos 0
  -- `c₁ > 0` is known only from a block, so the constant of the quartic form is chosen by cases
  obtain ⟨Eq, hEq, hquad⟩ : ∃ E : ℝ, 1 ≤ E ∧ ∀ (S : StaticConstants) (G : GoodTorusConstants) (c : ℝ) (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
      ∀ (x : TorusSite B.N) (M : TorusSite B.N → TorusSite B.N → ℝ) (A : ℝ), 0 ≤ A →
        (∀ z z', |M z z'| ≤ A * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20)) →
        |quad B s (B.op (B.symKer s t)) x M| ≤ E * (B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.ε * A) := by
    by_cases hc₁ : 0 < c₁
    · exact exists_quad_le hc₁ hC hD
    · exact ⟨1, le_rfl, fun S G c B R h => absurd h.c₁_pos hc₁⟩
  obtain ⟨T, hT0, hT⟩ := exists_exponent hCu (show 0 < Cr * 2 ^ 18 by positivity) (show 0 < 5 * D by positivity) hCs (one_pos.trans_le hEq) (show 0 < 64 * G.Ck 0 * C ^ 3 by positivity) hCf hEc hD0
  refine ⟨T, hT0, fun cΞ hcΞ => ?_⟩
  obtain ⟨e₁, he₁, f1⟩ := f1 cΞ hcΞ
  obtain ⟨e₂, he₂, f2⟩ := f2 cΞ hcΞ
  obtain ⟨e₃, he₃, f3⟩ := f3 cΞ hcΞ
  obtain ⟨e₄, he₄, f4⟩ := f4 cΞ hcΞ
  obtain ⟨e₅, he₅, hu⟩ := hu cΞ hcΞ
  refine ⟨min (min (min e₁ e₂) (min e₃ e₄)) (min e₅ 1), by positivity, fun B R hBc hB => ?_⟩
  have hF := f1 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  replace f2 := f2 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  replace f3 := f3 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  replace f4 := f4 B R hBc (hB.mono ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hlen, hside⟩ := hB.lengths hS ((min_le_right _ _).trans (min_le_right _ _))
  have h0 := hF.ε_pos
  replace hu := hu B hBc h0 (hB.ε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hlen hside
  have hΞ := hF.two_le
  have hr := hF.r_pos
  have hl (t : ℝ) (b : ℝ) : 0 < B.len t ^ b := Real.rpow_pos_of_pos (B.len_pos hr t) _
  have hρ (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  obtain ⟨c3, c4, c5, c6, c7, c8, ⟨c1, c2⟩, c9, c10, c11⟩ := hT B.Ξ hΞ
  have hF1 : 1 ≤ B.Ξ ^ T := Real.one_le_rpow (by linarith) hT0.le
  exact ⟨hΞ,
    { ε_pos := h0
      ε_le := hF.eps_le
      param := hF.param
      r_pos := hr
      one_le := hF1
      star := ⟨hF.star.1, hF.star.2.trans (mul_le_mul_of_nonneg_right c10 h0.le)⟩
      sigma := fun t _ => ⟨(sigma_le hF t).1, (sigma_le hF t).2.trans ((mul_le_mul_of_nonneg_right c5 (mul_nonneg h0.le (hl _ _).le)).trans_eq (mul_assoc _ _ _).symm)⟩
      usize := fun t ht k x => (hu t ht k x).trans (mul_two_le c3 (hl _ _).le (hρ _ _ _))
      size := fun t ht k x => by
        obtain ⟨g1, g2⟩ := (f4 t (by linarith [ht.1]) ht.2 x).1 0 (by norm_num) ht.1 k
        exact ⟨g1, g2.trans (size_step hF hCr c4 ht.1 k x)⟩
      free := fun t ht k x Ω _ P φ H hch Q hQ => free_step hF hCf c1 c2 ht.1 (f3 t ht k x Ω P φ H hch Q hQ)
      ker_sum := fun s t hs hst ht => (hF.kernels s t hs hst ht).2.2.2
      cov := fun s t hs hst ht x => ((kernel_bounds hF hs hst ht).2.1 x).trans (mul_le_mul_of_nonneg_right c11 (hl _ _).le)
      quad := fun s t hs hst ht x M A hA hM => (hquad S G c B R hF s t hs hst ht x M A hA hM).trans (by
        have h3 := mul_le_mul_of_nonneg_right c7 (mul_nonneg (mul_nonneg (Real.exp_pos (-(2 * (t - s)))).le h0.le) hA)
        simpa only [mul_assoc] using h3)
      expand := fun s t hs hst ht k x => (expand_le hC hF hs hst ht k x).trans (by
        have h3 := mul_le_mul_of_nonneg_right c8 (mul_nonneg (mul_nonneg (Real.exp_pos (-(2 * (t - s)))).le (sq_nonneg B.ε)) (pow_nonneg (hρ s k x) 16))
        simpa only [mul_assoc] using h3)
      shape := fun s t hs hst ht x => by
        rw [← quartic_eq_quad]
        exact (f2 s t hs hst ht x).trans (mul_three_le c6 (Real.exp_pos _).le (sq_nonneg _) (hl _ _).le)
      cubic := fun s t hs hst ht => (hcub S G c c₁ B R hF s t hs hst ht).trans
        ((mul_le_mul_of_nonneg_right c9 (mul_nonneg (Real.exp_pos _).le (hl _ _).le)).trans_eq (mul_assoc _ _ _).symm) }⟩

end Phi44Eps.Proofs.LongWave
