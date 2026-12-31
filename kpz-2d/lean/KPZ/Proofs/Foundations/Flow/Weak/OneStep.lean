module

public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Weak.StepMass
import KPZ.Proofs.Foundations.Flow.Weak.HeatStep
import KPZ.Proofs.Foundations.Flow.Weak.LogAverage

/-!
# One step of the Cole–Hopf flow

Use the Feynman–Kac representation (8.4). After the noise on the
constant path is removed, estimate the resulting logarithm under the deterministic
tilt of the free path law. The local drift comes from the Gaussian heat expansion.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Foundations

/-- The small-step expansion with the Itô drift from the normalization of the path weight. -/
public theorem flowOneStep_of (h2 : FlowBasic.Stmt) :
    FlowOneStep.Stmt := by
  intro η d v l hd hv hdl hlt
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨B, V, hB, hV, hmoment⟩ := flowWeak_step_profile_moment η hd hv hdl hlt
  obtain ⟨C, hC, hheat⟩ := flowWeak_heat_step
  let w := pairPotential η d v 0
  let c₁ := Real.exp (V / 2) / 2 * B
  let c₂ := (1 + 2 * Real.exp (2 * V)) * B
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  let c₃ := C + |w| / 2
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  let K₀ := C + c₁ + 2 * c₃ ^ 2 + 2 * c₂
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  refine ⟨K₀, 6, ?_⟩
  intro Ω _ P _ ξ hξ a b h hp hh ha hb s τ ht ht₁ x
  dsimp only
  let D := fun ω => flow η d v ξ s (s + τ) h ω x - h x - noiseField η d v ξ s (s + τ) x ω
  let K := K₀ * Real.exp (6 * a) * (1 + b) ^ 6
  let J := Icc s (s + τ)
  let A := ∫ z, Real.exp (h (x + Real.sqrt τ • z) - h x) ∂stdGaussian Plane
  let Q := flowStepTilt τ x h
  let k := fun p => pathProfile η d v l J (flowStepPath s τ x p) -
    pathProfile η d v l J (ContinuousMap.const ℝ x)
  let L := fun ω => Real.log (∫ p, Real.exp (ξ (k p) ω) ∂Q)
  let G := Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2
  let R := Real.log A - w * τ / 2
  have hinc := flowWeak_height_increment hl hlt hp ha x
  have ha₀ := (abs_nonneg _).trans (hinc x)
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb 1 (by decide) (by decide) x)
  have hbase : 1 ≤ 1 + b := le_add_of_nonneg_right hb₀
  have hpos : 0 ≤ (1 + b) ^ 6 := by positivity
  let M := Real.exp (6 * a) * (1 + b) ^ 6
  have hscale {m : ℝ} (hm : m ≤ 6) : Real.exp (m * a) ≤ M :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm ha₀)).trans (by
      dsimp only [M]
      conv_lhs => rw [← mul_one (Real.exp (6 * a))]
      exact mul_le_mul_of_nonneg_left (one_le_pow₀ hbase) (Real.exp_pos _).le)
  have hst : s ≤ s + τ := le_add_of_nonneg_right ht.le
  let : IsProbabilityMeasure Q := flowWeak_stepTilt_probability (fun y => (abs_le.mp (hinc y)).2)
  obtain ⟨hmk, hkv, hki, hkm⟩ := hmoment s τ ht ht₁ x
  obtain ⟨_, htilt⟩ := flowWeak_stepTilt_bound hinc hki (fun _ => sq_nonneg _)
  have hmq : (∫ p, ‖k p‖ ^ 2 ∂Q) ≤ Real.exp (2 * a) * (B * τ ^ 2) :=
    htilt.trans (mul_le_mul_of_nonneg_left hkm (Real.exp_pos _).le)
  obtain ⟨hLp, hLmean₀, hLmean, hLsq⟩ := flowWeak_log_gaussian_average (Q := Q)
    hξ.toIsWhiteNoise hmk hkv
  have hLb : (∫ ω, L ω ∂P) ≤ c₁ * Real.exp (2 * a) * τ ^ 2 := by
    refine hLmean.trans ?_
    have h := mul_le_mul_of_nonneg_left hmq (show 0 ≤ Real.exp (V / 2) / 2 by positivity)
    dsimp only [c₁]
    convert h using 1; ring
  have hL₂ : (∫ ω, L ω ^ 2 ∂P) ≤ c₂ * Real.exp (2 * a) * τ ^ 2 := by
    refine hLsq.trans ?_
    have h := mul_le_mul_of_nonneg_left hmq (show 0 ≤ 1 + 2 * Real.exp (2 * V) by positivity)
    dsimp only [c₂]
    convert h using 1; ring
  have he := flowWeak_evolve_step η hd hv hl hξ.toIsWhiteNoise s ht h x hinc hkv
  have hflow := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s (s + τ) hst).2.2.2.1 x
  have hD : D =ᵐ[P] fun ω => R + L ω := by
    filter_upwards [hflow, he] with ω hf heω
    dsimp only [D, R, L, noiseField]
    exact (by rw [hf h hp]; exact heω)
  have hDR : MemLp (fun ω => R + L ω) 2 P := (memLp_const R).add hLp
  have hDp := hDR.ae_eq hD.symm
  have hLi : Integrable L P := hLp.integrable (by norm_num)
  have hDmean : (∫ ω, D ω ∂P) = R + ∫ ω, L ω ∂P := by
    rw [integral_congr_ae hD, integral_add (integrable_const R) hLi, integral_const, probReal_univ, one_smul]
  obtain ⟨hHd, hHs⟩ := hheat l hl hlt a b h hp hh ha hb τ ht ht₁ x
  have hτ₂ : τ ^ (2 : ℕ) ≤ τ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast τ 2]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hA₁ : Real.exp (2 * a) * (1 + b) ^ 3 ≤ M := by
    dsimp only [M]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [ha₀]))
      (pow_le_pow_right₀ hbase (by decide)) (by positivity) (Real.exp_pos _).le
  have hA₂ : Real.exp (3 * a) * (1 + b) ^ 6 ≤ M :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha₀])) hpos
  have hA₁' : 1 ≤ Real.exp (2 * a) * (1 + b) ^ 3 := by
    simpa only [one_mul] using mul_le_mul (Real.one_le_exp (by positivity : 0 ≤ 2 * a))
      (one_le_pow₀ hbase : 1 ≤ (1 + b) ^ 3) zero_le_one (Real.exp_pos _).le
  have hR : |R| ≤ c₃ * (Real.exp (2 * a) * (1 + b) ^ 3) * τ := by
    change |Real.log A - w * τ / 2| ≤ _
    have hs : |w * τ / 2| ≤ (|w| / 2) * (Real.exp (2 * a) * (1 + b) ^ 3) * τ := by
      rw [abs_div, abs_mul, abs_of_pos ht, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA₁' (show 0 ≤ |w| / 2 by positivity)) ht.le
      linarith only [h]
    have h := add_le_add hHs hs
    refine (abs_sub _ _).trans ?_
    dsimp only [c₃]
    convert h using 1; ring
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK : K = K₀ * M := by
    dsimp only [K, M]
    ring
  change MemLp D 2 P ∧
    |(∫ ω, D ω ∂P) - τ / 2 * (G - w)| ≤ K * τ ^ (3 / 2 : ℝ) ∧
    (∫ ω, D ω ^ 2 ∂P) ≤ K * τ ^ 2
  refine ⟨hDp, ?_, ?_⟩
  · have hL : |∫ ω, L ω ∂P| ≤ c₁ * M * τ ^ (3 / 2 : ℝ) := by
      rw [abs_of_nonneg hLmean₀]
      refine hLb.trans (mul_le_mul ?_ hτ₂ (sq_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left (hscale (by norm_num : (2 : ℝ) ≤ 6)) hc₁
    have hH : |Real.log A - τ / 2 * G| ≤ C * M * τ ^ (3 / 2 : ℝ) := by
      refine hHd.trans ?_
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₂ hC) (by positivity)
    rw [hDmean, show R + (∫ ω, L ω ∂P) - τ / 2 * (G - w) =
        (Real.log A - τ / 2 * G) + (∫ ω, L ω ∂P) by dsimp only [R]; ring]
    refine (abs_add_le _ _).trans ((add_le_add hH hL).trans ?_)
    rw [hK]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C + c₁ ≤ K₀ by dsimp only [K₀]; linarith only [sq_nonneg c₃, hc₂])
        hM) (Real.rpow_nonneg ht.le (3 / 2 : ℝ))
    linarith only [h]
  · have hR₂ : R ^ 2 ≤ c₃ ^ 2 * M * τ ^ 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) hR 2
      rw [sq_abs] at hs
      refine hs.trans ?_
      have hex : (Real.exp (2 * a) * (1 + b) ^ 3) ^ 2 ≤ M := by
        rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]
        norm_num only [Nat.cast_ofNat, Nat.reduceMul]
        dsimp only [M]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [ha₀])) hpos
      rw [mul_pow, mul_pow c₃]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (sq_nonneg _)) (sq_nonneg _)
    have hL₂' := hL₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hscale (by norm_num : (2 : ℝ) ≤ 6)) hc₂) (sq_nonneg τ))
    have hsqD := (memLp_two_iff_integrable_sq hDp.aestronglyMeasurable).1 hDp
    have hsqL := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
    have hsq_ae : ∀ᵐ ω ∂P, D ω ^ 2 ≤ 2 * R ^ 2 + 2 * L ω ^ 2 := by
      filter_upwards [hD] with ω hω
      rw [hω]
      nlinarith only [sq_nonneg (R - L ω)]
    calc
      _ ≤ ∫ ω, 2 * R ^ 2 + 2 * L ω ^ 2 ∂P :=
        integral_mono_ae hsqD ((integrable_const _).add (hsqL.const_mul _)) hsq_ae
      _ = 2 * R ^ 2 + 2 * ∫ ω, L ω ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hsqL.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
      _ ≤ K * τ ^ 2 := by
        rw [hK]
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show 2 * c₃ ^ 2 + 2 * c₂ ≤ K₀ by
            dsimp only [K₀]; linarith only [hC, hc₁]) hM) (sq_nonneg τ)
        linarith only [h, hR₂, hL₂']

end KPZ.Foundations
