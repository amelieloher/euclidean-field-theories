module

public import Phi44Eps.Proofs.S9.BackwardPath.System
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Smoothing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# The derivative of the backward path

Part (i) of the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3215–3231). The derivative `V` of the path solves `V_r = q^R + ∫_r^R Q_u G_u V_u du/u`, so by comparison `|V_r| ≤ (R/r)^β e^c R^{-(3+α)/2} e^{-c|x/R-a|}` with
`β = α + 1/100`; the derivatives of `V_r - q^R` fall on `Q_u`. So `V_r = f^r` with a `C²` function `f` whose derivatives at `z` are at most `C (r/R)^θ e^{-c|rz/R-a|}`, and a partition of unity gives the unit tests.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed KernelNorm

/-! ### Rescaled functions -/

theorem hasJet_scale {S : Space → ℝ} (hS : ContDiff ℝ 2 S) {r t A : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {z : Space} (h : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k S (r • z)‖ ≤ r⁻¹ ^ k * A) :
    HasJet (t * A) (fun z => t * S (r • z)) z := by
  intro k hk
  have hc : ContDiff ℝ 2 fun z => S (r • z) := hS.comp (contDiff_id.const_smul r)
  have e : (fun z => t * S (r • z)) = t • fun z => S (r • z) := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hc.of_le (by exact_mod_cast hk)).contDiffAt, iteratedFDeriv_comp_const_smul r (hS.of_le (by exact_mod_cast hk)), norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg ht, Real.norm_of_nonneg hr.le]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h k hk) (by positivity)).trans_eq ?_) ht
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]

theorem hasJet_shrink {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {s t A : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) {z : Space} (h : HasJet A f (s • z)) : HasJet (t * A) (fun z => t * f (s • z)) z := by
  refine hasJet_scale hf hs ht fun k hk => (h k hk).trans (le_mul_of_one_le_left h.nonneg ?_)
  exact one_le_pow₀ ((one_le_inv₀ hs).2 hs1)

theorem hasJet_add {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {A A' : ℝ} {z : Space} (h : HasJet A f z) (h' : HasJet A' g z) : HasJet (A + A') (fun z => f z + g z) z := by
  intro k hk
  have e : (fun z => f z + g z) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hk)).contDiffAt (hg.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h k hk) (h' k hk))

section System

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {ε c β C' a b C₀ : ℝ} {p : I × Site → Space} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {Gb : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {cv : I → ℝ → Field → Site → Site → ℝ} {G : ℝ → I → Site → ℝ≥0∞} {Q : ℝ → Space → I × Site → ℝ}

omit [Fintype I] in
/-- The inequality for a solution. -/
theorem IsCoeff.solution_le {U W : ℝ → X → ℝ} {d : ℝ → X → ℝ} {F : ℝ → I × Site → ℝ} (hF : IsCoeff κ ρ G a b W F) {r : ℝ} (hr : r ∈ Icc a b) (x : X) (hU : U r x = d r x + ∫ u in r..b, ∑' j, q u x j * F u j) :
    ENNReal.ofReal |U r x| ≤ ENNReal.ofReal |d r x| + ∫⁻ u in Ioc r b, ∑' y, driftMajorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u) x y * ENNReal.ofReal |W u (ρ y)| := by
  rw [hU]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ((ofReal_abs_integral_le hr.2).trans ?_)))
  exact setLIntegral_mono' measurableSet_Ioc fun u hu => hF.ofReal_abs_le ⟨hr.1.trans hu.1.le, hu.2⟩ x

theorem IsSystem.rate_pos (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) : IsRate B.pos (fun y => B.pos (ρ y)) c β a b fun u => driftMajorant κ (fun x j => ENNReal.ofReal |q u x j|) (G u) := by
  simpa only [H.pos] using H.rate

/-- **The derivative of the path is `f^r`** with a small `C²` function `f`. -/
theorem IsSystem.exists_tangent (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hC₀ : 0 ≤ C₀) (hC' : 0 < C') (hc : 0 < c) (hβ : β = alphaExp ε + 1 / 100) (ha : 0 < a)
    {U V : ℝ → X → ℝ} (hU : Regular (fun x => 1 + ‖B.pos x‖) a b U) {a₀ : Space} {t : Space → ℝ} (ht : IsUnitTest a₀ t) (hV : B.IsTangent a b U (pointSource ε b B.pos t) V) {r : ℝ} (hr : r ∈ Icc a b) :
    ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ V r = pointSource ε r B.pos f ∧
      ∀ z, HasJet ((C' + 9) * Real.exp c * (r / b) ^ pathExponent ε * Real.exp (-(c * ‖(r / b) • z - a₀‖))) f z := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := hr0.trans_le hr.2
  have hβ1 : 1 ≤ β := by rw [hβ]; unfold alphaExp; linarith [hε.1]
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hVr : Regular (fun x => 1 + ‖B.pos x‖) a b V := ⟨hV.growth, hV.continuousOn⟩
  set s := (3 + alphaExp ε) / 2 with hs
  have hbs : 0 < b ^ (-s) := Real.rpow_pos_of_pos hb0 _
  set v : Space → ℝ := fun z => b ^ (-s) * Real.exp c * Real.exp (-(c * ‖b⁻¹ • z - a₀‖)) with hv
  have hvs : Slow c b v := (slow_exp hc.le hb0 a₀).const_mul (by positivity)
  -- the unit test is bounded by the exponential
  have hexp {z : Space} (hz : ‖z - a₀‖ ≤ 1) : 1 ≤ Real.exp c * Real.exp (-(c * ‖z - a₀‖)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hF := H.isCoeff_response hU hVr
  have eV : ∀ u ∈ Icc a b, ∀ x, V u x = pointSource ε b B.pos t x + ∫ w in u..b, ∑' j : I × Site, q w x j * ∑' y, κ j.1 * cv j.1 w (lawSource ρ κ j.1 (U w)) j.2 y * lawSource ρ κ j.1 (V w) y := by
    intro u hu x
    rw [hV.eq u hu x]
    congr 1
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hu.2] at hw
    exact H.response_eq hc ha hU hVr ⟨hu.1.trans hw.1, hw.2⟩ x
  have hdata (x : X) : |pointSource ε b B.pos t x| ≤ v (B.pos x) := by
    rw [pointSource, abs_mul, abs_of_pos hbs, hv]
    dsimp only
    rw [mul_assoc (b ^ (-s))]
    refine mul_le_mul_of_nonneg_left ?_ hbs.le
    by_cases hz : ‖b⁻¹ • B.pos x - a₀‖ ≤ 1
    · exact (unitTest_abs_le ht _).trans (hexp hz)
    · rw [ht.eq_zero _ (lt_of_not_ge hz), abs_zero]
      positivity
  have hbound : ∀ u ∈ Icc a b, ∀ x, ENNReal.ofReal |V u x| ≤ ENNReal.ofReal ((b / u) ^ β * v (B.pos x)) := by
    obtain ⟨A, hA⟩ := hV.growth
    have h := le_of_two_terms H.rate_pos hc hβ0 ha (γ := 2 * β) (by linarith) (e := fun u x => ENNReal.ofReal |V u x|) (fun u hu x => ENNReal.ofReal_le_ofReal (hA u hu x)) hvs (D := 0) (z₀ := 0) fun u hu x => by
      rw [zero_mul, add_zero]
      exact (hF.solution_le (d := fun _ => pointSource ε b B.pos t) hu x (eV u hu x)).trans (add_le_add (ENNReal.ofReal_le_ofReal (hdata x)) le_rfl)
    simpa only [mul_zero, zero_mul, add_zero] using h
  obtain ⟨S, hS, hS1, hS2⟩ := H.exists_smooth hε hC₀ hC'.le hc ha hVr hF hr
  have hjS (ξ : Space) (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k S ξ‖ ≤ r⁻¹ ^ k * (C' * ((b / r) ^ β * v ξ)) := by
    have h0 : 0 ≤ v ξ := hvs.nonneg ξ
    have h1 := lintegral_two_terms H.rate' hC'.le hc hβ0 ha (γ := 1) one_pos (e := fun u y => ENNReal.ofReal |V u (ρ y)|) hvs (D := 0) (z₀ := 0) hr (fun u hu y => by
      rw [zero_mul, add_zero, ← H.pos y]
      exact hbound u ⟨hr.1.trans hu.1, hu.2⟩ _) ξ
    rw [zero_mul, add_zero] at h1
    have h2 := (hS2 k hk ξ).trans (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_self hC'.le hβ1) (by positivity)) (by positivity))
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr0 _
  have hrb0 : 0 < r / b := div_pos hr0 hb0
  have hrb1 : r / b ≤ 1 := (div_le_one hb0).2 hr.2
  have hc2 : ContDiff ℝ 2 fun z => r ^ s * S (r • z) := contDiff_const.mul (hS.comp (contDiff_id.const_smul r))
  have hc3 : ContDiff ℝ 2 fun z => r ^ s * b ^ (-s) * t ((r / b) • z) := contDiff_const.mul (ht.contDiff.comp (contDiff_id.const_smul (r / b)))
  have hθ : r ^ s * b ^ (-s) * (b / r) ^ β = (r / b) ^ pathExponent ε := by
    have e1 : (b / r) ^ β = (r / b) ^ (-β) := by rw [Real.rpow_neg hrb0.le, ← Real.inv_rpow hrb0.le, inv_div]
    have e2 : r ^ s * b ^ (-s) = (r / b) ^ s := by rw [Real.div_rpow hr0.le hb0.le, Real.rpow_neg hb0.le, div_eq_mul_inv]
    rw [e1, e2, ← Real.rpow_add hrb0]
    congr 1
    rw [hs, hβ, pathExponent]
    ring
  have hθ' : r ^ s * b ^ (-s) ≤ (r / b) ^ pathExponent ε := by
    rw [← hθ]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ((one_le_div hr0).2 hr.2) hβ0.le)
  refine ⟨fun z => r ^ s * S (r • z) + r ^ s * b ^ (-s) * t ((r / b) • z), hc2.add hc3, ?_, fun z => ?_⟩
  · funext x
    have e3 : r ^ (-s) * r ^ s = 1 := by rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    have e4 : (r / b) • r⁻¹ • B.pos x = b⁻¹ • B.pos x := by rw [smul_smul]; congr 1; field_simp
    rw [eV r hr x, ← hS1 x]
    simp only [pointSource]
    rw [e4, smul_inv_smul₀ hr0.ne', ← hs]
    linear_combination (-(S (B.pos x)) - b ^ (-s) * t (b⁻¹ • B.pos x)) * e3
  · set w := Real.exp (-(c * ‖(r / b) • z - a₀‖)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    have hj1 := hasJet_scale hS hr0 hrs.le (z := z) fun k hk => hjS (r • z) k hk
    have hj2 : HasJet (9 * (Real.exp c * w)) t ((r / b) • z) := by
      by_cases hz : ‖(r / b) • z - a₀‖ ≤ 1
      · exact (hasJet_unitTest ht _).mono (by linarith [hexp hz])
      · refine (HasJet.of_eventually_zero ?_).mono (by positivity)
        have : ∀ᶠ y in 𝓝 ((r / b) • z), 1 < ‖y - a₀‖ :=
          (show Continuous fun y : Space => ‖y - a₀‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds (lt_of_not_ge hz))
        filter_upwards [this] with y hy using ht.eq_zero y hy
    have hj3 := hasJet_shrink ht.contDiff hrb0 hrb1 (by positivity : 0 ≤ r ^ s * b ^ (-s)) hj2
    refine (hasJet_add hc2 hc3 hj1 hj3).mono ?_
    have e5 : v (r • z) = b ^ (-s) * Real.exp c * w := by
      rw [hv, hw]
      dsimp only
      rw [smul_smul, inv_mul_eq_div]
    rw [e5]
    calc _ = C' * (r ^ s * b ^ (-s) * (b / r) ^ β) * (Real.exp c * w) + r ^ s * b ^ (-s) * (9 * (Real.exp c * w)) := by ring
      _ ≤ C' * (r / b) ^ pathExponent ε * (Real.exp c * w) + (r / b) ^ pathExponent ε * (9 * (Real.exp c * w)) := by rw [hθ]; gcongr
      _ = _ := by ring

end System

/-- **The partition into unit tests** (lines 3228–3231). -/
theorem exists_unitTests {X : Type} (pos : X → Space) {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) (ε : ℝ) {c K r s : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {T : ℝ} (hT : 0 < T) {a₀ : Space} {f : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (hj : ∀ z, HasJet (K * T * Real.exp (-(c * ‖s • z - a₀‖))) f z) :
    ∃ qb : Space → Space → ℝ, (∀ b, IsUnitTest b (qb b)) ∧ Measurable (Function.uncurry qb) ∧
      ∀ x, pointSource ε r pos f x = 4 * (K * Real.exp c) * P * T * ∫ b, Real.exp (-(c * ‖s • b - a₀‖)) * pointSource ε r pos (qb b) x := by
  have hP := hψ.pos
  let A : Space → ℝ := fun b => 4 * (K * T * Real.exp c * Real.exp (-(c * ‖s • b - a₀‖))) * P
  have hA (b : Space) : 0 < A b := by positivity
  have hloc := isLoc_of_hasJet hψ hf (w := fun b => K * T * Real.exp c * Real.exp (-(c * ‖s • b - a₀‖))) fun b z hz => (hj z).mono (by
    rw [mul_assoc (K * T), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 := norm_sub_le_norm_sub_add_norm_sub (s • b) (s • z) a₀
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev b z] at h1
    have h2 : s * ‖z - b‖ ≤ 1 := (mul_le_mul hs1 hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    nlinarith)
  have hψc := hψ.contDiff.continuous
  refine ⟨fun b z => (A b)⁻¹ * (f z * ψ (z - b)), fun b => ?_, ?_, fun x => ?_⟩
  · obtain ⟨-, u, hu, hu'⟩ := hloc b
    have e : (fun z => (A b)⁻¹ * (f z * ψ (z - b))) = u := by
      funext z
      rw [hu' z]
      exact inv_mul_cancel_left₀ (hA b).ne' _
    dsimp only
    rw [e]
    exact hu
  · have hfc := hf.continuous
    have hAc : Continuous A := by fun_prop
    have : Continuous (Function.uncurry fun b z => (A b)⁻¹ * (f z * ψ (z - b))) :=
      ((hAc.comp continuous_fst).inv₀ fun y => (hA _).ne').mul ((hfc.comp continuous_snd).mul (hψc.comp (continuous_snd.sub continuous_fst)))
    exact this.measurable
  · have e (b : Space) : Real.exp (-(c * ‖s • b - a₀‖)) * pointSource ε r pos (fun z => (A b)⁻¹ * (f z * ψ (z - b))) x = (4 * (K * Real.exp c) * P * T)⁻¹ * pointSource ε r pos f x * ψ (r⁻¹ • pos x - b) := by
      have h1 := Real.exp_pos (-(c * ‖s • b - a₀‖))
      simp only [pointSource, A]
      field_simp
    simp only [e]
    rw [integral_const_mul, integral_sub_left_eq_self (fun z => ψ z) volume (r⁻¹ • pos x), hψ.integral, mul_one, mul_inv_cancel_left₀ (by positivity)]

end Phi44Eps.Proofs.BackPath
