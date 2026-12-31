module

public import Phi44Eps.Proofs.S1314.Sources.Smear
import Phi44Eps.Proofs.S1314.Sources.AllOrders
import Phi44Eps.Proofs.S1314.Sources.PairJet
import Phi44Eps.Proofs.S1314.Sources.StartTerms
import Phi44Eps.Proofs.S1314.Sources.TraceSmear
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The trace along smooth functions

Paper `paper/phi44eps.tex`, lines 5186–5190 and 5209–5225. The second derivative of `tr(Q_R ∂²T)` at zero source along smooth functions is `κ ∑_w ∂⁴T(0)[φ_1,φ_2,q_w,q_w]`, and by `exists_smear` it is at most a multiple of the integral of the weights of `φ_1`
and `φ_2` against the integrand of the norm of `∂⁴T` (`exists_trace_smear`). The functions `q_w` are not of bounded support; they are cut at the distance `n R`, and `n → ∞`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open LinearLoss KernelNorm Transfer LinearEq

private theorem exp_one_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem exists_cut_jet {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) z, HasJet B (fun y => ψ (((n : ℝ) + 1)⁻¹ • y)) z := by
  have h (k : ℕ) (hk : k ≤ 2) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B :=
    (hψ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hk)).bounded_above_of_compact_support (hψ.compact.iteratedFDeriv k)
  choose! B hB using h
  have hB0 (k : ℕ) (hk : k ≤ 2) : 0 ≤ B k := (norm_nonneg _).trans (hB k hk 0)
  refine ⟨∑ k ∈ range 3, B k, sum_nonneg fun k hk => hB0 k (Nat.lt_succ_iff.1 (mem_range.1 hk)), fun n z k hk => ?_⟩
  have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [iteratedFDeriv_comp_const_smul _ (hψ.contDiff.of_le (by exact_mod_cast hk)), norm_smul, norm_pow, Real.norm_of_nonneg hn]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hn hn1)).trans ((hB k hk _).trans ?_)
  exact single_le_sum (f := B) (fun k hk => hB0 k (Nat.lt_succ_iff.1 (mem_range.1 hk))) (mem_range.2 (Nat.lt_succ_of_le hk))

/-- The weight of a function that decays around `p`. -/
private noncomputable def farWeight (A : ℝ) (p b : Space) : ℝ := A * Real.exp (-‖p - b‖)

private theorem isWeight_far {φ : Space → ℝ} {A : ℝ} {p : Space} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hA : 0 ≤ A) (hj : ∀ z, HasJet (A * Real.exp (-‖p - z‖)) φ z) : IsWeight (farWeight (3 * A) p) φ := by
  refine ⟨hφ, hc, by unfold farWeight; fun_prop, fun b z hz => (hj z).mono ?_, 3 * A * Real.exp ‖p‖, 1, one_pos, fun b => ?_⟩
  · have h1 : ‖p - b‖ ≤ ‖p - z‖ + 1 := by
      have := norm_sub_le_norm_sub_add_norm_sub p z b
      linarith
    have h2 : Real.exp (-‖p - z‖) ≤ 3 * Real.exp (-‖p - b‖) := by
      calc _ ≤ Real.exp (1 + -‖p - b‖) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 * Real.exp (-‖p - b‖) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right exp_one_le (Real.exp_pos _).le
    calc _ ≤ A * (3 * Real.exp (-‖p - b‖)) := mul_le_mul_of_nonneg_left h2 hA
      _ = _ := by unfold farWeight; ring
  · unfold farWeight
    rw [abs_of_nonneg (by positivity), mul_assoc (3 * A), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := norm_sub_norm_le b p
    rw [norm_sub_rev] at this
    linarith

private theorem exp_le_power {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 72 * ((1 + t) ^ 4)⁻¹ := by
  have h1 := Real.pow_div_factorial_le_exp (1 + t) (by linarith) 4
  have h2 : Real.exp (1 + t) ≤ 3 * Real.exp t := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_le (Real.exp_pos _).le
  have h3 : (1 + t) ^ 4 ≤ 72 * Real.exp t := by
    have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4, div_le_iff₀ (by norm_num)] at h1
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- `∑_w e^{-|w/R-b|} ≤ C R³`. -/
private theorem exists_exp_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ b : Space, ∑' w : Site, ENNReal.ofReal (Real.exp (-‖scaledSite R w - b‖)) ≤ ENNReal.ofReal (C * R ^ 3) := by
  obtain ⟨C, hC, h⟩ := exists_site_power_sum
  refine ⟨72 * C, by positivity, fun R hR b => ENNReal.summable.tsum_le_of_sum_le fun F => ?_⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∑ w ∈ F, 72 * ((1 + ‖scaledSite R w - b‖) ^ 4)⁻¹ := sum_le_sum fun w _ => exp_le_power (norm_nonneg _)
    _ ≤ 72 * (C * R ^ 3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h R hR b F) (by norm_num)
    _ = _ := by ring

private theorem bilinear_expand {Ψ : Field → Field → ℝ} (h : IsFiniteBilinear Ψ) (S : Finset Site) {A B : Field} (hA : ∀ x, x ∉ S → A x = 0) (hB : ∀ x, x ∉ S → B x = 0) :
    Ψ A B = ∑ y ∈ S ×ˢ S, A y.1 * B y.2 * Ψ (Pi.single y.1 1) (Pi.single y.2 1) := by
  have hBf : B.support.Finite := S.finite_toSet.subset fun x hx => by_contra fun h => hx (hB x h)
  rw [finite_linear_expand (h.left B hBf) S hA, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [finite_linear_expand (h.right _ (finite_single' x)) S hB, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem exists_trace_smear : ∃ C : ℝ, 0 < C ∧ ∀ {ε R : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 2 ≤ R → ∀ {T : SourceJet}, IsSourceJet T → (∀ n, 1 ≤ n → jetNorm ε R T n < ⊤) → ∀ {w φ : Fin 2 → Space → ℝ}, (∀ i, IsWeight (w i) (φ i)) →
    ENNReal.ofReal |jetTrace (flowKernel ε R) T 2 0 ![unitSource ε R (φ 0), unitSource ε R (φ 1)]| ≤
      ENNReal.ofReal C * ∫⁻ b : Fin 4 → Space, ENNReal.ofReal (w 0 (b 0)) * ENNReal.ofReal (w 1 (b 1)) * formSup (jetForm ε R T 4) b := by
  obtain ⟨P, hP, hsmear⟩ := exists_smear
  obtain ⟨K, hK, hframe⟩ := exists_kernel_frame
  obtain ⟨C, hC, hsum⟩ := exists_exp_sum
  obtain ⟨ψ, hψ⟩ := exists_cutoffProfile
  obtain ⟨B, hB, hcut⟩ := exists_cut_jet hψ
  refine ⟨K * P ^ 4 * (3 * (4 * B * K)) ^ 2 * C + 1, by positivity, fun {ε R} hε hR {T} hT hfin {w φ} hw => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨κ, hκ0, hκ, f, hf, hQ⟩ := hframe hε hR
  obtain ⟨s, hs⟩ : ∃ s, s = (3 + alphaExp ε) / 2 := ⟨_, rfl⟩
  rw [← hs] at hf
  have hRs : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR0 _
  set u : Fin 2 → Field := ![unitSource ε R (φ 0), unitSource ε R (φ 1)] with hu
  have hufin (i : Fin 2) : (u i).support.Finite := by fin_cases i <;> exact finite_unitSource hR0 (hw _).compact
  let Ψ : Field → Field → ℝ := fun A B => T 4 0 (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) u A) B)
  have hΨ : IsFiniteBilinear Ψ := ⟨fun v hv => linear_second_last hT isSource_zero hufin hv, fun v hv => linear_snoc hT isSource_zero (finite_snoc hufin hv)⟩
  let ζ (n : ℕ) (z : Space) : ℝ := ψ (((n : ℝ) + 1)⁻¹ • z)
  have hζ1 (n : ℕ) : ContDiff ℝ 2 (ζ n) := hψ.contDiff.comp (contDiff_id.const_smul _)
  have hζ2 (n : ℕ) : HasCompactSupport (ζ n) := hψ.compact.comp_homeomorph (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ (by positivity))
  let A (n : ℕ) (x : Site) : Field := unitSource ε R fun z => ζ n z * f x z
  have hAcut (n : ℕ) (x y : Site) : A n x y = ζ n (scaledSite R y) * unitSource ε R (f x) y := by simp only [A, unitSource]; ring
  -- the bound of one term
  let F := formSup (jetForm ε R T 4)
  have hF : Measurable F := LateFixed.jetForm_measurable hT (by norm_num) hR1
  let L : ℝ := 3 * (4 * B * (K * R ^ (-s)))
  have hL : 0 ≤ L := by positivity
  have hterm (n : ℕ) (x : Site) : ENNReal.ofReal |Ψ (A n x) (A n x)| ≤ ENNReal.ofReal (P ^ 4 * L ^ 2) * ∫⁻ b : Fin 4 → Space, ENNReal.ofReal (Real.exp (-‖scaledSite R x - b 2‖)) * (ENNReal.ofReal (w 0 (b 0)) * ENNReal.ofReal (w 1 (b 1)) * F b) := by
    have hfar : IsWeight (farWeight L (scaledSite R x)) (fun z => ζ n z * f x z) := by
      refine isWeight_far ((hζ1 n).mul (hf x).1) (hζ2 n).mul_right (by positivity) fun z => ?_
      refine (HasJet.mul (hζ1 n) (hf x).1 (hcut n z) ((hf x).2 z)).mono (le_of_eq ?_)
      ring
    have h1 := hsmear hε hR1 (l := 4) (by norm_num) hT (hfin 4 (by norm_num)) (w := ![w 0, w 1, farWeight L (scaledSite R x), farWeight L (scaledSite R x)]) (φ := ![φ 0, φ 1, fun z => ζ n z * f x z, fun z => ζ n z * f x z]) fun i => by
      fin_cases i
      · exact hw 0
      · exact hw 1
      · exact hfar
      · exact hfar
    have e1 : (fun i => unitSource ε R ((![φ 0, φ 1, fun z => ζ n z * f x z, fun z => ζ n z * f x z] : Fin 4 → Space → ℝ) i)) = Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) u (A n x)) (A n x) := by
      funext i
      fin_cases i <;> rfl
    rw [e1] at h1
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun b => ?_
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 : ENNReal.ofReal (farWeight L (scaledSite R x) (b 2)) * ENNReal.ofReal (farWeight L (scaledSite R x) (b 3)) ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (Real.exp (-‖scaledSite R x - b 2‖)) := by
      have hx : Real.exp (-‖scaledSite R x - b 3‖) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))
      rw [← ENNReal.ofReal_mul (by unfold farWeight; positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold farWeight
      calc _ = L ^ 2 * Real.exp (-‖scaledSite R x - b 2‖) * Real.exp (-‖scaledSite R x - b 3‖) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hx
    calc _ = ENNReal.ofReal (w 0 (b 0)) * ENNReal.ofReal (w 1 (b 1)) * F b * (ENNReal.ofReal (farWeight L (scaledSite R x) (b 2)) * ENNReal.ofReal (farWeight L (scaledSite R x) (b 3))) := by ring
      _ ≤ ENNReal.ofReal (w 0 (b 0)) * ENNReal.ofReal (w 1 (b 1)) * F b * (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (Real.exp (-‖scaledSite R x - b 2‖))) := mul_le_mul_right h2 _
      _ = _ := by ring
  -- the sum with a cutoff
  let S (n : ℕ) : ℝ := ∑' y : Site × Site, ζ n (scaledSite R y.1) * ζ n (scaledSite R y.2) * traceTerm (flowKernel ε R) T y 2 0 u
  have hS (n : ℕ) : HasSum (fun x => κ * Ψ (A n x) (A n x)) (S n) := by
    have hfs : (Function.support fun y => unitSource ε R (ζ n) y).Finite := finite_unitSource hR0 (hζ2 n)
    let Λ : Finset Site := hfs.toFinset
    have h0 (y : Site) (hy : y ∉ Λ) : ζ n (scaledSite R y) = 0 := by
      have h1 : unitSource ε R (ζ n) y = 0 := by simpa [Λ] using hy
      rw [unitSource, ← hs] at h1
      exact (mul_eq_zero.1 h1).resolve_left hRs.ne'
    have h1 : S n = ∑ y ∈ Λ ×ˢ Λ, ζ n (scaledSite R y.1) * ζ n (scaledSite R y.2) * traceTerm (flowKernel ε R) T y 2 0 u := by
      refine tsum_eq_sum fun y hy => ?_
      rw [mem_product, not_and_or] at hy
      rcases hy with hy | hy
      · rw [h0 _ hy, zero_mul, zero_mul]
      · rw [h0 _ hy, mul_zero, zero_mul]
    rw [h1]
    have h2 := hasSum_sum fun y (_ : y ∈ Λ ×ˢ Λ) => (hQ y.1 y.2).mul_left (ζ n (scaledSite R y.1) * ζ n (scaledSite R y.2) * Ψ (Pi.single y.1 1) (Pi.single y.2 1))
    have h3 (y : Site × Site) : ζ n (scaledSite R y.1) * ζ n (scaledSite R y.2) * traceTerm (flowKernel ε R) T y 2 0 u = ζ n (scaledSite R y.1) * ζ n (scaledSite R y.2) * Ψ (Pi.single y.1 1) (Pi.single y.2 1) * flowKernel ε R (y.1 - y.2) := by
      rw [traceTerm]
      ring
    rw [sum_congr rfl fun y _ => h3 y]
    refine h2.congr_fun fun x => ?_
    rw [bilinear_expand hΨ Λ (fun y hy => by rw [hAcut, h0 y hy, zero_mul]) (fun y hy => by rw [hAcut, h0 y hy, zero_mul]), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hAcut, hAcut]
    ring
  -- the uniform bound
  set G : (Fin 4 → Space) → ℝ≥0∞ := fun b => ENNReal.ofReal (w 0 (b 0)) * ENNReal.ofReal (w 1 (b 1)) * F b with hG
  have hGm : Measurable G := (((hw 0).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal.mul ((hw 1).measurable.comp (measurable_pi_apply 1)).ennreal_ofReal).mul hF
  have hbound (n : ℕ) : ENNReal.ofReal |S n| ≤ ENNReal.ofReal (K * P ^ 4 * (3 * (4 * B * K)) ^ 2 * C + 1) * ∫⁻ b, G b := by
    rw [← (hS n).tsum_eq, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_tsum_le_tsum_enorm).trans ?_
    have h1 (x : Site) : ‖κ * Ψ (A n x) (A n x)‖ₑ ≤ ENNReal.ofReal (κ * (P ^ 4 * L ^ 2)) * ∫⁻ b : Fin 4 → Space, ENNReal.ofReal (Real.exp (-‖scaledSite R x - b 2‖)) * G b := by
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hκ0, ENNReal.ofReal_mul hκ0, ENNReal.ofReal_mul hκ0, mul_assoc]
      exact mul_le_mul_right (hterm n x) _
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun x => ?_]
    swap
    · exact (Measurable.mul (by fun_prop) hGm).aemeasurable
    have h2 : ∫⁻ b, ∑' x, ENNReal.ofReal (Real.exp (-‖scaledSite R x - b 2‖)) * G b ≤ ENNReal.ofReal (C * R ^ 3) * ∫⁻ b, G b := by
      rw [← lintegral_const_mul _ hGm]
      refine lintegral_mono fun b => ?_
      dsimp only
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (hsum R hR1 (b 2)) _
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : R ^ alphaExp ε * (R ^ (-s) * R ^ (-s)) * R ^ 3 = 1 := by
      have : (R : ℝ) ^ 3 = R ^ (3 : ℝ) := by exact_mod_cast (Real.rpow_natCast R 3).symm
      rw [this, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0, hs, show alphaExp ε + (-((3 + alphaExp ε) / 2) + -((3 + alphaExp ε) / 2)) + 3 = 0 by ring, Real.rpow_zero]
    calc κ * (P ^ 4 * L ^ 2) * (C * R ^ 3) ≤ K * R ^ alphaExp ε * (P ^ 4 * L ^ 2) * (C * R ^ 3) := by gcongr
      _ = K * P ^ 4 * (3 * (4 * B * K)) ^ 2 * C * (R ^ alphaExp ε * (R ^ (-s) * R ^ (-s)) * R ^ 3) := by simp only [L]; ring
      _ ≤ _ := by rw [e1]; linarith
  -- the limit
  have hsm : Summable fun y => traceTerm (flowKernel ε R) T y 2 0 u := by
    obtain ⟨κ', -, h1⟩ := fastFam_flowKernel ε one_pos hR1 0
    exact summable_trace_of_norms hε hR1 hT hfin ⟨κ', fun y => by simpa using h1 R ⟨hR1, le_rfl⟩ y⟩ (by norm_num) isSource_zero hufin
  have hζ (z : Space) : ∀ᶠ n in atTop, ζ n z = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    filter_upwards [eventually_ge_atTop N] with n hn
    refine hψ.eq_one _ ?_
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have hlim : Tendsto S atTop (𝓝 (jetTrace (flowKernel ε R) T 2 0 u)) := by
    refine tendsto_tsum_of_dominated_convergence hsm.norm (fun y => ?_) (.of_forall fun n y => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hζ (scaledSite R y.1), hζ (scaledSite R y.2)] with n h1 h2
      rw [h1, h2, one_mul, one_mul]
      rfl
    · have h1 (z : Space) : |ζ n z| ≤ 1 := by
        rw [abs_of_nonneg (hψ.mem_Icc _).1]
        exact (hψ.mem_Icc _).2
      rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (h1 _) (h1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact le_of_tendsto (ENNReal.tendsto_ofReal hlim.abs) (.of_forall hbound)

end Phi44Eps.Proofs.SourceFlow
