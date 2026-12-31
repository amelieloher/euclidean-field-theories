module

public import Phi44Eps.Proofs.S9.LinearEquation.Contract
public import Phi44Eps.Proofs.S9.LinearEquation.Combine
import Phi44Eps.Proofs.S9.LinearEquation.TaylorMass
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The bound of one order

Paper `paper/phi44eps.tex`, Steps 3 and 4 of the proof of Theorem 9.10 (lines 3284–3311), in situation (a), if the forcing of the order `ℓ` is bounded in terms of the brackets of e.src.gap (`HasForcingBound`). For `ℓ ≥ 5` the propagation contracts,
`5θ - 3 ≥ 1/2` (`exists_gap_order`). For every order a step from `ϱR` to `R` with a fixed small `ϱ` contracts outside a region of bounded amplitudes and diameters, and in this region Taylor's formula applies (`exists_step_order`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

open BackPath KernelNorm

variable {l : ℕ}

/-! ### Integrals over the lengths -/

private theorem lintegral_rate {R' R : ℝ} (hR' : 0 < R') (hR : R' ≤ R) : ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal (r⁻¹ * (r / R) ^ (1 / 4 : ℝ)) ≤ ENNReal.ofReal 4 := by
  have hR0 := hR'.trans_le hR
  have h1 (r : ℝ) (hr : r ∈ Set.uIcc R' R) : HasDerivAt (fun r => 4 * (r / R) ^ (1 / 4 : ℝ)) (r⁻¹ * (r / R) ^ (1 / 4 : ℝ)) r := by
    rw [Set.uIcc_of_le hR] at hr
    have hr0 := hR'.trans_le hr.1
    have h2 := (((hasDerivAt_id r).div_const R).rpow_const (p := 1 / 4) (.inl (div_pos hr0 hR0).ne')).const_mul 4
    refine h2.congr_deriv ?_
    rw [id_eq, Real.rpow_sub_one (div_pos hr0 hR0).ne']
    field_simp
  have hc : ContinuousOn (fun r : ℝ => r⁻¹ * (r / R) ^ (1 / 4 : ℝ)) (Set.uIcc R' R) := by
    rw [Set.uIcc_of_le hR]
    exact (continuousOn_inv₀.mono fun r hr => (hR'.trans_le hr.1).ne').mul ((continuousOn_id.div_const R).rpow_const fun r _ => .inr (by norm_num))
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hc.intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hc.intervalIntegrable), ← intervalIntegral.integral_of_le hR, h3, div_self hR0.ne', Real.one_rpow]
  · refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (R' / R) ^ (1 / 4 : ℝ) := by positivity
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have := hR'.trans hr.1
    positivity

/-- For a rate `p ≥ 1/2` the integral over the lengths is at most a supremum with a rate `1/4`. -/
private theorem lintegral_gap {R' R p : ℝ} (hR' : 0 < R') (hR : R' ≤ R) (hp : 1 / 2 ≤ p) (m : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ p) * m r) ≤ ENNReal.ofReal 4 * ⨆ r ∈ Set.Icc R' R, ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ)) * m r := by
  have hR0 := hR'.trans_le hR
  set S := ⨆ r ∈ Set.Icc R' R, ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ)) * m r with hS
  have h1 : ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ p) * m r) ≤ ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal (r⁻¹ * (r / R) ^ (1 / 4 : ℝ)) * S := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have hr0 := hR'.trans hr.1
    have h2 : 0 < r / R := div_pos hr0 hR0
    have h3 : (r / R) ^ p ≤ (r / R) ^ (1 / 4 : ℝ) * (r / R) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add h2]
      exact Real.rpow_le_rpow_of_exponent_ge h2 ((div_le_one hR0).2 hr.2) (by linarith)
    calc _ ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ) * (r / R) ^ (1 / 4 : ℝ)) * m r) := by
          rw [abs_of_pos (inv_pos.2 hr0)]
          gcongr
      _ = ENNReal.ofReal (r⁻¹ * (r / R) ^ (1 / 4 : ℝ)) * (ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ)) * m r) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), ENNReal.ofReal_mul (Real.rpow_nonneg h2.le _)]
          ring
      _ ≤ _ := mul_le_mul_right (le_iSup₂ (f := fun r (_ : r ∈ Set.Icc R' R) => ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ)) * m r) r ⟨hr.1.le, hr.2⟩) _
  refine h1.trans ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_le_mul_left (lintegral_rate hR' hR) _

private theorem rate_le {x p ϱ : ℝ} (hϱ : 0 < ϱ) (h1 : ϱ ≤ x) (h2 : x ≤ 1) (hp : -3 ≤ p) : x ^ p ≤ (ϱ ^ 3)⁻¹ := by
  have hx : 0 < x := hϱ.trans_le h1
  calc x ^ p ≤ x ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx h2 hp
    _ = (x ^ 3)⁻¹ := by
      rw [Real.rpow_neg hx.le]
      congr 1
      exact_mod_cast Real.rpow_natCast x 3
    _ ≤ (ϱ ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hϱ.le h1 3)

/-- For lengths with a bounded ratio every rate `p ≥ -3` is harmless. -/
private theorem lintegral_step {R' R p ϱ : ℝ} (hϱ : 0 < ϱ) (hR' : 0 < R') (hR : R' ≤ R) (hr : ϱ * R ≤ R') (hp : -3 ≤ p) (m : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ p) * m r) ≤ ENNReal.ofReal (ϱ ^ 4)⁻¹ * ⨆ r ∈ Set.Icc R' R, m r := by
  have hR0 := hR'.trans_le hR
  set S := ⨆ r ∈ Set.Icc R' R, m r with hS
  have h1 : ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ p) * m r) ≤ ∫⁻ _ in Set.Ioc R' R, ENNReal.ofReal ((ϱ * R)⁻¹ * (ϱ ^ 3)⁻¹) * S := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr' => ?_
    have hr0 := hR'.trans hr'.1
    have h3 : (r / R) ^ p ≤ (ϱ ^ 3)⁻¹ := rate_le hϱ ((le_div_iff₀ hR0).2 (hr.trans hr'.1.le)) ((div_le_one hR0).2 hr'.2) hp
    have h4 : |r⁻¹| ≤ (ϱ * R)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 hr0)]
      exact inv_anti₀ (by positivity) (hr.trans hr'.1.le)
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h4) (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) (le_iSup₂ (f := fun r (_ : r ∈ Set.Icc R' R) => m r) r ⟨hr'.1.le, hr'.2⟩))
  refine h1.trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc _ ≤ (ϱ * R)⁻¹ * (ϱ ^ 3)⁻¹ * R := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

/-! ### The assumptions on the forcing -/

/-- The norms of the forms, as functions of the order and of the length. -/
@[expose] noncomputable def norms (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (l : ℕ) (R : ℝ) : ℝ≥0∞ := formNorm (twoLawForm ε N g lam O l R)

/-- The larger one of the two couplings. -/
@[expose] noncomputable def coupling (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (R : ℝ) : ℝ := max (runningCoupling ε (g 0) (lam 0) (N 0 * R)) (runningCoupling ε (g 1) (lam 1) (N 1 * R))

/-- The forcing of the order `l` at the length `r` is bounded by the bracket of e.src.gap (e.src.sources, line 3267). -/
@[expose] def HasForcingBound (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (C : ℝ) (l : ℕ) (r : ℝ) : Prop :=
  ∃ G : (Fin l → Space) → ℝ≥0∞, Measurable G ∧ Invariant G ∧ IsBoundedBy ε r (fun h (v : Fin l → Space → ℝ) => twoLawForcing ε N g lam O r h v + twoLawErrorValue ε N g lam O r h v) G ∧
    mass G ≤ ENNReal.ofReal C * bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r

/-! ### The norm from pointwise bounds -/

private theorem formNorm_le {T : SourceForm l} {J : (Fin l → Space) → ℝ≥0∞}
    (h : ∀ (f : Space → ℝ) (x : Space) (a : Fin l → Space) (t : Fin l → Space → ℝ), IsC2Source f → (∀ i, IsUnitTest (x + a i) (t i)) → weight a * ENNReal.ofReal |T f t| ≤ (amp f fun i => x + a i) * J a) :
    formNorm T ≤ ∫⁻ a, J a ∂pinnedVolume l := by
  rw [formNorm_eq_mass, mass]
  refine lintegral_mono fun a => ?_
  have h0 : weight a ≠ 0 := (one_pos.trans_le (one_le_weight a)).ne'
  have ht : weight a ≠ ⊤ := by rw [weight_eq]; exact ENNReal.ofReal_ne_top
  have h1 : formSup T a ≤ (weight a)⁻¹ * J a := formSup_le fun x f hf t htt => by
    calc _ = (weight a)⁻¹ * (weight a * ENNReal.ofReal |T f t|) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
      _ ≤ (weight a)⁻¹ * ((amp f fun i => x + a i) * J a) := mul_le_mul_right (h f x a t hf htt) _
      _ = _ := by ring
  calc _ ≤ weight a * ((weight a)⁻¹ * J a) := mul_le_mul_right h1 _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-! ### One order -/

/-- The two functions of `exists_transfer_bound`, for the forcing of `HasForcingBound`; `m r` is the bracket. -/
private def Propagates (c B : ℝ) (D : ℕ → ℝ) (C K : ℝ) (l : ℕ) : Prop :=
  ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R' R : ℝ}, JetSeriesIntegral.Stmt → 0 ≤ ε → ε ≤ 1 / 5 → 0 < R' → R' ≤ R → IsGoodLength ε N g lam R' → HasTransfer ε N g lam O c B D R' R →
    (∀ r ∈ Set.Icc R' R, HasForcingBound ε N g lam O C l r) →
    ∃ J₁ J₂ : (Fin l → Space) → ℝ≥0∞, Measurable J₁ ∧ ∫⁻ a, J₁ a ∂pinnedVolume l ≤ ENNReal.ofReal (K * (R' / R) ^ (pathExponent ε * l - 3)) * norms ε N g lam O l R' ∧
      ∫⁻ a, J₂ a ∂pinnedVolume l ≤ ENNReal.ofReal K * ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ (pathExponent ε * l - 3)) * bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r) ∧
      ∀ (f : Space → ℝ) (x : Space) (a : Fin l → Space) (t : Fin l → Space → ℝ) (κ : ℝ), IsC2Source f → (∀ i, IsUnitTest (x + a i) (t i)) → IsGain (R' / R) (maxAmp f fun i => x + a i) (configDiam a) κ →
        weight a * ENNReal.ofReal |twoLawForm ε N g lam O l R f t| ≤ (amp f fun i => x + a i) * (ENNReal.ofReal κ * J₁ a + J₂ a)

private theorem exists_propagates {c : ℝ} (hc : 0 < c) (B : ℝ) (D : ℕ → ℝ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ l, 1 ≤ l → l ≤ 8 → Propagates c B D C K l := by
  have key (l : ℕ) (hl : 1 ≤ l) (hl8 : l ≤ 8) : ∃ K : ℝ, 0 ≤ K ∧ ∀ K', K ≤ K' → Propagates c B D C K' l := by
    obtain ⟨K, hK, h⟩ := exists_transfer_bound hl hl8 hc B D
    refine ⟨K * C, by positivity, fun K' hK' => ?_⟩
    intro ε N g lam O R' R HJ hε0 hε hR' hR HG HT HF
    choose! G hG1 hG2 hG3 hG4 using HF
    have hK1 : K ≤ K' := (le_mul_of_one_le_right hK.le hC).trans hK'
    obtain ⟨J₁, J₂, h1, h2, h3, h4⟩ := h hε hR' hR HT (measurable_formSup O HG hl) (formSup_shift _) (fun r hr => ⟨hG1 r hr, hG2 r hr⟩) (twoLawValue_bounded O HJ ⟨hε0, hε⟩ HG hl (by omega)) hG3
    refine ⟨J₁, J₂, h1, h2.trans ?_, h3.trans ?_, h4⟩
    · rw [← formNorm_eq_mass]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg (div_nonneg hR'.le (hR'.le.trans hR)) _))) _
    · calc _ ≤ ENNReal.ofReal K * ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal C * (ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ (pathExponent ε * l - 3)) * bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r)) := by
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun r hr => ?_) _
            refine (mul_le_mul_right (mul_le_mul_right (hG4 r (Set.Ioc_subset_Icc_self hr)) _) _).trans_eq ?_
            ring
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hK') _
  choose! K hK0 hK using key
  refine ⟨1 + ∑ l ∈ Icc 1 8, K l, le_add_of_nonneg_right (sum_nonneg fun l hl => hK0 l (mem_Icc.1 hl).1 (mem_Icc.1 hl).2), fun l h1 h2 => hK l h1 h2 _ ?_⟩
  exact (single_le_sum (f := K) (fun l hl => hK0 l (mem_Icc.1 hl).1 (mem_Icc.1 hl).2) (mem_Icc.2 ⟨h1, h2⟩)).trans (by linarith)

/-- The norm of one order, without a gain. -/
private theorem Propagates.norm_le {c B : ℝ} {D : ℕ → ℝ} {C K : ℝ} (h : Propagates c B D C K l) {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R' R : ℝ} (HJ : JetSeriesIntegral.Stmt) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 5) (hR' : 0 < R') (hR : R' ≤ R) (HG : IsGoodLength ε N g lam R') (HT : HasTransfer ε N g lam O c B D R' R) (HF : ∀ r ∈ Set.Icc R' R, HasForcingBound ε N g lam O C l r) :
    norms ε N g lam O l R ≤ ENNReal.ofReal (K * (R' / R) ^ (pathExponent ε * l - 3)) * norms ε N g lam O l R' +
      ENNReal.ofReal K * ∫⁻ r in Set.Ioc R' R, ENNReal.ofReal |r⁻¹| * (ENNReal.ofReal ((r / R) ^ (pathExponent ε * l - 3)) * bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r) := by
  obtain ⟨J₁, J₂, h1, h2, h3, h4⟩ := h HJ hε0 hε hR' hR HG HT HF
  refine (formNorm_le (J := fun a => J₁ a + J₂ a) fun f x a t hf ht => ?_).trans ?_
  · have := h4 f x a t 1 hf ht (.inl le_rfl)
    rwa [ENNReal.ofReal_one, one_mul] at this
  · rw [lintegral_add_left h1]
    exact add_le_add h2 h3

/-- The step from `ϱR` to `R` (e.src.step, line 3308). -/
private theorem Propagates.step {c B : ℝ} {D : ℕ → ℝ} {C K : ℝ} (h : Propagates c B D C K l) (hK : 0 < K) (hl : 1 ≤ l) (hl9 : l + 1 ≤ 9) {ϱ w : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hw : 1 ≤ w) (hsmall : K * (ϱ ^ 3)⁻¹ * (ϱ ^ 20 + w⁻¹) ≤ 1 / 4) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R : ℝ}, JetSeriesIntegral.Stmt → 0 ≤ ε → ε ≤ 1 / 5 → 0 < R → IsGoodLength ε N g lam (ϱ * R) → IsGoodLength ε N g lam R →
      HasTransfer ε N g lam O c B D (ϱ * R) R → (∀ r ∈ Set.Icc (ϱ * R) R, HasForcingBound ε N g lam O C l r) →
      norms ε N g lam O l R ≤ norms ε N g lam O l (ϱ * R) / 4 + ENNReal.ofReal C' * ⨆ r ∈ Set.Icc (ϱ * R) R, (formNormZero (twoLawForm ε N g lam O l r) + norms ε N g lam O (l + 1) r +
        bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r) := by
  obtain ⟨Cw, hCw, hnear⟩ := exists_near_bound hl hl9 hw
  have hK4 : 0 ≤ K * (ϱ ^ 4)⁻¹ := by positivity
  refine ⟨Cw + K * (ϱ ^ 4)⁻¹, by positivity, ?_⟩
  intro ε N g lam O R HJ hε0 hε hR HG' HG HT HF
  have hR' : 0 < ϱ * R := mul_pos hϱ hR
  have hRR : ϱ * R ≤ R := mul_le_of_le_one_left hR.le hϱ1
  have hρ : ϱ * R / R = ϱ := mul_div_cancel_right₀ _ hR.ne'
  have hp : -3 ≤ pathExponent ε * l - 3 := by
    have := half_le_pathExponent hε
    have : 0 ≤ pathExponent ε * l := by positivity
    linarith
  obtain ⟨J₁, J₂, h1, h2, h3, h4⟩ := h HJ hε0 hε hR' hRR HG' HT HF
  obtain ⟨J₃, k1, k2, k3⟩ := hnear (O := O) HJ ⟨hε0, hε⟩ HG
  rw [hρ] at h2 h4
  set κ := ϱ ^ 20 + w⁻¹ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set F : ℝ → ℝ≥0∞ := fun r => formNormZero (twoLawForm ε N g lam O l r) + norms ε N g lam O (l + 1) r + bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r with hF
  have hm : Measurable fun a => ENNReal.ofReal κ * J₁ a + J₃ a := (h1.const_mul _).add k1
  refine (formNorm_le (J := fun a => ENNReal.ofReal κ * J₁ a + J₃ a + J₂ a) fun f x a t hf ht => ?_).trans ?_
  · by_cases hs : (maxAmp f fun i => x + a i) ≤ w ∧ configDiam a ≤ w
    · refine (k3 f x a t hf ht hs.1 hs.2).trans (mul_le_mul_right ?_ _)
      exact le_add_self.trans le_self_add
    · refine (h4 f x a t κ hf ht (.inr ⟨w, hw, le_rfl, ?_⟩)).trans (mul_le_mul_right (add_le_add le_self_add le_rfl) _)
      rcases not_and_or.1 hs with h5 | h5
      · exact .inl (lt_of_not_ge h5).le
      · exact .inr (lt_of_not_ge h5).le
  · rw [lintegral_add_left hm, lintegral_add_left (h1.const_mul _), lintegral_const_mul _ h1, add_assoc]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_right h2 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hκ0, ENNReal.div_eq_inv_mul]
      refine mul_le_mul_left ?_ _
      have h5 : κ * (K * ϱ ^ (pathExponent ε * l - 3)) ≤ 1 / 4 := by
        refine le_trans ?_ hsmall
        calc _ ≤ κ * (K * (ϱ ^ 3)⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_le hϱ le_rfl hϱ1 hp) hK.le) hκ0
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    · rw [ENNReal.ofReal_add hCw.le hK4, add_mul]
      refine add_le_add (k2.trans (mul_le_mul_right ?_ _)) (h3.trans ?_)
      · exact le_self_add.trans (le_iSup₂ (f := fun r (_ : r ∈ Set.Icc (ϱ * R) R) => F r) R ⟨hRR, le_rfl⟩)
      · rw [ENNReal.ofReal_mul hK.le, mul_assoc]
        refine mul_le_mul_right ((lintegral_step hϱ hR' hRR le_rfl hp _).trans (mul_le_mul_right ?_ _)) _
        exact iSup₂_mono fun r _ => le_add_self

/-- **Steps 3 and 4**: the gap for the orders `5, …, 8`, and the step for the orders `1, …, 4`. -/
theorem exists_orders {c : ℝ} (hc : 0 < c) (B : ℝ) (D : ℕ → ℝ) {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 1 ≤ C' ∧ ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ≤ 1 ∧
    ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R₀ : ℝ} {R₁ : ℝ≥0∞}, JetSeriesIntegral.Stmt → 0 ≤ ε → ε ≤ 1 / 10 → 0 < R₀ →
      (∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → IsGoodLength ε N g lam R) → (∀ R' R : ℝ, R₀ ≤ R' → R' ≤ R → ENNReal.ofReal R < R₁ → HasTransfer ε N g lam O c B D R' R) →
      (∀ l, 1 ≤ l → l ≤ 8 → ∀ r : ℝ, R₀ ≤ r → ENNReal.ofReal r < R₁ → HasForcingBound ε N g lam O C l r) →
      (∀ l, 4 < l → l ≤ 8 → ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → norms ε N g lam O l R ≤ ENNReal.ofReal (C' * (R₀ / R) ^ (1 / 4 : ℝ)) * norms ε N g lam O l R₀ +
        ENNReal.ofReal C' * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ (1 / 4 : ℝ)) * bracket (coupling ε N g lam) (norms ε N g lam O) (fun _ R => twoLawError N R) l r) ∧
      IsStep 4 C' ϱ R₀ R₁ (coupling ε N g lam) (norms ε N g lam O) (fun l R => formNormZero (twoLawForm ε N g lam O l R)) fun _ R => twoLawError N R := by
  obtain ⟨K, hK, hP⟩ := exists_propagates hc B D hC
  have hK0 : 0 < K := by linarith
  set ϱ : ℝ := (8 * K)⁻¹ with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hϱ1 : ϱ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set w : ℝ := 8 * K * (ϱ ^ 3)⁻¹ with hwdef
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_inv_iff₀.2 ⟨by positivity, pow_le_one₀ hϱ.le hϱ1⟩)
  have hsmall : K * (ϱ ^ 3)⁻¹ * (ϱ ^ 20 + w⁻¹) ≤ 1 / 4 := by
    have h1 : K * (ϱ ^ 3)⁻¹ * ϱ ^ 20 ≤ 1 / 8 := by
      calc _ = K * ϱ ^ 17 := by field_simp
        _ ≤ K * ϱ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hϱ.le hϱ1 (by norm_num)) hK0.le
        _ = 1 / 8 := by rw [hϱdef]; field_simp
    have h2 : K * (ϱ ^ 3)⁻¹ * w⁻¹ = 1 / 8 := by rw [hwdef]; field_simp
    rw [mul_add, h2]
    linarith
  have hst (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ 8) := Propagates.step (hP l h1 h2) hK0 h1 (by omega) hϱ hϱ1 hw hsmall
  choose! Cs hCs0 hCs using hst
  have hsum : 0 ≤ ∑ l ∈ Icc 1 8, Cs l := sum_nonneg fun l hl => hCs0 l (mem_Icc.1 hl).1 (mem_Icc.1 hl).2
  have hr3 : 0 ≤ K * (ϱ ^ 3)⁻¹ := by positivity
  have hr4 : 0 ≤ K * (ϱ ^ 4)⁻¹ := by positivity
  set C' : ℝ := 4 * K + K * (ϱ ^ 3)⁻¹ + K * (ϱ ^ 4)⁻¹ + ∑ l ∈ Icc 1 8, Cs l with hC'
  refine ⟨C', by linarith, ϱ, hϱ, hϱ1, ?_⟩
  intro ε N g lam O R₀ R₁ HJ hε0 hε hR₀ HG HT HF
  have hε5 : ε ≤ 1 / 5 := by linarith
  have hsub {a R : ℝ} (hR : ENNReal.ofReal R < R₁) (ha : R₀ ≤ a) (r : ℝ) (hr : r ∈ Set.Icc a R) : R₀ ≤ r ∧ ENNReal.ofReal r < R₁ := ⟨ha.trans hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR⟩
  refine ⟨fun l hl4 hl8 R hR hR1 => ?_, fun R hR hR1 l hl1 hl4 => ?_, fun R hR hϱR hR1 l hl1 hl4 => ?_⟩
  · have hRp := hR₀.trans_le hR
    have hx : 0 < R₀ / R := div_pos hR₀ hRp
    have hx1 : R₀ / R ≤ 1 := (div_le_one hRp).2 hR
    have hθ := (pathExponent_bounds hε).1
    have hp : 1 / 2 ≤ pathExponent ε * l - 3 := by
      have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hl4
      nlinarith [half_le_pathExponent hε5]
    refine (Propagates.norm_le (hP l (by omega) hl8) HJ hε0 hε5 hR₀ hR (HG R₀ le_rfl (hsub hR1 le_rfl R₀ ⟨le_rfl, hR⟩).2) (HT R₀ R le_rfl hR hR1) fun r hr => HF l (by omega) hl8 r (hsub hR1 le_rfl r hr).1 (hsub hR1 le_rfl r hr).2).trans ?_
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) ?_
    · exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)) (Real.rpow_nonneg hx.le _) (by linarith)
    · refine (mul_le_mul_right (lintegral_gap hR₀ hR hp _) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK0.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have hRp : 0 < R := pos_of_mul_pos_right (hR₀.trans_le hR) hϱ.le
    have hle : ϱ * R ≤ R := mul_le_of_le_one_left hRp.le hϱ1
    refine (hCs l hl1 (by omega) (O := O) HJ hε0 hε5 hRp (HG _ hR (hsub hR1 hR (ϱ * R) ⟨le_rfl, hle⟩).2) (HG R (hR.trans hle) hR1) (HT _ _ hR hle hR1) fun r hr => HF l hl1 (by omega) r (hsub hR1 hR r hr).1 (hsub hR1 hR r hr).2).trans ?_
    refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have := single_le_sum (f := Cs) (fun l hl => hCs0 l (mem_Icc.1 hl).1 (mem_Icc.1 hl).2) (mem_Icc.2 ⟨hl1, (by omega : l ≤ 8)⟩)
    linarith
  · have hRp := hR₀.trans_le hR
    have hx1 : R₀ / R ≤ 1 := (div_le_one hRp).2 hR
    have hx : ϱ ≤ R₀ / R := (le_div_iff₀ hRp).2 hϱR.le
    have hp : -3 ≤ pathExponent ε * l - 3 := by
      have := half_le_pathExponent hε5
      have : 0 ≤ pathExponent ε * l := by positivity
      linarith
    refine (Propagates.norm_le (hP l hl1 (by omega)) HJ hε0 hε5 hR₀ hR (HG R₀ le_rfl (hsub hR1 le_rfl R₀ ⟨le_rfl, hR⟩).2) (HT R₀ R le_rfl hR hR1) fun r hr => HF l hl1 (by omega) r (hsub hR1 le_rfl r hr).1 (hsub hR1 le_rfl r hr).2).trans ?_
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) ?_
    · exact (mul_le_mul_of_nonneg_left (rate_le hϱ hx hx1 hp) hK0.le).trans (by linarith)
    · refine (mul_le_mul_right (lintegral_step hϱ hR₀ hR hϱR.le hp _) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK0.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Phi44Eps.Proofs.LinearEq
