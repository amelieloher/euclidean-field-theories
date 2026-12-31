module

public import SigmaModel.Proofs.Spin.Divergence.SliceAssembly
public import SigmaModel.Proofs.Spin.Output.KernelBounds

/-!
# Uniform scalar thresholds for the transfer
L3305–L3317 and L3364–L3371. Polynomial logarithmic factors are absorbed by
the noise, and the weighted inverse suppresses the auxiliary boundary strip.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.SpinDivergence

open Bg SpinOutput SpinPredictionBounds
noncomputable section

theorem spin_window_card (o : Lattice) (r : ℕ) :
    (spinWindow o r).card = (2*r+1)^2 := by
  rw [spinWindow,Fintype.card_piFinset]
  have hn (j : Fin 2) : (Finset.Icc (o j-(r:ℤ)) (o j+r)).card = 2*r+1 := by
    rw [Int.card_Icc]
    omega
  simp only [hn,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem radius_scale_bounds (a b σ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hσ : 1 ≤ σ) (hlog : Real.log b ≤ 2*σ) :
    let E := a*(2^10+1)+1
    Real.log b^10 ≤ (spinRadius a b : ℝ) ∧ (spinRadius a b : ℝ) ≤ E*σ^10 := by
  intro E
  have ha₀ : 0 ≤ a := by linarith
  have hl := Real.log_nonneg hb
  have hceil : (⌈Real.log b^10⌉₊ : ℝ) ≤ (2^10+1)*σ^10 := by
    have hh := pow_le_pow_left₀ hl hlog 10
    rw [mul_pow] at hh
    linarith [(Nat.ceil_lt_add_one (pow_nonneg hl 10)).le,one_le_pow₀ hσ (n := 10)]
  refine ⟨?_,?_⟩
  · unfold spinRadius
    exact (Nat.le_ceil _).trans ((le_mul_of_one_le_left (by positivity) ha).trans (Nat.le_ceil _))
  · unfold spinRadius
    have h := Nat.ceil_lt_add_one (show 0 ≤ a*(⌈Real.log b^10⌉₊ : ℝ) by positivity)
    dsimp only [E]
    nlinarith only [h.le,mul_le_mul_of_nonneg_left hceil ha₀,one_le_pow₀ hσ (n := 10)]

theorem eventual_poly_noise (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 2*(1+Real.log b) →
      C*spinNoise b*σ^m ≤ 1 := by
  obtain ⟨b₀,_,h⟩ := noise_small m (show 0 < (max 1 C)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop b₀] with b hb σ hs hu
  calc
    _ ≤ C*(max 1 C)⁻¹ := by rw [mul_assoc]; gcongr; exact h b σ hb hs hu
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr (le_max_right _ _)

theorem eventual_sigma_ge (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ σ ≥ 1+Real.log b/2, C ≤ σ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2*C)] with b hb σ hs
  linarith

theorem residual_power (M b : ℝ) (_hM : 0 < M) (hb : 2 ≤ b) :
    2*spinNoise b^(2*⌈M⌉₊+4+1) ≤ b^(-M) := by
  have hb₀ : 0 < b := by linarith
  have hg := noise_pos hb₀
  have hg₁ : spinNoise b ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by linarith))
  let k := ⌈M⌉₊
  have hk : M ≤ (k : ℝ) := Nat.le_ceil _
  calc
    _ ≤ 2*spinNoise b^(2*(k+1)) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hg.le hg₁ (by dsimp [k]; omega)) (by norm_num)
    _ = 2*(b⁻¹)^(k+1) := by rw [pow_mul,noise_sq hb₀]
    _ = 2*b^(-(k+1:ℕ):ℝ) := by
      rw [Real.rpow_neg hb₀.le,Real.rpow_natCast,inv_pow]
    _ ≤ 2*b^(-M-1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast; linarith
    _ ≤ b^(-M) := by
      rw [sub_eq_add_neg,Real.rpow_add hb₀,Real.rpow_neg hb₀.le (1:ℝ),Real.rpow_one]
      calc
        _ = (2*b⁻¹)*b^(-M) := by ring
        _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hb₀.le _) (by
          rw [← div_eq_mul_inv]; exact (div_le_one hb₀).mpr hb)

theorem strip_exponential {a b σ α : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ Real.log b)
    (hσ : 0 < σ) (hu : σ ≤ 2*(1+Real.log b)) (hα : 0 < α) :
    Real.exp (-α*((spinRadius a b:ℝ)/28)/σ^6) ≤
      Real.exp (-(α/(28*4^6))*Real.log b^(3/2:ℝ)) := by
  have hl : 0 < Real.log b := by linarith
  have hs : σ ≤ 4*Real.log b := by linarith
  have hr : Real.log b^10 ≤ (spinRadius a b:ℝ) := by
    unfold spinRadius
    exact (Nat.le_ceil _).trans ((le_mul_of_one_le_left (by positivity) ha).trans (Nat.le_ceil _))
  have hpow : Real.log b^(3/2:ℝ) ≤ Real.log b^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have hp : (Real.log b^4 / 4^6)*σ^6 ≤ (spinRadius a b : ℝ) := by
    calc
      _ ≤ (Real.log b^4/4^6)*(4*Real.log b)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hs _) (by positivity)
      _ = Real.log b^10 := by ring
      _ ≤ _ := hr
  have hh : Real.log b^4/4^6 ≤ (spinRadius a b:ℝ)/σ^6 :=
    (le_div_iff₀ (pow_pos hσ _)).mpr hp
  apply Real.exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hpow (show (0:ℝ) ≤ 4^6 by norm_num)) (show 0 ≤ α/28 by positivity)
  have ht' := mul_le_mul_of_nonneg_left hh (show 0 ≤ α/28 by positivity)
  have hh := neg_le_neg (ht.trans ht')
  convert hh using 1 <;> ring

theorem strip_polynomial_budget (N N₁ Csp E₁ P₁ b σ c M : ℝ) (d : ℕ)
    (hb : 0 < b) (hσ : 0 ≤ σ) (hu : σ ≤ 2*(1+Real.log b))
    (hH : 0 ≤ N*N₁*Csp*E₁*50*P₁)
    (htail : max 1 ((N*N₁*Csp*E₁*50*P₁)*2^(52+d))*
      (1+Real.log b)^(52+d)*Real.exp (-c*Real.log b^(3/2:ℝ)) ≤ b^(-M)) :
    (N*σ^20)*N₁*(Csp*spinNoise b^2*(E₁*σ^20)*
      Real.exp (-c*Real.log b^(3/2:ℝ))*(2*(25*σ^12*(P₁*b*σ^d)))) ≤ b^(-M) := by
  let H := N*N₁*Csp*E₁*50*P₁
  calc
    _ = H*σ^(52+d)*Real.exp (-c*Real.log b^(3/2:ℝ)) := by
      have hh : spinNoise b^2*b = 1 := by rw [noise_sq hb,inv_mul_cancel₀ hb.ne']
      rw [← mul_one (H*σ^(52+d)*Real.exp (-c*Real.log b^(3/2:ℝ))),← hh,pow_add]
      dsimp only [H]
      ring
    _ ≤ max 1 (H*2^(52+d))*(1+Real.log b)^(52+d)*
        Real.exp (-c*Real.log b^(3/2:ℝ)) := by
      have hh := pow_le_pow_left₀ hσ hu (52+d)
      rw [mul_pow] at hh
      have hlog : 0 ≤ 1+Real.log b := by linarith
      calc
        _ ≤ H*(2^(52+d)*(1+Real.log b)^(52+d))*
            Real.exp (-c*Real.log b^(3/2:ℝ)) := by gcongr
        _ = (H*2^(52+d))*(1+Real.log b)^(52+d)*
            Real.exp (-c*Real.log b^(3/2:ℝ)) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    _ ≤ _ := htail

end

end SigmaModel.SpinDivergence
