module

public import SigmaModel.Proofs.Cal.CancelContraction.ClippedRemainder
public import SigmaModel.Proofs.Cal.Cancel.Estimates
public import SigmaModel.Proofs.Cal.CancelContraction.Scales

/-!
# Absorb the logarithmic patch factors in CalCancelContraction, P2:L4956–4961
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal

/-- Both the patch size and the number of its internal bonds are quadratic in its radius. -/
theorem patch_counts {s : Schedule} {hs : s.Valid} {i : Fin (s.J+1)}
    (x : s.LevelSite true i) (m : ℕ) :
    ((ball x m).card : ℝ) ≤ 4*(1+(m : ℝ))^2 ∧
      ((internalBonds hs i x m).card : ℝ) ≤ 8*(1+(m : ℝ))^2 := by
  have := s.levelNeZero hs true i
  have h := CalCancel.card_ball_le x m
  have h₁ : ((ball x m).card : ℝ) ≤ (2*(m : ℝ)+1)^2 := by exact_mod_cast h
  have hsub : internalBonds hs i x m ⊆ ball x m ×ˢ (Finset.univ : Finset (Fin 2)) :=
    fun e he => Finset.mem_product.2 ⟨(Finset.mem_filter.1 he).2.1, Finset.mem_univ _⟩
  have h₂ := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h₂
  have h₂' : ((internalBonds hs i x m).card : ℝ) ≤ 2*(ball x m).card := by
    rw [mul_comm]
    exact_mod_cast h₂
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- The derivative budget separates a quarter from the relative generator and
absorbs all remaining multiples of the previous derivative into a second quarter. -/
theorem derivative_budget {C J K A CR CH a c k N m ε : ℝ}
    (hm : 0 ≤ m) (_hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hCR : 0 ≤ CR) (hCH : 0 ≤ CH) (ha : 0 ≤ a) (hc : 0 ≤ c) (hε : 0 < ε)
    (hk₀ : 0 ≤ k) (hk : k ≤ 1/4) (hN : 0 ≤ N) (hN' : N ≤ 4*(1+m)^2)
    (hC' : C ≤ J*(1+m)^3)
    (hsmall : (1+12*CR*A+40*J*K+8*K)*((1+m)^6*ε) ≤ 1/8) :
    a*k + CR*A*(12*m*ε*a) + c*CH*A +
      (8*C*a*k*m/ε)*(N*(K*ε^2)) + (C*a+c*CH)*(N*(K*(1+2*m)*ε)) ≤
        3*a/8 + CH*(A+1)*c := by
  let p := 1+m
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hU : 1+2*m ≤ 2*p := by dsimp [p]; linarith
  have hmp : m ≤ p := by dsimp [p]; linarith
  have h16 : p ≤ p^6 := le_self_pow₀ hp (by decide)
  have h36 : p^3 ≤ p^6 := pow_le_pow_right₀ hp (by decide)
  have hcvel : N*(K*(1+2*m)*ε) ≤ 8*K*(p^6*ε) := by
    calc
      _ ≤ (4*p^2)*(K*(2*p)*ε) := by gcongr
      _ = 8*K*(p^3*ε) := by ring
      _ ≤ _ := by gcongr
  have hcomm : CR*A*(12*m*ε*a) ≤ (12*CR*A)*(p^6*ε)*a := by
    calc
      _ ≤ CR*A*(12*p^6*ε*a) := by gcongr; exact hmp.trans h16
      _ = _ := by ring
  have hbad : (8*C*a*k*m/ε)*(N*(K*ε^2)) ≤ (32*J*K)*(p^6*ε)*a := by
    calc
      _ = 8*C*a*k*m*N*K*ε := by field_simp
      _ ≤ 8*(J*p^3)*a*1*p*(4*p^2)*K*ε := by gcongr; linarith
      _ = _ := by ring
  have hverr : C*a*(N*(K*(1+2*m)*ε)) ≤ (8*J*K)*(p^6*ε)*a := by
    calc
      _ ≤ (J*p^3)*a*((4*p^2)*(K*(2*p)*ε)) := by gcongr
      _ = _ := by ring
  have hsingle : N*(K*(1+2*m)*ε) ≤ 1 := by
    have hh : 8*K*(p^6*ε) ≤ 1/8 :=
      (mul_le_mul_of_nonneg_right (show 8*K ≤ 1+12*CR*A+40*J*K+8*K by
        nlinarith [mul_nonneg (mul_nonneg hCR hA) (by norm_num : 0 ≤ (12 : ℝ)),
          mul_nonneg hJ hK]) (by positivity)).trans hsmall
    exact hcvel.trans (hh.trans (by norm_num))
  have hcH := mul_le_mul_of_nonneg_left hsingle (mul_nonneg hc hCH)
  have ha' := mul_le_mul_of_nonneg_right hsmall ha
  have ha₀ := mul_le_mul_of_nonneg_left hk ha
  have hpε : 0 ≤ (1+8*K)*(p^6*ε)*a := by positivity
  rw [add_mul (C*a) (c*CH)]
  nlinarith only [hcomm, hbad, hverr, hcH, ha', ha₀, hpε]

/-- The aligned first-moment error grows by at most the fifth power of the radius. -/
theorem alignment_budget {C J K CH a c N m θ : ℝ}
    (hm : 0 ≤ m) (_hC : 0 ≤ C) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hCH : 0 ≤ CH)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hN : 0 ≤ N) (hN' : N ≤ 4*(1+m)^2)
    (hC' : C ≤ J*(1+m)^3) :
    (2*C*a+c*CH)*(N*(K*θ)) ≤ (8*J+4*CH)*K*(1+m)^5*θ*(a+c) := by
  let p := 1+m
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hh : CH ≤ CH*p^3 := le_mul_of_one_le_right hCH (one_le_pow₀ hp)
  calc
    _ ≤ (2*(J*p^3)*a+c*(CH*p^3))*((4*p^2)*(K*θ)) := by gcongr
    _ ≤ _ := by
      have h : 0 ≤ 4*(2*J*c+CH*a)*K*p^5*θ := by positivity
      nlinarith only [h]

/-- Choose the strength threshold for both derivative and alignment errors. -/
theorem small_patch_budgets (Dp η τ J C : ℝ)
    (hDp : 0 < Dp) (hη : 0 < η) (hτ : 0 < τ) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀,
      let m := ⌈Dp*logScale b⌉₊
      let ε := b^(-(1/4 : ℝ))
      ε ≤ η ∧ 3*ε < τ ∧ J*((1+(m : ℝ))^6*ε) ≤ 1/8 ∧
        C*((1+(m : ℝ))^5*b^(-(1/2 : ℝ))) ≤ 1/8 := by
  let δ := min η (min (τ/4) ((8*(1+J+C))⁻¹))
  have hδ : 0 < δ := lt_min hη (lt_min (by positivity) (by positivity))
  obtain ⟨b₀, hb₀, hs⟩ := patch_power_small Dp hDp 6 hδ
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb m ε
  have hb₁ := hb₀.trans hb
  have hp : 1 ≤ 1+(m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hb₁) _
  have hsmall : (1+(m : ℝ))^6*ε ≤ δ := hs b hb
  have hε' : ε ≤ δ := (le_mul_of_one_le_left hε.le (one_le_pow₀ hp)).trans hsmall
  have hθ : b^(-(1/2 : ℝ)) ≤ ε :=
    Real.rpow_le_rpow_of_exponent_le hb₁ (by norm_num)
  have h5 : (1+(m : ℝ))^5*b^(-(1/2 : ℝ)) ≤ (1+(m : ℝ))^6*ε := by
    exact mul_le_mul (pow_le_pow_right₀ hp (by decide)) hθ (by positivity) (by positivity)
  have h := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM : (1+J+C)*((1+(m : ℝ))^6*ε) ≤ 1/8 := by
    have he : (1+J+C)*((8*(1+J+C))⁻¹) = 1/8 := by field_simp
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq he
  refine ⟨hε'.trans (min_le_left _ _), ?_, ?_, ?_⟩
  · have ht := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · exact (mul_le_mul_of_nonneg_right (by linarith : J ≤ 1+J+C) (by positivity)).trans hM
  · exact ((mul_le_mul_of_nonneg_left h5 hC).trans
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ 1+J+C) (by positivity))).trans hM

end SigmaModel.CalCancelContraction


