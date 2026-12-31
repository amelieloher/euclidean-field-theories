module

public import SigmaModel.Statements.Replace.Replacement
public import SigmaModel.Proofs.Replace.Annular.EnergyBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # CompactReplacementUpper (P2:L1450–1456).
Uniform logarithmic contraction and inward iteration. -/

public section

namespace SigmaModel

open Compact Replace Filter

namespace ReplacementUpper

private theorem psi_nonneg {C X : ℝ} (hC : 0 < C) (hX : 0 ≤ X) :
    0 ≤ replacementPsi C X := by
  unfold replacementPsi
  positivity

private theorem contraction {C : ℝ} (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ X : ℝ, 0 ≤ X →
      Real.log (1 + replacementPsi C X) ≤ r * Real.log (1 + X) := by
  let k := C / (1 + C)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k < 1 := by dsimp [k]; rw [div_lt_one (by positivity)]; linarith
  let T := (1 + 2*C)^5
  have hT : 1 ≤ T := by dsimp [T]; exact one_le_pow₀ (by linarith)
  let r := max (4/5 : ℝ) (1 - (1-k)/(1+T))
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by
    have : 0 < (1-k)/(1+T) := div_pos (by linarith) (by linarith)
    linarith)
  refine ⟨r, hr, hr1, ?_⟩
  intro X hX
  have hψ := psi_nonneg hC hX
  have hlog : 0 ≤ Real.log (1+X) := Real.log_nonneg (by linarith)
  by_cases hXT : X ≤ T
  · have hsmall : replacementPsi C X ≤ k*X := by
      unfold replacementPsi
      exact (min_le_left _ _).trans (by dsimp [k]; ring_nf; rfl)
    have hdiff : Real.log (1+X) - Real.log (1+k*X) ≥ (1-k)*X/(1+X) := by
      have hpos : 0 < 1+k*X := by positivity
      have hpos' : 0 < 1+X := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hpos hpos')
      rw [Real.log_div hpos.ne' hpos'.ne'] at hh
      have he : (1+k*X)/(1+X)-1 = -((1-k)*X/(1+X)) := by
        field_simp; ring
      rw [he] at hh
      linarith
    have hl : Real.log (1+X) ≤ X := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < 1+X by positivity)
      linarith
    have hb : (1-k)/(1+T)*Real.log (1+X) ≤ (1-k)*X/(1+X) := calc
      _ ≤ (1-k)/(1+T)*X := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ((1-k)*X)/(1+T) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc
      _ ≤ Real.log (1+k*X) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ (1-(1-k)/(1+T))*Real.log (1+X) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
  · have hX1 : 1 ≤ X := hT.trans (le_of_lt (lt_of_not_ge hXT))
    have hpow : 1+2*C ≤ X^(1/5:ℝ) := by
      have h := Real.rpow_le_rpow (show 0 ≤ T by linarith)
        (le_of_lt (lt_of_not_ge hXT)) (show 0 ≤ (1/5:ℝ) by norm_num)
      have he : T^(1/5:ℝ) = 1+2*C := by
        dsimp [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [he] at h
    have hpow1 : 1 ≤ X^(3/5:ℝ) :=
      Real.one_le_rpow hX1 (by norm_num)
    have hpow2 := Real.rpow_le_rpow_of_exponent_le hX1
      (show (1/2:ℝ) ≤ 3/5 by norm_num)
    have hlarge : 1 + replacementPsi C X ≤ X^(4/5:ℝ) := calc
      _ ≤ 1 + C*(X^(1/2:ℝ)+X^(3/5:ℝ)) := by
        unfold replacementPsi
        linarith [min_le_right (C*X/(1+C)) (C*(X^(1/2:ℝ)+X^(3/5:ℝ)))]
      _ ≤ (1+2*C)*X^(3/5:ℝ) := by nlinarith
      _ ≤ X^(1/5:ℝ)*X^(3/5:ℝ) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
    calc
      _ ≤ Real.log (X^(4/5:ℝ)) := Real.log_le_log (by positivity) hlarge
      _ = (4/5:ℝ)*Real.log X := Real.log_rpow (by positivity) _
      _ ≤ (4/5:ℝ)*Real.log (1+X) := by
        gcongr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog

private theorem log_step {C r x y e : ℝ} (hC : 0 < C) (hy : 0 ≤ y)
    (he : 0 ≤ e) (hc : Real.log (1+replacementPsi C y) ≤ r*Real.log (1+y))
    (hxy : x ≤ replacementPsi C y + e) (hx : 0 ≤ x) :
    Real.log (1+x) ≤ r*Real.log (1+y)+e := by
  have hp := psi_nonneg hC hy
  have ht : 0 < 1+replacementPsi C y := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1+replacementPsi C y+e
    by positivity) ht)
  rw [Real.log_div (by positivity) ht.ne'] at hh
  have he' : (1+replacementPsi C y+e)/(1+replacementPsi C y)-1 ≤ e := by
    rw [sub_le_iff_le_add, div_le_iff₀ ht]
    nlinarith
  have hlog := Real.log_le_log (show 0 < 1+x by positivity) (show
    1+x ≤ 1+replacementPsi C y+e by linarith)
  linarith

private theorem iterate {r e : ℝ} (hr : 0 < r) (hr1 : r < 1) (he : 0 ≤ e)
    (G : ℕ → ℝ) (N : ℕ) (hG : ∀ n < N, G n ≤ r*G (n+1)+e) :
    G 0 ≤ r^N*G N + e/(1-r) := by
  have H (n : ℕ) (hn : n ≤ N) :
      G 0 ≤ r^n*G n + (e/(1-r))*(1-r^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      have hs := mul_le_mul_of_nonneg_left (hG n (by omega)) (pow_nonneg hr.le n)
      have hid : e/(1-r)*(1-r) = e := by field_simp [ne_of_gt (sub_pos.mpr hr1)]
      rw [pow_succ]
      nlinarith [congrArg (fun t : ℝ => t*r^n) hid]
  have hh := H N le_rfl
  have hpos : 0 ≤ e/(1-r) := by positivity
  nlinarith [mul_nonneg hpos (pow_nonneg hr.le N)]

private theorem radius_choice {T : ℝ} (hT : 1 ≤ T) :
    ∃ n : ℕ, (4:ℝ)^n ≤ T ∧ T < 4*4^n := by
  let n := ⌊Real.log T/Real.log 4⌋₊
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hTpos : 0 < T := by linarith
  have h₁ : (n:ℝ) ≤ Real.log T/Real.log 4 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hT) hlog.le)
  have h₂ : Real.log T/Real.log 4 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n, ?_, ?_⟩
  · have h := (Real.le_log_iff_exp_le hTpos).mp ((le_div_iff₀ hlog).mp h₁)
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
  · have hh := (div_lt_iff₀ hlog).mp h₂
    have h := (Real.log_lt_iff_lt_exp hTpos).mp hh
    rw [add_mul, Real.exp_add, Real.exp_nat_mul, one_mul, Real.exp_log (by norm_num)] at h
    simpa [mul_comm] using h

private theorem small_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, 0 < u → u ≤ t → u^a ≤ ε := by
  have H : Tendsto (fun u : ℝ => u^a) (nhds 0) (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    simpa [Real.zero_rpow ha.ne'] using h
  obtain ⟨t, ht, h⟩ := Metric.eventually_nhds_iff.mp
    (H.eventually (gt_mem_nhds hε))
  exact ⟨t/2, by positivity, fun u hu hut => (h (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu]; linarith)).le⟩

private theorem decay_factor {r α u : ℝ} (hr : 0 < r) (hα : 0 < α)
    (ha : 2*α < Real.log (1/r)/(4*Real.log 4)) (hu : 0 < u)
    {n : ℕ} (hn : u^(-1/4:ℝ)/8 < 4*4^n) :
    r^n ≤ 32^(8*α)*u^(2*α) := by
  have hlog : 0 < 4*Real.log 4 := by positivity [Real.log_pos (show 1 < (4:ℝ) by norm_num)]
  have h := (lt_div_iff₀ hlog).mp ha
  rw [one_div, Real.log_inv] at h
  have hrle : r ≤ (4:ℝ)^(-8*α) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log hr]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hb : u^(-1/4:ℝ)/32 ≤ (4:ℝ)^n := by linarith
  calc
    _ ≤ ((4:ℝ)^(-8*α))^n := pow_le_pow_left₀ hr.le hrle _
    _ = ((4:ℝ)^n)^(-8*α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),
        mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4), Real.rpow_natCast]
    _ ≤ (u^(-1/4:ℝ)/32)^(-8*α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 32),
        ← Real.rpow_mul hu.le, show (-1/4:ℝ)*(-8*α)=2*α by ring,
        show -8*α = -(8*α) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 32)]
      rw [div_inv_eq_mul, mul_comm]

private theorem terminal_log {u α f : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hα : 0 < α) (hf : 0 ≤ f) (hF : f ≤ 144*u^(-1/2:ℝ)) :
    Real.log (1+f) ≤ (145:ℝ)^α/α * u^(-α/2) := by
  have hpow : 1 ≤ u^(-1/2:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1
      (show (-1/2:ℝ) ≤ 0 by norm_num)
  have hh : 1+f ≤ 145*u^(-1/2:ℝ) := by linarith
  calc
    _ ≤ (1+f)^α/α := Real.log_le_rpow_div (by positivity) hα
    _ ≤ (145*u^(-1/2:ℝ))^α/α := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 145) (by positivity),
        ← Real.rpow_mul hu.le, show (-1/2:ℝ)*α = -α/2 by ring]
      ring

private theorem log_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t/2 ≤ Real.log (1+t) := by
  have hp : 0 < 1+t := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h' : (1+t)⁻¹ ≤ 1-t/2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith
  linarith

private theorem final_bound {C r α B : ℝ} (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1)
    (hc : ∀ X : ℝ, 0 ≤ X → Real.log (1+replacementPsi C X) ≤ r*Real.log (1+X))
    (hα : 0 < α) (ha : 2*α < 1/4)
    (ha' : 2*α < Real.log (1/r)/(4*Real.log 4)) (hB : 0 < B) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R, P.Local → P.u ≤ u₀ →
      (∀ l : ℝ, 8/P.u ≤ l → l ≤ P.u^(-5/4:ℝ) →
        P.F l ≤ replacementPsi C (P.F (4*l)) + B*P.u^(1/4:ℝ)) →
      P.F (8/P.u) ≤ P.u^α := by
  let K := (32:ℝ)^(8*α)*((145:ℝ)^α/α)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨t₁, ht₁, h₁⟩ := small_power (show 0 < (1/4:ℝ) by norm_num)
    (show 0 < (1/8:ℝ) by norm_num)
  obtain ⟨t₂, ht₂, h₂⟩ := small_power (show 0 < α/2 by positivity)
    (show 0 < 1/(4*K) by positivity)
  obtain ⟨t₃, ht₃, h₃⟩ := small_power (show 0 < 1/4-α by linarith)
    (show 0 < (1-r)/(4*B) by positivity)
  refine ⟨min 1 (min t₁ (min t₂ t₃)), by positivity, min_le_left _ _, ?_⟩
  intro R inst P hP hu₀ hrec
  let u := P.u
  have hu : 0 < u := (delta_pos hP.1).trans_le hP.2.2.1
  have hu1 : u ≤ 1 := hu₀.trans (min_le_left _ _)
  have hu₁ := h₁ u hu (hu₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu₂ := h₂ u hu (hu₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hu₃ := h₃ u hu (hu₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hT : 1 ≤ u^(-1/4:ℝ)/8 := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hu.le, le_div_iff₀ (by norm_num),
      one_mul, le_inv_comm₀ (by norm_num) (by positivity)]
    simpa only [one_div] using hu₁
  obtain ⟨N, hN, hN'⟩ := radius_choice hT
  let L (n : ℕ) := (4:ℝ)^n*(8/u)
  have hbase : ∀ n, 8/u ≤ L n := fun n => by
    dsimp [L]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hcap : ∀ n ≤ N, L n ≤ u^(-5/4:ℝ) := by
    intro n hn
    have hp : (4:ℝ)^n ≤ u^(-1/4:ℝ)/8 :=
      (pow_le_pow_right₀ (by norm_num) hn).trans hN
    calc
      L n ≤ (u^(-1/4:ℝ)/8)*(8/u) := by dsimp [L]; gcongr
      _ = _ := by
        rw [show (-5/4:ℝ) = -1/4-1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
        ring
  let G (n : ℕ) := Real.log (1+P.F (L n))
  have hG : ∀ n < N, G n ≤ r*G (n+1)+B*u^(1/4:ℝ) := by
    intro n hn
    have he : L (n+1) = 4*L n := by dsimp [L]; rw [pow_succ]; ring
    dsimp [G]
    rw [he]
    exact log_step hC (annular_F_nonneg P hP _) (by positivity)
      (hc _ (annular_F_nonneg P hP _)) (hrec _ (hbase n) (hcap n hn.le)) (annular_F_nonneg P hP _)
  have hL1 : 1 ≤ L N := by
    refine le_trans ?_ (hbase N)
    rw [le_div_iff₀ hu, one_mul]
    linarith
  have hterm := F_bound P hP hL1 (by
    have ht := hcap N le_rfl
    nlinarith [Real.rpow_pos_of_pos hu (-5/4:ℝ)])
  have hterm' : P.F (L N) ≤ 144*u^(-1/2:ℝ) := calc
    _ ≤ _ := hterm
    _ ≤ 144*(u^(-5/4:ℝ))^2*u^2 := by gcongr; exact hcap N le_rfl
    _ = _ := by
      rw [← Real.rpow_two (u^(-5/4:ℝ)), ← Real.rpow_mul hu.le, ← Real.rpow_two u]
      rw [mul_assoc, ← Real.rpow_add hu]
      norm_num
  have hiter := iterate hr hr1 (show 0 ≤ B*u^(1/4:ℝ) by positivity) G N hG
  have hdec := decay_factor hr hα ha' hu hN'
  have hlog := terminal_log hu hu1 hα (annular_F_nonneg P hP _) hterm'
  have hGpos : 0 ≤ G N := Real.log_nonneg (by linarith [annular_F_nonneg P hP (L N)])
  have hsub₁ : r^N*G N ≤ u^α/4 := calc
    _ ≤ (32:ℝ)^(8*α)*u^(2*α)*G N :=
      mul_le_mul_of_nonneg_right hdec hGpos
    _ ≤ (32:ℝ)^(8*α)*u^(2*α)*((145:ℝ)^α/α*u^(-α/2)) := by
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = K*u^α*u^(α/2) := by
      dsimp [K]
      calc
        _ = (32:ℝ)^(8*α)*((145:ℝ)^α/α)*(u^(2*α)*u^(-α/2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hu, show 2*α+(-α/2) = α+α/2 by ring, Real.rpow_add hu]
          ring
    _ ≤ _ := by
      calc
        _ ≤ K*u^α*(1/(4*K)) := by gcongr
        _ = _ := by field_simp
  have hsub₂ : B*u^(1/4:ℝ)/(1-r) ≤ u^α/4 := by
    rw [div_le_iff₀ (sub_pos.mpr hr1), show (1/4:ℝ) = α+(1/4-α) by ring,
      Real.rpow_add hu]
    have h := mul_le_mul_of_nonneg_left hu₃ (show 0 ≤ 4*B by positivity)
    rw [mul_div_cancel₀ _ (show (4*B:ℝ) ≠ 0 by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.le α)]
  have hlog0 : G 0 ≤ u^α/2 := by linarith
  have hsmall := log_lower (Real.rpow_nonneg hu.le α) (Real.rpow_le_one hu.le hu1 hα.le)
  have hG0 : G 0 = Real.log (1+P.F (8/u)) := by simp [G, L]
  rw [hG0] at hlog0
  by_contra! hf
  have ht := Real.log_lt_log (show 0 < 1+u^α by positivity)
    (show 1+u^α < 1+P.F (8/u) by linarith)
  linarith

end ReplacementUpper

theorem CompactReplacementUpper.proof : CompactReplacementUpper.Stmt := by
  intro C hC
  obtain ⟨r, hr, hr1, hc⟩ := ReplacementUpper.contraction hC
  refine ⟨r, hr, hr1, fun X hX => hc X hX.le, ?_⟩
  intro α hα ha ha' B hB
  exact ReplacementUpper.final_bound hC hr hr1 hc hα ha ha' hB

end SigmaModel


