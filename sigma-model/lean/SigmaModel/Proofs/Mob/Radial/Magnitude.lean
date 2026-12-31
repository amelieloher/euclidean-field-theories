module

public import SigmaModel.Statements.Mob.Radial
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Magnitude error of a radial test
L5164–L5166 and L5263. Smoothness near unit length and polynomial growth
give a pointwise error controlled by the departure of the length from one.
-/

public section

namespace SigmaModel.MobRadialBounds

open Filter Asymptotics

private theorem local_radial {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ C ≥ (0 : ℝ), ∀ x : Amb n,
      |‖x‖ - 1| < ε → ‖Ψ x - ψ 1 • x‖ ≤ C * |‖x‖ - 1| := by
  obtain ⟨_,_,δ,hδ,hd,he⟩ := h
  have hmem : (1:ℝ) ∈ Set.Ioo (1-δ) (1+δ) := ⟨by linarith,by linarith⟩
  have hdiff : DifferentiableAt ℝ ψ 1 :=
    (hd.differentiableOn (by simp) 1 hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)
  obtain ⟨C,hC⟩ := hdiff.isBigO_sub.exists_nonneg
  have hh := Metric.eventually_nhds_iff.mp hC.2.bound
  obtain ⟨η,hη,hη'⟩ := hh
  let ε := min 1 (min δ η/4)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨ε,hε,min_le_left _ _,6*C,mul_nonneg (by norm_num) hC.1,?_⟩
  intro x hx
  have hlen : ‖x‖ < 2 := by
    have := abs_lt.mp (hx.trans_le (min_le_left _ _))
    linarith
  have heq : |‖x‖^2 - 1| = |‖x‖ - 1| * (‖x‖+1) := by
    rw [show ‖x‖^2-1 = (‖x‖-1)*(‖x‖+1) by ring,abs_mul,abs_of_nonneg (show 0 ≤ ‖x‖+1 by positivity)]
  have h3 : |‖x‖^2 - 1| ≤ 3*|‖x‖-1| := by
    rw [heq]
    nlinarith only [abs_nonneg (‖x‖-1),hlen]
  have hδ' : |‖x‖^2 - 1| < δ := by
    have hε' := min_le_right 1 (min δ η/4)
    have hb := min_le_left δ η
    linarith
  have hη'' : dist (‖x‖^2) 1 < η := by
    rw [Real.dist_eq]
    have hε' := min_le_right 1 (min δ η/4)
    have hb := min_le_right δ η
    linarith
  have hp := hη' hη''
  change ‖ψ (‖x‖^2) - ψ 1‖ ≤ C * ‖‖x‖^2 - 1‖ at hp
  simp only [Real.norm_eq_abs] at hp
  rw [he x hδ', ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (C * |‖x‖^2-1|)*2 :=
      mul_le_mul hp hlen.le (norm_nonneg _) (mul_nonneg hC.1 (abs_nonneg _))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h3 hC.1]

/-- Global radial error, with a polynomial factor that is bounded near the sphere. -/
theorem radial_growth {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) :
    ∃ C ≥ (0 : ℝ), ∃ d : ℕ, ∀ x : Amb n,
      ‖Ψ x - ψ 1 • x‖ ≤ C * |‖x‖-1| * (1+|‖x‖-1|)^d := by
  obtain ⟨ε,hε,hε₁,C,hC,hlocal⟩ := local_radial h
  obtain ⟨G,hG,d,hG'⟩ := h.2.1
  let K := (G*2^d+|ψ 1|)/ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max C K,hC.trans (le_max_left _ _),max d 1,fun x => ?_⟩
  let t := |‖x‖-1|
  have ht : 0 ≤ t := abs_nonneg _
  have hnorm : ‖x‖ ≤ 1+t := by dsimp [t]; linarith [le_abs_self (‖x‖-1)]
  by_cases hx : t < ε
  · exact (hlocal x hx).trans (by
      change C*t ≤ max C K*t*(1+t)^max d 1
      exact (mul_le_mul_of_nonneg_right (le_max_left C K) ht).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))))
  · have hx' : ε ≤ t := le_of_not_gt hx
    have hpow : (1+‖x‖)^d ≤ 2^d*(1+t)^max d 1 := by
      calc
        _ ≤ (2*(1+t))^d := by gcongr; linarith
        _ = 2^d*(1+t)^d := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (le_max_left d 1)) (by positivity)
    have hlen : ‖x‖ ≤ (1+t)^max d 1 :=
      hnorm.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) (le_max_right d 1))
    calc
      _ ≤ ‖Ψ x‖ + ‖ψ 1 • x‖ := norm_sub_le _ _
      _ ≤ G * (1+‖x‖)^d + |ψ 1| * ‖x‖ := by rw [norm_smul,Real.norm_eq_abs]; gcongr; exact hG' x
      _ ≤ G * (2^d*(1+t)^max d 1) + |ψ 1| * (1+t)^max d 1 := by gcongr
      _ = (G*2^d+|ψ 1|)*(1+t)^max d 1 := by ring
      _ ≤ max C K*t*(1+t)^max d 1 := by
        gcongr
        calc
          _ = K*ε := by dsimp [K]; field_simp
          _ ≤ K*t := mul_le_mul_of_nonneg_left hx' hK
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C K) ht

/-- The same error is bounded by the sum of two powers of the length deviation. -/
theorem radial_growth_powers {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (h : MobRadialTest Ψ ψ) :
    ∃ C ≥ (0 : ℝ), ∃ d : ℕ, ∀ x : Amb n,
      ‖Ψ x - ψ 1 • x‖ ≤ C * (|‖x‖-1|+|‖x‖-1|^(d+1)) := by
  obtain ⟨C,hC,d,hg⟩ := radial_growth h
  refine ⟨C*2^d,by positivity,d,fun x => (hg x).trans ?_⟩
  let t := |‖x‖-1|
  have ht : 0 ≤ t := abs_nonneg _
  change C*t*(1+t)^d ≤ C*2^d*(t+t^(d+1))
  by_cases h₁ : t ≤ 1
  · calc
      _ ≤ C*t*2^d := by gcongr; linarith
      _ = C*2^d*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have h₂ : 1 ≤ t := le_of_not_ge h₁
    calc
      _ ≤ C*t*(2*t)^d := by gcongr; linarith
      _ = C*2^d*t^(d+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (by positivity)

end SigmaModel.MobRadialBounds
