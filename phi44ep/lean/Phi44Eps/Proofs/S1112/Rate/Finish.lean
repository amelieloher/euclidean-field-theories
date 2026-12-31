module

public import Phi44Eps.Proofs.S1112.Rate.Squares
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From conditional logarithms to logarithms of expectations

Paper lines 4068–4072. Cauchy--Schwarz (in its scaled Young inequality
form) controls the difference of the expectations of the exponentials.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.AverageRates

private theorem abs_log_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  have hdir (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) :
      Real.log a - Real.log b ≤ a - b := by
    have ha0 := one_pos.trans_le ha
    have hb0 := one_pos.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [show a / b - 1 = (a - b) / b by field_simp]
    exact div_le_self (sub_nonneg.2 hba) hb
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 (Real.log_le_log (one_pos.trans_le hx) h))]
    linarith [hdir y x hy hx h]
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (one_pos.trans_le hy) h))]
    exact hdir x y hx hy h

private theorem abs_sub_le_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| ≤ |Real.log x - Real.log y| * (x + y) := by
  have hdir (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
      a - b ≤ (Real.log a - Real.log b) * (a + b) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have h' : (a - b) ≤ (Real.log a - Real.log b) * a := by
      have hh := mul_le_mul_of_nonneg_right h ha.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hh
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.le)
      (sub_nonneg.2 (Real.log_le_log hb hba)))
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hx h))]
    simpa only [neg_sub, add_comm x y] using hdir y x hy hx h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy h))]
    exact hdir x y hx hy h

theorem laplace_pair_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {L L' : Ω → ℝ} (hm : Measurable L) (hm' : Measurable L')
    (hi : Integrable L P) (hi' : Integrable L' P)
    (hp : ∀ᵐ ω ∂P, 0 < L ω) (hp' : ∀ᵐ ω ∂P, 0 < L' ω)
    (h1 : 1 ≤ ∫ ω, L ω ∂P) (h1' : 1 ≤ ∫ ω, L' ω ∂P)
    {d A K : ℝ} (hd : 0 < d)
    (hs : Integrable (fun ω => L ω ^ 2) P) (hs' : Integrable (fun ω => L' ω ^ 2) P)
    (hK : ∫ ω, L ω ^ 2 ∂P ≤ K) (hK' : ∫ ω, L' ω ^ 2 ∂P ≤ K)
    (hD : Integrable (fun ω => (Real.log (L ω) - Real.log (L' ω)) ^ 2) P)
    (hDB : ∫ ω, (Real.log (L ω) - Real.log (L' ω)) ^ 2 ∂P ≤ A * d ^ 2) :
    |Real.log (∫ ω, L ω ∂P) - Real.log (∫ ω, L' ω ∂P)| ≤ (A + 4 * K) / 2 * d := by
  let F : Ω → ℝ := fun ω => Real.log (L ω) - Real.log (L' ω)
  let G : Ω → ℝ := fun ω => L ω + L' ω
  have hFm : Measurable F := hm.log.sub hm'.log
  have hGm : Measurable G := hm.add hm'
  have hGb (ω : Ω) : G ω ^ 2 ≤ 2 * (L ω ^ 2 + L' ω ^ 2) := by
    dsimp [G]
    nlinarith [sq_nonneg (L ω - L' ω)]
  have hG2 : Integrable (fun ω => G ω ^ 2) P := ((hs.add hs').const_mul 2).mono'
    (hGm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hGb ω)
  have hG2b : ∫ ω, G ω ^ 2 ∂P ≤ 4 * K := by
    refine (integral_mono hG2 ((hs.add hs').const_mul 2) hGb).trans ?_
    rw [integral_const_mul]
    change 2 * (∫ ω, L ω ^ 2 + L' ω ^ 2 ∂P) ≤ _
    rw [integral_add hs hs']
    linarith
  obtain ⟨hI, hB⟩ := integral_abs_mul_le hFm hGm hd hD hG2 hDB hG2b
  refine (abs_log_sub_le h1 h1').trans ?_
  rw [← integral_sub hi hi']
  refine (abs_integral_le_integral_abs (f := fun ω => L ω - L' ω)).trans (le_trans ?_ hB)
  apply integral_mono_ae (hi.sub hi').abs hI
  filter_upwards [hp, hp'] with ω ho ho'
  exact (abs_sub_le_log ho ho').trans_eq (by simp only [F, G, abs_mul, abs_of_nonneg (add_nonneg ho.le ho'.le)])

end Phi44Eps.Proofs.AverageRates
