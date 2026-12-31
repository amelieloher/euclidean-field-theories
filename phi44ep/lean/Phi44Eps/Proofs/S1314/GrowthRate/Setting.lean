module

public import Phi44Eps.Statements.S1314.GrowthRate
public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S1314.GrowthRate.Limit
import Phi44Eps.Proofs.S1314.GrowthRate.Basic
import Phi44Eps.Proofs.S1314.GrowthRate.Product
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Statements.P1a.LateCoupling

/-!
# The facts about the response that the growth rate rests on

Paper `paper/phi44eps.tex`, lines 5268–5307. For one choice of the constants and one `ε`: the size of `θ_{r,R}`, the product formula e.therm.product in the form of logarithms, with an absolute error `D`, and the
limit of Step 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GrowthRate

/-- What Steps 1 and 3 of the proof of Proposition 14.4 use, with an absolute number `D`. -/
structure IsGrowth (K : StaticConstants) (ε D : ℝ) : Prop where
  pos : 0 < ε
  one_le : 1 ≤ K.Rstar
  critical : WeakOn K ε 1 (criticalMass ε 1) (Ici K.Rstar)
  coupling_pos : ∀ R : ℝ, K.Rstar ≤ R → 0 < runningCoupling ε 1 (criticalMass ε 1) R
  size : ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R → WeakOn K ε g lam (Icc K.Rstar R) →
    0 < response ε g lam R r ∧ Real.log (R / r) - D ≤ Real.log (response ε g lam R r) ∧ Real.log (response ε g lam R r) ≤ 2 * Real.log (R / r) + D
  product : ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r₀ r R : ℝ, K.Rstar ≤ r₀ → r₀ ≤ r → r ≤ R → WeakOn K ε g lam (Icc K.Rstar R) →
    |Real.log (response ε g lam R r₀) - Real.log (response ε g lam r r₀) - Real.log (response ε g lam R r)| ≤ D
  late : ∀ (g : ℕ → ℝ≥0∞) (lam : ℕ → ℝ) (S : ℕ → ℝ≥0∞) (N : ℕ → ℝ), IsLateSequence K ε g lam S N → ∀ l : ℝ, 0 < l →
    Tendsto (fun k => response ε (g k) (lam k) (N k) (N k / l)) atTop (𝓝 (thetaStar ε l))

private theorem abs_log_le {c C x : ℝ} (hc : 0 < c) (h1 : c ≤ x) (h2 : x ≤ C) : |Real.log x| ≤ |Real.log c| + |Real.log C| := by
  have h3 := Real.log_le_log hc h1
  have h4 := Real.log_le_log (hc.trans_le h1) h2
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)], by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

private theorem log_product {a b c d L : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hL : |Real.log d| ≤ L) (h : |a / (b * c / d) - 1| ≤ 1 / 2) :
    |Real.log a - Real.log b - Real.log c| ≤ Real.log 2 + L := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 : Real.log (a / (b * c / d)) = Real.log a - Real.log b - Real.log c + Real.log d := by
    rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) hd.ne', Real.log_mul hb.ne' hc.ne']
    ring
  have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ a / (b * c / d))
  have h5 := Real.log_le_log (by linarith) (by linarith : a / (b * c / d) ≤ 2)
  rw [h3] at h4 h5
  rw [one_div, Real.log_inv] at h4
  obtain ⟨h6, h7⟩ := abs_le.1 hL
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `N → ∞` along a sequence of Proposition 10.1. -/
private theorem tendsto_length {K : StaticConstants} (hK : 1 ≤ K.Rstar) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {g : ℕ → ℝ≥0∞} {lam : ℕ → ℝ} {S : ℕ → ℝ≥0∞} {N : ℕ → ℝ}
    (h : IsLateSequence K ε g lam S N) : Tendsto N atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h.late
  filter_upwards [h.late.eventually_ge_atTop 0] with k hk
  have h2 : 1 ≤ lateLength K.Rstar ε (g k) := hK.trans (le_lateLength (g k) (zero_le_one.trans hK) h0 h1)
  have h3 : 0 ≤ N k := by
    by_contra h4
    exact absurd hk (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h4) (one_pos.trans_le h2)))
  exact div_le_self h3 h2

/-- The facts hold for the constants of the paper. -/
theorem exists_isGrowth (h1 : Phi44Eps.LossOfMemory.Stmt) (h2 : Phi44Eps.SourceFunctionals.Stmt) (h3 : Phi44Eps.ResponseAtSources.Stmt)
    (h4 : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) (h5 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) :
    ∀ᶠ Cw : ℝ in atTop, ∃ D : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → IsGrowth K ε D := by
  filter_upwards [responseProduct_of h1 h2 h3 h4 h5, exists_response, h4, h5, criticalMassFlowCritical] with Cw hp hr hf hs hc
  obtain ⟨P, hp⟩ := hp
  obtain ⟨c, hc0, C, hr⟩ := hr
  obtain ⟨_, hc⟩ := hc
  have hP : 0 < 1 / (2 * (|P| + 1)) := by positivity
  refine ⟨Real.log 2 + (|Real.log c| + |Real.log C|), (((hp.and hr).and (hf.and hs)).and (hc.and
    (forStaticConstants_bounds Cw one_pos (G := fun _ => 1 / (2 * (|P| + 1))) (fun _ _ => hP) fun _ _ => 1))).mono ?_⟩
  rintro K - ⟨⟨⟨⟨e₁, he₁, hp⟩, e₂, he₂, hr⟩, ⟨e₃, he₃, hf⟩, e₄, he₄, hs⟩, ⟨e₅, he₅, hc⟩, -, ⟨hg0, hg1⟩, hK⟩
  refine ⟨min (min (min e₁ e₂) (min e₃ e₄)) (min e₅ (1 / 10)), by positivity, fun ε h0 hε => ?_⟩
  simp only [lt_min_iff] at hε
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨-, w1, w2, -⟩ := hc ε h0.le hε.2.1 1 one_pos
  refine ⟨h0, hK, w2, fun R hR => (hr ε h0 hε.1.1.2 1 _ w1 R R hR le_rfl (w2.mono fun x hx => hR.trans hx.1)).2.1, fun g lam hgb r R hr0 hrR hw => ?_, fun g lam hgb r₀ r R hr₀ hr0 hrR hw => ?_, fun g lam S N hN l hl => ?_⟩
  · have hrp : 0 < r := one_pos.trans_le (hK.trans hr0)
    have hx : 1 ≤ R / r := (one_le_div hrp).2 hrR
    have hx0 : 0 < R / r := one_pos.trans_le hx
    obtain ⟨p1, -, -, ⟨p2, p3⟩, -, p4, p5⟩ := hr ε h0 hε.1.1.2 g lam hgb r R hr0 hrR (hw.mono (Icc_subset_Icc_left hr0))
    have hC : 0 < C := hc0.trans_le (p2.trans p3)
    have q1 := Real.log_le_log (mul_pos hc0 hx0) p4
    have q2 := Real.log_le_log p1 p5
    rw [Real.log_mul hc0.ne' hx0.ne'] at q1
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at q2
    refine ⟨p1, ?_, ?_⟩
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c), Real.log_nonneg hx]
  · obtain ⟨p1, p2, p3, p4⟩ := hp ε h0 hε.1.1.1 g lam hgb r₀ r R hr₀ hr0 hrR hw
    have p5 := (hr ε h0 hε.1.1.2 g lam hgb r₀ R hr₀ (hr0.trans hrR) (hw.mono (Icc_subset_Icc_left hr₀))).1
    have hrs := hr₀.trans hr0
    obtain ⟨-, -, -, ⟨p6, p7⟩, -⟩ := hr ε h0 hε.1.1.2 g lam hgb r r hrs le_rfl (hw.mono (Icc_subset_Icc hrs hrR))
    refine log_product p5 p1 p2 p3 (abs_log_le hc0 p6 p7) ((p4 K.gw fun r' hr' => (hw r' ⟨hrs.trans hr'.1, hr'.2⟩).coupling).trans ?_)
    calc P * K.gw ≤ (|P| + 1) * (1 / (2 * (|P| + 1))) := mul_le_mul (by linarith [le_abs_self P]) hg1 hg0.le (by positivity)
      _ = 1 / 2 := by field_simp
  · obtain ⟨q1, -, q2, -⟩ := hf ε h0 hε.1.2.1 g lam S N hN
    exact tendsto_response h0 hε.2.2.le hN.param (tendsto_length hK h0 (by linarith [hε.2.2]) hN) (q1.mono fun k hk => hk.2.1) q2
      ((hs ε h0 hε.1.2.2 g lam S N hN).2.2 2 (by norm_num)) hl

end Phi44Eps.Proofs.GrowthRate
