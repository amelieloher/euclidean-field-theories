module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S10.Decay.Steps
import Phi44Eps.Proofs.S10.LateLaw.Distance
import Phi44Eps.Proofs.S10.LateLaw.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# Two critical laws approach each other

Paper `paper/phi44eps.tex`, lines 3489–3506 (Steps 1 and 2 of the proof of Proposition 10.2). Proposition 10.5 is the hypothesis. The band (e.fix.band) bounds the first factor on the right of (e.fix.scalar) by `-ε + C₁ε²`. Step 1 is
applied at the lengths `ε^{2/θ} N_i` and gives `dist₁ ≤ Cε²` at the lengths `N_i`; Step 2 then gives the decay.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace CriticalDecay

/-- The first factor on the right of (e.fix.scalar), from the band. -/
private theorem factor_le {c T ε β x y m : ℝ} (hc : 0 < c) (hT : 0 ≤ T) (h0 : 0 < ε) (h1 : ε ≤ 1) (hy : c * ε ≤ y) (hx : |x - m| ≤ T * ε ^ 2) (hy' : |y - m| ≤ T * ε ^ 2)
    (hβ : |β * y - ε| ≤ T * ε ^ 2) : |x - y| ≤ 2 * T * ε ^ 2 ∧ ε - β * (x + y) ≤ -(ε - (2 * T + (1 + T) / c * (2 * T)) * ε ^ 2) := by
  have hy0 : 0 < y := (by positivity : 0 < c * ε).trans_le hy
  have hxy : |x - y| ≤ 2 * T * ε ^ 2 := by
    have e1 := abs_le.1 hx
    have e2 := abs_le.1 hy'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e3 := abs_le.1 hβ
  have hε2 : T * ε ^ 2 ≤ T * ε := mul_le_mul_of_nonneg_left (by nlinarith) hT
  have hβ' : |β| ≤ (1 + T) / c := by
    rw [le_div_iff₀ hc]
    have h3 : |β| * y ≤ (1 + T) * ε := by
      have h4 : |β * y| ≤ (1 + T) * ε := abs_le.2 ⟨by nlinarith, by linarith⟩
      rwa [abs_mul, abs_of_pos hy0] at h4
    have h4 : |β| * c * ε ≤ (1 + T) * ε := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans h3
    exact le_of_mul_le_mul_right h4 h0
  refine ⟨hxy, ?_⟩
  have h5 : |β * (x - y)| ≤ (1 + T) / c * (2 * T * ε ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hβ' hxy (abs_nonneg _) (by positivity)
  have h6 := (abs_le.1 h5).1
  linarith

/-- The waiting (e.fix.wait): the lengths `N` and `ε^{2/θ} N` are late in the sense of Section 10 if `N ≥ R_g`. -/
private theorem waiting {θ ε Rstar : ℝ} (hθ : 0 < θ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (h2 : (2 + 2 / θ) * ε ≤ 1) (hR : 1 ≤ Rstar) {g : ℝ≥0∞} {N : ℝ} (hN : lateLength Rstar ε g ≤ N) :
    ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ ε ^ (2 / θ) * N ∧ ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ N := by
  obtain ⟨w1, w2⟩ := waiting_lengths h0 h1 h2 hR g
  have hpos : 0 ≤ earlyLateLength Rstar ε g := (Real.rpow_nonneg h0.le _).trans w1
  have h3 : ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ ε ^ (2 / θ) * N := by
    calc ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g = ε ^ (2 / θ) * (ε ^ (-(2 + 2 / θ)) * earlyLateLength Rstar ε g) := by
          rw [← mul_assoc, ← Real.rpow_add h0]
          ring_nf
      _ ≤ ε ^ (2 / θ) * N := mul_le_mul_of_nonneg_left (w2.trans hN) (Real.rpow_nonneg h0.le _)
  have hN0 : 0 ≤ N := (mul_nonneg (Real.rpow_nonneg h0.le _) hpos).trans (w2.trans hN)
  exact ⟨h3, h3.trans (mul_le_of_le_one_left hN0 (Real.rpow_le_one h0.le (by linarith) (by positivity)))⟩

end CriticalDecay

open CriticalDecay

/-- **Two critical laws approach each other** (e.fix.decay, line 3496), from Proposition 10.5. -/
theorem criticalLawDecay_of (h : Phi44Eps.LawComparison.Stmt) : Phi44Eps.CriticalLawDecay.Stmt := by
  obtain ⟨Cw, ⟨θ, hθ, hθ', h1⟩, h2, h3, ⟨_, h4⟩⟩ := (h.and (lateLaw.and (lateLawDistance.and criticalMassFlowCritical))).exists
  obtain ⟨δ, h5⟩ := Eventually.exists (h1.and (h2.and (h3.and h4)))
  obtain ⟨gw, h6⟩ := h5.exists
  obtain ⟨r, h7⟩ := eventually_atTop.1 h6
  refine ⟨max r 1, by positivity, fun Rstar hRstar => ?_⟩
  obtain ⟨⟨C, ε₁, hε₁, H1⟩, ⟨c, hc, T, ε₂, hε₂, H2⟩, ⟨E, ε₃, hε₃, H3⟩, ε₄, hε₄, H4⟩ := h7 Rstar ((le_max_left _ _).trans hRstar)
  have hR1 : 1 ≤ Rstar := (le_max_right _ _).trans hRstar
  set C' : ℝ := |C| + 1 with hC'
  have hC0 : 0 < C' := by positivity
  have hCC : C ≤ C' := (le_abs_self C).trans (by linarith)
  set A : ℝ := 2 * |T| with hA
  set E' : ℝ := C' * (|E| + 1 + A) * 2 with hE'
  set C₁ : ℝ := 2 * |T| + (1 + |T|) / c * (2 * |T|) with hC₁
  have hA0 : 0 ≤ A := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hE0 : 0 ≤ E' := by positivity
  refine ⟨C₁ + 4 * C', by positivity, fun c₁ hc₁ => ?_⟩
  have hc₁0 : 0 < c₁ := by linarith
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min (1 / 2) θ) (min (2 + 2 / θ)⁻¹ c₁⁻¹)), (C' + 1) * (2 * A + 2 * E' + 2), by positivity, fun ε h0 hε => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, e7, e8⟩ := hε
  have hϖ : 0 < ε - c₁ * ε ^ 2 := by
    have h8 : c₁ * ε < 1 := by
      have := mul_lt_mul_of_pos_left e8 hc₁0
      rwa [mul_inv_cancel₀ hc₁0.ne'] at this
    have := mul_pos h0 (sub_pos.2 h8)
    linarith
  have hwait : (2 + 2 / θ) * ε ≤ 1 := by
    have h8 : 0 < 2 + 2 / θ := by positivity
    have := mul_le_mul_of_nonneg_left e7.le h8.le
    rwa [mul_inv_cancel₀ h8.ne'] at this
  refine ⟨hϖ, fun g₁ g₂ N₁ N₂ hg₁ hg₂ hN₁ hN₂ O R hR => ?_⟩
  obtain ⟨-, hf₁, hw₁, -⟩ := H4 ε h0.le e4 g₁ hg₁
  obtain ⟨-, hf₂, hw₂, -⟩ := H4 ε h0.le e4 g₂ hg₂
  have hT : T * ε ^ 2 ≤ |T| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity)
  have hmono : ∀ (g : ℝ≥0∞) (M x : ℝ), ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ M → 1 ≤ x → ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ M * x := fun g M x hM hx => by
    have h8 : 0 ≤ ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g :=
      mul_nonneg (Real.rpow_nonneg h0.le _) ((Real.rpow_nonneg h0.le _).trans (waiting_lengths h0 e5.le hwait hR1 g).1)
    exact hM.trans (le_mul_of_one_le_right (h8.trans hM) hx)
  -- the comparison and the band at all late lengths
  have key : ∀ M₁ M₂ : ℝ, ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g₁ ≤ M₁ → ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g₂ ≤ M₂ →
      Comparison θ C' ε (fun x => lawDistance ε O g₁ (criticalMass ε g₁) (M₁ * x) g₂ (criticalMass ε g₂) (M₂ * x))
        (fun x => runningCoupling ε g₁ (criticalMass ε g₁) (M₁ * x) - runningCoupling ε g₂ (criticalMass ε g₂) (M₂ * x))
        (fun x => ε - runningBeta ε g₂ (criticalMass ε g₂) (M₂ * x) * (runningCoupling ε g₁ (criticalMass ε g₁) (M₁ * x) + runningCoupling ε g₂ (criticalMass ε g₂) (M₂ * x))) ∧
      ∀ x, 1 ≤ x → |runningCoupling ε g₁ (criticalMass ε g₁) (M₁ * x) - runningCoupling ε g₂ (criticalMass ε g₂) (M₂ * x)| ≤ A * ε ^ 2 ∧
        ε - runningBeta ε g₂ (criticalMass ε g₂) (M₂ * x) * (runningCoupling ε g₁ (criticalMass ε g₁) (M₁ * x) + runningCoupling ε g₂ (criticalMass ε g₂) (M₂ * x)) ≤ -(ε - C₁ * ε ^ 2) := by
    intro M₁ M₂ hM₁ hM₂
    refine ⟨fun w hw => ?_, fun x hx => ?_⟩
    · obtain ⟨k1, f, k2, k3⟩ := H1 ε h0 e1 g₁ g₂ (criticalMass ε g₁) M₁ M₂ ⊤ hf₁ hg₂ ENNReal.one_lt_top hM₁ hM₂ (hw₁.mono fun x hx => hx.1) O w hw
      exact ⟨k1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC) le_rfl), f, k2,
        k3.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC (by positivity))) le_rfl)⟩
    · obtain ⟨-, -, -, -, -, -, b1⟩ := H2 ε h0 e2 g₁ (criticalMass ε g₁) hf₁ ⊤ (hw₁.mono fun x hx => hx.1) (M₁ * x) (hmono g₁ M₁ x hM₁ hx) ENNReal.ofReal_lt_top
      obtain ⟨⟨b2, -⟩, -, -, -, -, -, b3⟩ := H2 ε h0 e2 g₂ (criticalMass ε g₂) hf₂ ⊤ (hw₂.mono fun x hx => hx.1) (M₂ * x) (hmono g₂ M₂ x hM₂ hx) ENNReal.ofReal_lt_top
      exact factor_le hc (abs_nonneg T) h0 (by linarith) b2 ((b1 rfl).1.trans hT) ((b3 rfl).1.trans hT) ((b3 rfl).2.trans hT)
  obtain ⟨v₁, u₁⟩ := waiting hθ h0 e5.le hwait hR1 hN₁
  obtain ⟨v₂, u₂⟩ := waiting hθ h0 e5.le hwait hR1 hN₂
  -- Step 1 at the lengths `ε^{2/θ} N_i`
  have hstart : lawDistance ε O g₁ (criticalMass ε g₁) (N₁ * 1) g₂ (criticalMass ε g₂) (N₂ * 1) ≤ ENNReal.ofReal (E' * ε ^ 2) := by
    obtain ⟨k1, k2⟩ := key _ _ v₁ v₂
    have hd := H3 ε h0 e3 g₁ g₂ (criticalMass ε g₁) hf₁ hg₂ ⊤ (hw₁.mono fun x hx => hx.1) (ε ^ (2 / θ) * N₁ * 1) (ε ^ (2 / θ) * N₂ * 1) (hmono g₁ _ 1 v₁ le_rfl) ENNReal.ofReal_lt_top
      (hmono g₂ _ 1 v₂ le_rfl) O
    have hr : 1 ≤ ε ^ (-(2 / θ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 (by linarith) (neg_nonpos.2 (by positivity))
    have k3 := distance_le_waiting hθ hC0.le h0 (by linarith) hA0 (abs_nonneg E) k1 (hd.trans (ENNReal.ofReal_le_ofReal (le_abs_self E))) (fun x hx => (k2 x hx).1) hr
    have hcancel : ∀ N : ℝ, ε ^ (2 / θ) * N * ε ^ (-(2 / θ)) = N * 1 := fun N => by
      rw [mul_right_comm, ← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero, one_mul, mul_one]
    have hpow : (ε ^ (-(2 / θ))) ^ (-θ) = ε ^ 2 := by
      rw [← Real.rpow_mul h0.le, ← Real.rpow_natCast]
      congr 1
      push_cast
      field_simp
    simp only [hcancel, hpow] at k3
    exact k3.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hE']; ring)))
  -- Step 2
  obtain ⟨k1, k2⟩ := key _ _ u₁ u₂
  have hϖθ : ε - c₁ * ε ^ 2 ≤ θ := by
    have : 0 ≤ c₁ * ε ^ 2 := by positivity
    linarith
  exact distance_add_le hC0 h0 hA0 hE0 k1 hstart (fun x hx => (k2 x hx).1) (fun x hx => (k2 x hx).2) hc₁ hϖ hϖθ hR

end Phi44Eps.Proofs
