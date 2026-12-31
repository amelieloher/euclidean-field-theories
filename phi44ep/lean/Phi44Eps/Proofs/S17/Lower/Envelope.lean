module

public import Phi44Eps.Proofs.S17.Lower.Inputs
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length

/-!
# The inverse mobility and its lower envelope

Paper `paper/phi44eps.tex`, lines 6868–6886. For the rate `κ` with (e.junc.hyp), `ℓ = ℓ_T(κ)` and `a = a_T(κ)`: the envelope `a̲_T` lies between `1` and `ā_T`, it has the slope `δ` (`slopeEnv_step`), `a` is at most
`C e^Λ (R/s) a̲_T(s)` (`invMob_le_env`), and `a̲_T(s) ≤ C (s/4s₀)^{Cḡ}` (`env_le`), `a ≤ C R/s₀` (`invMob_le_length`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.Lower

variable {M : ObsModel} {J : JunctionConstants} {T κ : ℝ}

/-! ### Lengths -/

section Lengths

variable (hM : M.IsAdmissible) (hT : 4 * M.s₀ ≤ T) (hκ : 0 < κ)

include hM hT hκ

theorem length_mem : ∃ L : ℝ, M.length (.ofReal T) κ < L ∧ ∀ s, 0 < s → s < L →
    0 < M.rateAt (.ofReal T) s ∧ M.length (.ofReal T) (M.rateAt (.ofReal T) s) = s ∧ 1 ≤ M.invMobAt (.ofReal T) s ∧ ∀ s', 0 < s' → s' ≤ s → M.invMobAt (.ofReal T) s' ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)
  refine ⟨_, (h1.mapsTo hκ).2, fun s hs hsL => ⟨(h4 s ⟨hs, hsL⟩).1, (h4 s ⟨hs, hsL⟩).2, h6 s ⟨hs, hsL⟩, fun s' hs' hss => h5 ⟨hs', hss.trans_lt hsL⟩ ⟨hs, hsL⟩ hss⟩⟩

theorem invMobAt_length : M.invMobAt (.ofReal T) (M.length (.ofReal T) κ) = M.invMob (.ofReal T) κ := by
  obtain ⟨-, -, h3, -⟩ := lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)
  rw [ObsModel.invMobAt, h3 κ hκ]

theorem one_le_invMobAt {s : ℝ} (hs : 0 < s) (hsℓ : s ≤ M.length (.ofReal T) κ) : 1 ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨L, hL, H⟩ := length_mem hM hT hκ
  exact (H s hs (hsℓ.trans_lt hL)).2.2.1

theorem invMobAt_mono {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : M.invMobAt (.ofReal T) s' ≤ M.invMobAt (.ofReal T) s := by
  obtain ⟨L, hL, H⟩ := length_mem hM hT hκ
  exact (H s (hs'.trans_le hss) (hsℓ.trans_lt hL)).2.2.2 s' hs' hss

/-- The rate of a shorter length. -/
theorem exists_rate {s : ℝ} (hs : 0 < s) (hsℓ : s ≤ M.length (.ofReal T) κ) : ∃ κ' : ℝ, κ ≤ κ' ∧ M.length (.ofReal T) κ' = s ∧ M.invMob (.ofReal T) κ' = M.invMobAt (.ofReal T) s := by
  obtain ⟨L, hL, H⟩ := length_mem hM hT hκ
  obtain ⟨h1, h2, -⟩ := H s hs (hsℓ.trans_lt hL)
  refine ⟨_, ?_, h2, rfl⟩
  have h := (lengthBijection M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT)).2.1
  by_contra hlt
  have h3 := h h1 hκ (not_le.1 hlt)
  rw [h2] at h3
  linarith

/-- `a_T(κ) κ ℓ^α = 1`, and `κ ≤ θ`. -/
theorem rate_facts (hℓ : 4 * M.s₀ ≤ M.length (.ofReal T) κ) :
    1 ≤ M.invMob (.ofReal T) κ ∧ M.invMob (.ofReal T) κ * κ * M.length (.ofReal T) κ ^ M.α = 1 ∧ κ ≤ M.θ := by
  obtain ⟨h1, -, -, h4, h5, -, -, -, -, -, h6⟩ := lengthSlopes M hM (.ofReal T) (ENNReal.ofReal_le_ofReal hT) κ hκ
  have h7 : 0 < M.length (.ofReal T) κ ^ M.α := Real.rpow_pos_of_pos h1 _
  refine ⟨h4, ?_, (h6 hℓ).1.trans (h6 hℓ).2⟩
  rw [h5, mul_assoc]
  exact inv_mul_cancel₀ (by positivity)

end Lengths

/-! ### The envelope -/

section Envelope

variable (hM : M.IsAdmissible) (hT : 4 * M.s₀ ≤ T) (hκ : 0 < κ) {δ : ℝ} (hδ : 0 ≤ δ)

include hM hT hκ

private theorem env_bddBelow {s : ℝ} (hsℓ : s ≤ M.length (.ofReal T) κ) : BddBelow (Set.range fun s' : Set.Icc (4 * M.s₀) s => (s / s') ^ δ * M.invMobAt (.ofReal T) s') := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s', rfl⟩
  have h1 : (0 : ℝ) < s' := by linarith [s'.2.1, hM.s₀_pos]
  have h2 := one_le_invMobAt hM hT hκ h1 (s'.2.2.trans hsℓ)
  have h3 : 0 ≤ s / (s' : ℝ) := div_nonneg (h1.le.trans s'.2.2) h1.le
  positivity

theorem env_le_invMobAt {s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : M.slopeEnv δ T s ≤ M.invMobAt (.ofReal T) s :=
  ObsModel.slopeEnv_le M hs hM.s₀_pos fun s' hs' => zero_le_one.trans (one_le_invMobAt hM hT hκ (by linarith [hs'.1, hM.s₀_pos]) (hs'.2.trans hsℓ))

include hδ in
theorem one_le_env {s : ℝ} (hs : 4 * M.s₀ ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : 1 ≤ M.slopeEnv δ T s := by
  have hne : Nonempty (Set.Icc (4 * M.s₀) s) := ⟨⟨s, hs, le_rfl⟩⟩
  refine le_ciInf fun s' => ?_
  have h1 : (0 : ℝ) < s' := by linarith [s'.2.1, hM.s₀_pos]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ((one_le_div h1).2 s'.2.2) hδ) (one_le_invMobAt hM hT hκ h1 (s'.2.2.trans hsℓ))

/-- (e.junc.env): the slope of the envelope. -/
theorem env_step {s s' : ℝ} (hs' : 4 * M.s₀ ≤ s') (hss : s' ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) : M.slopeEnv δ T s ≤ (s / s') ^ δ * M.slopeEnv δ T s' := by
  have h0 := hM.s₀_pos
  have h1 : 0 < s' := by linarith
  have hs0 : 0 < s := by linarith
  have h2 : 0 < (s / s') ^ δ := Real.rpow_pos_of_pos (div_pos (by linarith) h1) _
  have hne : Nonempty (Set.Icc (4 * M.s₀) s') := ⟨⟨s', hs', le_rfl⟩⟩
  rw [← div_le_iff₀' h2]
  refine le_ciInf fun r => ?_
  have h3 : (0 : ℝ) < r := by linarith [r.2.1]
  rw [div_le_iff₀' h2]
  refine (ciInf_le (env_bddBelow hM hT hκ hsℓ) ⟨r, r.2.1, r.2.2.trans hss⟩).trans_eq ?_
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ h1.ne']

end Envelope

/-! ### The consequences of the hypotheses (e.junc.hyp) -/

variable {c₁ C₀ Rmax R s : ℝ} {C : Consts}

private theorem toReal_step {a b c x : ℝ} {n m : ℝ≥0∞} (hc : 0 ≤ c) (hx : 0 ≤ x) (h1 : ENNReal.ofReal a ≤ .ofReal c * n) (h2 : n ≤ .ofReal x * m) (hb : 0 ≤ b) (h3 : m ≤ .ofReal b) :
    a ≤ c * x * b := by
  have h : ENNReal.ofReal a ≤ .ofReal (c * x * b) := by
    calc _ ≤ ENNReal.ofReal c * (.ofReal x * .ofReal b) := h1.trans (by gcongr; exact h2.trans (by gcongr))
      _ = _ := by rw [mul_assoc c, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hx]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

section Hyp

variable (hC : C.Pos) (I : Inputs c₁ C J M Rmax) (hC₀ : 0 ≤ C₀) (hg : 0 ≤ J.gbar) (hR : 4 * M.s₀ ≤ R) (hRT : R ≤ T) (hTm : T ≤ Rmax) (H : M.LowerJunctionHyp J C₀ T R κ)

include hC I hC₀ hR hRT hTm H

/-- `ā_T(s) ≤ C (s/4s₀)^{Cḡ}` (e.junc.static). -/
theorem invMobAt_le_rpow (hs : 4 * M.s₀ ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) :
    M.invMobAt (.ofReal T) s ≤ C₀ * (C.growth * (min s R / (4 * M.s₀)) ^ (C.growth * J.gbar)) * C.start := by
  have h0 := I.adm.s₀_pos
  have := hC.growth
  have h1 : 4 * M.s₀ ≤ min s R := le_min hs hR
  have h2 : 0 ≤ min s R / (4 * M.s₀) := div_nonneg (by linarith) (by linarith)
  exact toReal_step hC₀ (by positivity) (H.invMob_le s ⟨hs, hsℓ⟩) (I.growth _ _ le_rfl h1 ((min_le_right _ _).trans (hRT.trans hTm))) hC.start.le I.start

include hg in
/-- `a ≤ C e^Λ (R/s) a̲_T(s)` for `s ≤ min(ℓ,R)`, if `C ḡ ≤ δ ≤ 1` (e.junc.static, with the envelope). -/
theorem invMob_le_env {δ : ℝ} (hgδ : C.growth * J.gbar ≤ δ) (hδ : δ ≤ 1) (hs : 4 * M.s₀ ≤ s) (hsℓ : s ≤ M.length (.ofReal T) κ) (hsR : s ≤ R) :
    M.invMob (.ofReal T) κ ≤ C₀ * C.growth * Real.exp J.Λ * (R / s) * M.slopeEnv δ T s := by
  have h0 := I.adm.s₀_pos
  have hgr := hC.growth
  have hT := hR.trans hRT
  set ℓ := M.length (.ofReal T) κ with hℓ
  set m := min ℓ R with hm
  have hs0 : 0 < s := by linarith
  have hsm : s ≤ m := le_min hsℓ hsR
  have hp : 0 ≤ C.growth * J.gbar := by positivity
  have hne : Nonempty (Set.Icc (4 * M.s₀) s) := ⟨⟨s, hs, le_rfl⟩⟩
  have hK : 0 ≤ C₀ * C.growth * Real.exp J.Λ * (R / s) := by have := div_pos (hs0.trans_le hsR) hs0; positivity
  rw [ObsModel.slopeEnv, Real.mul_iInf_of_nonneg hK]
  refine le_ciInf fun r => ?_
  have hr1 := r.2.1
  have hr2 := r.2.2
  have hr0 : (0 : ℝ) < r := by linarith
  have ha : 0 ≤ M.invMobAt (.ofReal T) r := zero_le_one.trans (one_le_invMobAt I.adm hT H.rate_pos hr0 (hr2.trans hsℓ))
  have hm0 : 0 < m := hs0.trans_le hsm
  have hR0 : 0 < R := hs0.trans_le hsR
  have h1 := toReal_step hC₀ (by have := div_pos (hs0.trans_le hsm) hr0; positivity) (H.invMob_le ℓ ⟨H.le_length, le_rfl⟩)
    (I.growth r m hr1 (hr2.trans hsm) ((min_le_right _ _).trans (hRT.trans hTm))) (by positivity) (H.cost_le r ⟨hr1, hr2.trans hsm⟩)
  rw [hℓ, invMobAt_length I.adm hT H.rate_pos] at h1
  have h2 : (m / r) ^ (C.growth * J.gbar) ≤ R / s * (s / r) ^ δ := by
    have e : m / (r : ℝ) = m / s * (s / r) := by field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    have a1 : 1 ≤ m / s := (one_le_div hs0).2 hsm
    have a2 : 1 ≤ s / (r : ℝ) := (one_le_div hr0).2 hr2
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le a2 hgδ) (by positivity) (by positivity)
    calc _ ≤ (m / s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le a1 (hgδ.trans hδ)
      _ ≤ R / s := by
        rw [Real.rpow_one]
        gcongr
        exact min_le_right _ _
  refine h1.trans ?_
  calc _ ≤ C₀ * (C.growth * (R / s * (s / r) ^ δ)) * (Real.exp J.Λ * M.invMobAt (.ofReal T) r) := by gcongr
    _ = _ := by ring

/-- `a ≤ C R/(4s₀)`. -/
theorem invMob_le_length (hgδ : C.growth * J.gbar ≤ 1) : M.invMob (.ofReal T) κ ≤ C₀ * C.growth * C.start * (R / (4 * M.s₀)) := by
  have h0 := I.adm.s₀_pos
  have hgr := hC.growth
  have hst := hC.start
  have h1 := invMobAt_le_rpow hC I hC₀ hR hRT hTm H H.le_length le_rfl
  rw [invMobAt_length I.adm (hR.trans hRT) H.rate_pos] at h1
  have h2 : 1 ≤ min (M.length (.ofReal T) κ) R / (4 * M.s₀) := (one_le_div (by linarith)).2 (le_min H.le_length hR)
  have h3 : (min (M.length (.ofReal T) κ) R / (4 * M.s₀)) ^ (C.growth * J.gbar) ≤ R / (4 * M.s₀) := by
    calc _ ≤ (min (M.length (.ofReal T) κ) R / (4 * M.s₀)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hgδ
      _ ≤ _ := by
        rw [Real.rpow_one]
        gcongr
        exact min_le_right _ _
  calc _ ≤ _ := h1
    _ ≤ C₀ * (C.growth * (R / (4 * M.s₀))) * C.start := by gcongr
    _ = _ := by ring

end Hyp

end Phi44Eps.Proofs.Lower
