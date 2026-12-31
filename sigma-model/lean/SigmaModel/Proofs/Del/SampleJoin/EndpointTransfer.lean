module

public import SigmaModel.Proofs.Del.SampleJoin.EndpointArcBudget
public import SigmaModel.Proofs.Del.SampleJoin.Glue
public import SigmaModel.Proofs.Del.SampleJoin.SamplingLevel

/-!
# The endpoint transfer for DelSampleJoin

Fix the gradient budget for a short normalized bridge before choosing the
coarse approximation tolerance or the finite continuum net, P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del Set

theorem endpoint_transfer (increment : DelLocalIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid)
    {r G C_R e c : ℝ} (hr : 1 ≤ r) (hG : 0 ≤ G) (hCR : 0 ≤ C_R)
    (he : 0 < e) (hc : 0 ≤ c) :
    ∃ η C h₀ : ℝ, 0 < η ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
      0 < h → h ≤ 1 → h ≤ h₀ → C * h ^ (3 / 5 : ℝ) ≤ e / 2 →
      1000 * (pathRadius r + 10) / h < J.side →
      Nat.ceil (pathRadius r / h) + 2 * rules.t.rcut + 2 ≤
        Nat.ceil (100 * (pathRadius r + 10) / h) →
      0 < δ → c + 2 * δ ≤ rules.t.τ →
      2 * (C_R + 2) * h ^ (9 / 10 : ℝ) + 2 * δ ≤ min rules.t.τ rules.t.ε →
      ∀ {B : ℝ}, 0 ≤ B → B * h ≤ η → B * h ≤ h ^ (9 / 10 : ℝ) →
      ∀ (q : Spins J.side 3) (v : JoinContField),
      Ecut rules.t.rate q ≤ c ^ Compact.p →
      chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h)) (C_R * h ^ (9 / 10 : ℝ)) q →
      JoinContRegular (pathRadius r) v → DerivativeBound (pathRadius r) B v →
      joinContEnergy v (joinContDisk (2 * blendRadius r + 6)) ≤ G →
      gradDistanceSq (2 * blendRadius r + 6) v (Del.affineField h o q) ≤ η →
      (∀ x, ‖nodePoint h o x‖ ≤ 2 * blendRadius r + 6 + 3 * h →
        ‖v (nodePoint h o x) - q x‖ ≤ η) →
      ∃ hnear : ∀ x, ‖nodePoint h o x‖ ≤ blendRadius r → ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2,
        let b := radialBlend h (blendRadius r) o q v hnear
        compactArc rules.t (pathBall o r h) J.energy (J.energy q + e) δ (Real.pi / 2)
          q (b.path 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          chordWindow o (Nat.ceil (100 * (pathRadius r + 10) / h))
            (2 * (C_R + 2) * h ^ (9 / 10 : ℝ)) (b.path s) := by
  let a := blendRadius r
  let rad := pathRadius r
  have ha : 1 ≤ a := by unfold a blendRadius; linarith
  have har : 2 * a + 10 ≤ rad := by unfold rad pathRadius; linarith
  let B₀ := max (2 * (C_R + 2)) (1 + 2 * (1 + 2 * G))
  have hB₀ : 1 ≤ B₀ := (show 1 ≤ 2 * (C_R + 2) by linarith).trans (le_max_left _ _)
  obtain ⟨C, h₀, hC, hh₀, hbridge⟩ := localBridge_arc increment hrules ha hB₀
  let κ := min 1 (e / (2 * C))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκC : C * κ ≤ e / 2 := by
    have hw := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right 1 (e / (2 * C)))
    change κ * (2 * C) ≤ e at hw
    linarith
  obtain ⟨_, η, hη, _, hbudget⟩ := endpoint_local_budget ha har hCR hG hκ
  refine ⟨η, C, h₀, hη, hC, hh₀, ?_⟩
  intro J o h δ hh hh₁ hsmall herror hside hcut hδ hδτ hδb B hB hBh hBpow
    q v hE hq hv hv' hEv hgrad hclose
  obtain ⟨hnear, hb, hch⟩ := hbudget J.side hh hh₁ hB hBh hBpow hside rules.t δ c o q v
    hc hE hδτ hδb hcut hq hv hv' hEv hgrad hclose
  have hle : max (2 * (C_R + 2)) (κ ^ 2 + 2 * (1 + 2 * G)) ≤ B₀ := by
    apply max_le_max le_rfl
    nlinarith only [pow_le_pow_left₀ hκ.le hκ₁ 2]
  let b := radialBlend h a o q v hnear
  have hb₀ : LocalBridgeBudget rules.t (pathBall o r h) a B₀ h κ δ o b :=
    ⟨hb.off, hb.margin, fun s hs e he => (hb.chords s hs e he).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)), fun s hs => (hb.energy s hs).trans hle,
      hb.gradient⟩
  have hperiod : 100000 * (a + 5) / h < J.side := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hh.le) hside
    unfold pathRadius
    linarith
  have hsub : ball o (Nat.ceil (a / h)) ⊆ pathBall o r h :=
    ball_subset_of_le (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hh.le))
  have harc := hbridge J.H J.β J.R J.hs J.chain J.valid J.i h hh hsmall hperiod
    o (pathBall o r h) hsub b κ δ hκ.le hδ hb₀
  refine ⟨hnear, ?_, hch⟩
  exact compactArc_mono_energy (R := J.side) (by
    change J.energy q + C * (κ + h ^ (3 / 5 : ℝ)) ≤ J.energy q + e
    rw [mul_add]
    linarith only [hκC, herror]) harc

end SigmaModel.DelSampleJoin
