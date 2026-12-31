module

public import SigmaModel.Proofs.Moves.FlowTests.Mass
public import SigmaModel.Proofs.Moves.FlowTests.Ordinary
public import SigmaModel.Proofs.Moves.FlowTests.Constants
public import SigmaModel.Proofs.Moves.SpinTrace.Closed.CompactSpinTrace
public import SigmaModel.Proofs.Moves.PairTrace.Power
public import SigmaModel.Proofs.Moves.Caps.MassSquare
public import SigmaModel.Statements.Moves.FlowTests
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# CompactRegularFlowTests

P2:L1586–1649, L1737: strict and weak tests of the ordinary flow and of the mass flow. The order of
the constants is: the two thresholds of the spin trace; then `T₀`, the time of the mass flow and
the Hölder bound of the second derivative, `θ`, the radius ratio of the mass squares; then `ω₀`,
which makes the squares large; then `δ₀`, which makes the penalty errors small.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set MeasureTheory

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ} [NeZero R]

/-- The smallness of the mass flow: the time, the rate, the side of the squares and the penalty
errors. -/
structure Choice (n N l : ℕ) (C a D κ tH θ amin ε : ℝ) (d : Tests) : Prop where
  two_le : 2 ≤ l
  amin_pos : 0 < amin
  large : 72 ≤ amin / 2 * √(l : ℝ)
  power : D * (√(l : ℝ))⁻¹ ≤ a * (amin / 2) / 2
  time_pos : 0 < tH
  time_eighth : tH ≤ 1 / 8
  time_tau : tH ≤ d.τ / 128
  time_holder : massConst N * √tH ≤ κ / 2
  time_mass : massConst N * tH ≤ 1 / 48
  rate_side : d.rate * l ≤ θ
  rate_le : d.rate ≤ θ
  theta_le : θ ≤ 1 / 4
  theta_log : 5 * θ ≤ Real.log (1 + κ * tH / (8 * massConst N))
  error : massError l d.ζ C * √(√(4 * d.δ)) ≤ ε
  error_mass : ε ≤ amin / 2
  error_trace : n * ε ≤ a * (amin / 2) / 4
  error_curve : ε ≤ κ * (amin / 2) / 4
  error_slope : ε ≤ κ * (amin / 2) * tH / 16

/-- The bound `b^(-1/2) ≤ 1/X` for large `b`. -/
theorem rpow_neg_half_le_inv {b X : ℝ} (hX : 0 < X) (hb : X ^ 2 ≤ b) :
    b ^ (-1 / 2 : ℝ) ≤ X⁻¹ := by
  have hb0 : 0 ≤ b := (sq_nonneg X).trans hb
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hb0, ← Real.sqrt_eq_rpow]
  exact inv_anti₀ hX ((Real.le_sqrt hX.le hb0).mpr hb)

private theorem path_bound {Δ σ u v t hpath Cflow : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (h : Δ ≤ σ * u * t - v * t ^ 2) (hu : u ≤ Cflow) (hv : hpath ≤ v) :
    Δ ≤ Cflow * σ * t - hpath * t ^ 2 := by
  have h1 : σ * u * t ≤ Cflow * σ * t := by
    rw [mul_comm Cflow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hσ) ht
  have h2 := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  linarith

private theorem end_bound {Δ σ hpath Cflow : ℝ} (hC : 0 < Cflow)
    (h : Δ ≤ Cflow * σ * 1 - hpath * 1 ^ 2) (hσ : σ ≤ hpath / (2 * Cflow)) :
    Δ ≤ -hpath / 2 := by
  rw [le_div_iff₀ (by positivity)] at hσ
  rw [mul_one, one_pow, mul_one] at h
  linarith

/-- The weak tests of the ordinary flow give its certificates, P2:L1594, L1640. -/
private theorem weak_ordinary {y : Site R R} {r : ℕ} {U : Config (Site R R) n → ℝ} {d : Tests}
    {q : Config (Site R R) n} {Q : ℝ → Config (Site R R) n} {t₀ h₀ σ F hpath Cflow : ℝ}
    (hT : 0 < d.T) (hr : 0 ≤ d.rate) (hσ : 0 ≤ σ) (hC : 0 < Cflow) (htC : t₀ ≤ Cflow)
    (ht₀ : 0 ≤ t₀) (hp : hpath ≤ h₀ / 2 * t₀ ^ 2) (hσC : σ ≤ hpath / (2 * Cflow))
    (hF : F ≤ σ)
    (h : ∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤
        F * (t₀ * t) - h₀ / 2 * (t₀ * t) ^ 2 ∧
      (∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
      ∑ e : Bond R, |chord (Q (t₀ * t)) e ^ p - chord q e ^ p| ≤ d.T / 8)
    (hstill : ∀ x ∉ ball y r, Q t₀ x = q x) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤ Cflow * σ * t - hpath * t ^ 2 ∧
      ∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
    spinEnergy d U (Q t₀) - spinEnergy d U q ≤ -hpath / 2 ∧
    PathRise d q (fun t => Q (t₀ * t)) ∧
    localPowerVariation q (Q t₀) (ball y r) ≤ d.T / 8 := by
  have path : ∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤ Cflow * σ * t - hpath * t ^ 2 ∧
      ∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64 := by
    intro t ht ht1
    obtain ⟨h1, h2, -⟩ := h t ht ht1
    refine ⟨path_bound (u := t₀) (v := h₀ / 2 * t₀ ^ 2) hσ ht ?_ htC hp, h2⟩
    have := mul_le_mul_of_nonneg_right hF (mul_nonneg ht₀ ht)
    linarith
  refine ⟨path, ?_, fun t ht ht1 x => ?_, ?_⟩
  · have h1 := (path 1 zero_le_one le_rfl).1
    rw [show Q (t₀ * 1) = Q t₀ by rw [mul_one]] at h1
    exact end_bound hC h1 hσC
  · have h3 := (h t ht ht1).2.2
    have h4 := energy_rise hr q (Q (t₀ * t)) x
    change weightedEnergy d.rate (Q (t₀ * t)) x ≤ _
    linarith
  · have h1 := (h 1 zero_le_one le_rfl).2.2
    rw [show Q (t₀ * 1) = Q t₀ by rw [mul_one]] at h1
    rwa [variation_eq hstill]

variable {C c : ℝ} {N l : ℕ} {a D κ tH θ amin ε : ℝ} {d : Tests}
  {U : Config (Site R R) n → ℝ} {q : Config (Site R R) n} {y : Site R R}

/-- The weak tests of the mass flow give its certificates, P2:L1638–1648. -/
private theorem weak_mass (ch : Choice n N l C a D κ tH θ amin ε d)
    (h : MassData C c N l d U q y) (hA : amin / 2 ≤ squarePower q y l)
    (hA12 : squarePower q y l ≤ 12 * d.T) (hC : 0 ≤ C) (hc : 0 ≤ c) (hτ : 0 < d.τ)
    (hζ : 0 < d.ζ) (hδ : 0 < d.δ) (hr : 0 ≤ d.rate) (hκ : 0 < κ)
    {σ hpath Cflow : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ κ * (amin / 2) * tH / 16)
    (hσC : σ ≤ hpath / (2 * Cflow)) (hCf : 0 < Cflow) (htC : tH / energyScale d ≤ Cflow)
    (hp : hpath ≤ κ * squarePower q y l * tH ^ 2 / (2 * energyScale d)) (z : Sph n)
    (hfirst : flowFirst (massMoveCutoff y l)
      (fun v => energyScale d * spinEnergy d U v) q z ≤ σ)
    (hsecond : flowSecond (massMoveCutoff y l)
      (fun v => energyScale d * spinEnergy d U v) q z ≤ -2 * (κ * squarePower q y l))
    {Q : ℝ → Config (Site R R) n} (hQ : IsProjectedPath (massMoveCutoff y l) z q Q) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q (tH * t)) - spinEnergy d U q ≤ Cflow * σ * t - hpath * t ^ 2 ∧
      ∀ x, ‖(Q (tH * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
    spinEnergy d U (Q tH) - spinEnergy d U q ≤ -hpath / 2 ∧
    PathRise d q (fun t => Q (tH * t)) ∧
    decreasesCertificate d.rate (2 * (2 * l) + 1) (ball y (2 * l)) q (Q tH) := by
  have hS : 0 < energyScale d := div_pos (penScale_pos _ _ hδ) hζ
  have hA0 : 0 < squarePower q y l := h.square.mass_pos
  have ht := ch.time_pos
  have hεA : ε ≤ κ * squarePower q y l / 4 :=
    ch.error_curve.trans (by
      have := mul_le_mul_of_nonneg_left hA hκ.le
      linarith)
  obtain ⟨hpath', hend, hstill⟩ := mass_weak hC hc hτ hζ hδ h hκ ht ch.time_eighth
    ch.time_tau ch.time_holder ch.error hεA z hfirst hsecond hQ
  have path : ∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q (tH * t)) - spinEnergy d U q ≤ Cflow * σ * t - hpath * t ^ 2 ∧
      ∀ x, ‖(Q (tH * t) x : Amb n) - q x‖ ≤ d.τ / 64 := by
    intro t ht0 ht1
    obtain ⟨h1, h2, -⟩ := hpath' t ht0 ht1
    refine ⟨path_bound (u := tH / energyScale d)
      (v := κ * squarePower q y l * tH ^ 2 / (2 * energyScale d)) hσ0 ht0 ?_ htC hp, h2⟩
    rw [show σ * (tH / energyScale d) * t -
        κ * squarePower q y l * tH ^ 2 / (2 * energyScale d) * t ^ 2 =
        (σ * (tH * t) - κ * squarePower q y l / 2 * (tH * t) ^ 2) / energyScale d by ring,
      le_div_iff₀ hS]
    linarith
  refine ⟨path, ?_, fun t ht0 ht1 x => ?_, ?_⟩
  · have h1 := (path 1 zero_le_one le_rfl).1
    rw [show Q (tH * 1) = Q tH by rw [mul_one]] at h1
    exact end_bound hCf h1 hσC
  · have h3 := (hpath' t ht0 ht1).2.2
    have h4 := energy_rise hr q (Q (tH * t)) x
    have h5 : massConst N * squarePower q y l * (tH * t) ≤ d.T / 4 := by
      have h6 : massConst N * squarePower q y l * (tH * t) ≤
          massConst N * squarePower q y l * tH :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le ht1)
          (mul_nonneg (massConst_pos N).le hA0.le)
      have h7 := mul_le_mul_of_nonneg_right ch.time_mass hA0.le
      linarith
    change weightedEnergy d.rate (Q (tH * t)) x ≤ _
    linarith
  · have hvar := (hpath' 1 zero_le_one le_rfl).2.2
    rw [show Q (tH * 1) = Q tH by rw [mul_one], mul_one] at hvar
    unfold decreasesCertificate
    rw [change_eq hstill, variation_eq hstill]
    have hexp : Real.exp (d.rate * ((2 * (2 * l) + 1 : ℕ) : ℝ)) - 1 ≤
        κ * tH / (8 * massConst N) := by
      have h1 : d.rate * ((2 * (2 * l) + 1 : ℕ) : ℝ) ≤
          Real.log (1 + κ * tH / (8 * massConst N)) := by
        refine le_trans ?_ ch.theta_log
        push_cast
        linarith [ch.rate_side, ch.rate_le]
      have h2 : 0 < 1 + κ * tH / (8 * massConst N) := by
        have := massConst_pos N
        positivity
      have h3 := (Real.le_log_iff_exp_le h2).mp h1
      linarith
    have hexp0 : 0 ≤ Real.exp (d.rate * ((2 * (2 * l) + 1 : ℕ) : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr (Nat.cast_nonneg _)))
    have hprod := mul_le_mul hexp hvar (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hexp0.trans hexp)
    have e : κ * tH / (8 * massConst N) * (massConst N * squarePower q y l * tH) =
        κ * squarePower q y l * tH ^ 2 / 8 := by
      have := (massConst_pos N).ne'
      field_simp
    have hAt := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hκ.le) ht.le) ht.le
    have hσt := mul_le_mul_of_nonneg_right hσ ht.le
    have hεt := mul_le_mul_of_nonneg_right ch.error_slope ht.le
    linarith

/-- The strict tests of the mass flow at a running field, P2:L1606–1616, L1636. -/
private theorem strict_mass (hn : 4 ≤ n) (ch : Choice n N l C a D κ tH θ amin ε d)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 < a) (hpow : PowerBound n N a D)
    (hκ : κ = a / (20 * n)) (hd : d.Valid) {m m₀ : ℝ} (hm : m₀ ≤ m)
    (hcap : ∀ (X : Type) [Fintype X] (B : Config X n → ℝ) (η : X → ℝ) (q : Config X n)
      (w : ℝ), 0 < w → ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n)) →
      (∀ z : Sph n, |flowSecond η B q z| ≤ (massConst N + 1) * w) →
      flowTrace η B q ≤ -5 * n * (κ * w) →
      let good : Set (Sph n) := {z |
        flowFirst η B q z ≤ 0 ∧ flowSecond η B q z ≤ -4 * (κ * w)}
      MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good)
    (hU : IsRegularEnergy d.τ C c U) {K k : ℕ} (hK : 1 ≤ K) (hk : (K + 1) * (l + 1) ≤ k)
    (hR : 100 * (k + 1) ≤ R) (hq : ∀ e : Bond R, chord q e < d.τ / 32) (hτ : 0 < d.τ)
    (x : Site R R) (hE : Ecut d.rate q ≤ 6 * d.T) (hr : 0 ≤ d.rate)
    (hsq : ∃ y ∈ ball x (K * l), amin ≤ squarePower q y l ∧
      squarePower q y (4 * l) ≤ 2 * N * squarePower q y l) :
    let G := fun v => energyScale d * spinEnergy d U v
    ∃ y ∈ ball x k, amin ≤ squarePower q y l ∧ squarePower q y l ≤ 10 * d.T ∧
      squarePower q y (4 * l) ≤ 2 * N * squarePower q y l ∧
      let good : Set (Sph n) := {z |
        flowFirst (massMoveCutoff y l) G q z ≤ 0 ∧
        flowSecond (massMoveCutoff y l) G q z ≤ -4 * (κ * squarePower q y l)}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good := by
  intro G
  obtain ⟨y, hy, hlow, h4⟩ := hsq
  have hKl : K * l ≤ k := (Nat.mul_le_mul (by omega) (by omega)).trans hk
  have hlk : l + 1 ≤ k := (Nat.le_mul_of_pos_left _ (by omega)).trans hk
  have hyk : y ∈ ball x k := by
    rw [JoinCutoff.mem_ball_iff] at hy ⊢
    exact hy.trans hKl
  have hA0 : 0 < squarePower q y l := ch.amin_pos.trans_le hlow
  have hA : amin / 2 ≤ squarePower q y l := by linarith [ch.amin_pos]
  have h10 : squarePower q y l ≤ 10 * d.T := by
    have h1 := square_le_energy hr q y l
    have h2 := (energy_le_cut d.rate q y).trans hE
    have h3 : Real.exp (d.rate * (2 * l)) ≤ 5 / 3 := by
      have hh : Real.exp (d.rate * (2 * l)) ≤ Real.exp (1 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        linarith [ch.rate_side, ch.theta_le]
      have hs : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have := Real.exp_one_lt_d9
      have : Real.exp (1 / 2) ≤ 5 / 3 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact hh.trans this
    have h0 : 0 ≤ weightedEnergy d.rate q y :=
      Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (chord_nonneg' q e) _)
    have h5 := mul_le_mul h3 h2 h0 (by norm_num : (0 : ℝ) ≤ 5 / 3)
    linarith
  refine ⟨y, hyk, hlow, h10, h4, ?_⟩
  have hmass : MassData C c N l d U q y := by
    refine ⟨⟨ch.two_le, by omega, ?_, hA0, ?_⟩, hU, fun e => ?_, fun e _ => ?_⟩
    · refine h4.trans (mul_le_mul_of_nonneg_right ?_ hA0.le)
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    · exact ch.large.trans (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
    · exact (hq e).trans (by linarith)
    · exact (hq e).le.trans (by linarith)
  have haA := mul_le_mul_of_nonneg_left hA ha.le
  have hgood := mass_strict hn hC hc ha hpow hκ hd hcap hmass ch.error
    (ch.error_mass.trans hA) (ch.error_trace.trans (by linarith))
    (ch.power.trans (by linarith))
  exact ⟨hgood.1, (ENNReal.ofReal_le_ofReal hm).trans hgood.2⟩

/-- The three tests, once all constants are chosen and the two flows are bounded. -/
private theorem all_tests (hn : 4 ≤ n) (ch : Choice n N l C a D κ tH θ amin ε d)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 < a) (hpow : PowerBound n N a D)
    (hκ : κ = a / (20 * n)) (hκ0 : 0 < κ) (hd : d.Valid) (hτ : 0 < d.τ) (hτ1 : d.τ < 1)
    (hζ : 0 < d.ζ) (hδ : 0 < d.δ) (hT : 0 < d.T) (hω : 0 ≤ d.rate)
    (hTτ : d.T ≤ (d.τ / 32) ^ 3 / 12)
    {r K : ℕ} {tO hO mO mH hpath Cflow σ : ℝ} (hK : 1 ≤ K)
    (hR : 100 * ((K + 1) * (l + 1) + r + 1) ≤ R) (hU : IsRegularEnergy d.τ C c U)
    (hfound : ∀ (q : Config (Site R R) n) (x : Site R R), Ecut d.rate q ≤ 6 * d.T →
      3 * d.T < weightedEnergy d.rate q x → ∃ y ∈ ball x (K * l),
        amin ≤ squarePower q y l ∧ squarePower q y (4 * l) ≤ 2 * N * squarePower q y l)
    (hstrict : ∀ q : Config (Site R R) n, q ∈ chart (d.τ / 8) → ∀ e : Bond R,
      d.δ ≤ chord q e → ∀ y, y = e.1 ∨ y = e.tip →
      let good : Set (Sph n) := {z |
        flowFirst (logMoveCutoff y r) (spinEnergy d U) q z ≤ 0 ∧
        flowSecond (logMoveCutoff y r) (spinEnergy d U) q z ≤ -4 * hO}
      MeasurableSet good ∧ ENNReal.ofReal mO ≤ sphUnif n good)
    (hweak : ∀ q ∈ chart (n := n) d.τ, ∀ y : Site R R,
      (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord q e ≤ d.τ / 8) →
      ∀ z : Sph n, flowSecond (logMoveCutoff y r) (spinEnergy d U) q z ≤ -2 * hO →
      ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath (logMoveCutoff y r) z q Q →
        (∀ t, 0 ≤ t → t ≤ 1 →
          spinEnergy d U (Q (tO * t)) - spinEnergy d U q ≤
            flowFirst (logMoveCutoff y r) (spinEnergy d U) q z * (tO * t) -
              hO / 2 * (tO * t) ^ 2 ∧
          (∀ x, ‖(Q (tO * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
          ∑ e : Bond R, |chord (Q (tO * t)) e ^ p - chord q e ^ p| ≤ d.T / 8) ∧
        ∀ x ∉ ball y r, Q tO x = q x)
    (hcap : ∀ (X : Type) [Fintype X] (B : Config X n → ℝ) (η : X → ℝ) (q : Config X n)
      (w : ℝ), 0 < w → ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n)) →
      (∀ z : Sph n, |flowSecond η B q z| ≤ (massConst N + 1) * w) →
      flowTrace η B q ≤ -5 * n * (κ * w) →
      let good : Set (Sph n) := {z |
        flowFirst η B q z ≤ 0 ∧ flowSecond η B q z ≤ -4 * (κ * w)}
      MeasurableSet good ∧ ENNReal.ofReal mH ≤ sphUnif n good)
    (htO : 0 < tO) (hhO : 0 < hO) (hp1 : hpath ≤ hO * tO ^ 2 / 4)
    (hp2 : hpath ≤ κ * amin * tH ^ 2 / (8 * energyScale d))
    (hC1 : tO ≤ Cflow) (hC2 : tH / energyScale d ≤ Cflow) (hCf : 0 < Cflow)
    (hσ0 : 0 ≤ σ) (hσC : σ ≤ hpath / (2 * Cflow)) (hσ : σ ≤ κ * (amin / 2) * tH / 16) :
    let G := fun q => energyScale d * spinEnergy d U q
    (∀ q : Config (Site R R) n, Ecut d.rate q ≤ 6 * d.T → ∀ e : Bond R, d.δ ≤ chord q e →
      ∀ y, y = e.1 ∨ y = e.tip →
      let good : Set (Sph n) := {z |
        flowFirst (logMoveCutoff y r) (spinEnergy d U) q z ≤ 0 ∧
        flowSecond (logMoveCutoff y r) (spinEnergy d U) q z ≤ -4 * hO}
      MeasurableSet good ∧ ENNReal.ofReal (min mO mH) ≤ sphUnif n good) ∧
    (∀ q : Config (Site R R) n, Ecut d.rate q ≤ 6 * d.T → ∀ x,
      3 * d.T < weightedEnergy d.rate q x →
      ∃ y ∈ ball x ((K + 1) * (l + 1) + r), amin ≤ squarePower q y l ∧
        squarePower q y l ≤ 10 * d.T ∧
        squarePower q y (4 * l) ≤ 2 * N * squarePower q y l ∧
        let good : Set (Sph n) := {z |
          flowFirst (massMoveCutoff y l) G q z ≤ 0 ∧
          flowSecond (massMoveCutoff y l) G q z ≤ -4 * (κ * squarePower q y l)}
        MeasurableSet good ∧ ENNReal.ofReal (min mO mH) ≤ sphUnif n good) ∧
    ∀ q ∈ chart (n := n) d.τ, ∀ (y : Site R R) (high : Bool),
      let r' := if high then 2 * l else r
      let η := if high then massMoveCutoff y l else logMoveCutoff y r
      let H := if high then G else spinEnergy d U
      let h₀ := if high then κ * squarePower q y l else hO
      let t₀ := if high then tH else tO
      (∀ e : Bond R, e.1 ∈ ball y r' ∨ e.tip ∈ ball y r' → chord q e ≤ d.τ / 8) →
      (high = true → amin / 2 ≤ squarePower q y l ∧ squarePower q y l ≤ 12 * d.T ∧
        squarePower q y (4 * l) ≤ 2 * (2 * N) * squarePower q y l) →
      ∀ z : Sph n, flowFirst η H q z ≤ σ → flowSecond η H q z ≤ -2 * h₀ →
      ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath η z q Q →
        (∀ t, 0 ≤ t → t ≤ 1 →
          spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤ Cflow * σ * t - hpath * t ^ 2 ∧
          ∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
        spinEnergy d U (Q t₀) - spinEnergy d U q ≤ -hpath / 2 ∧
        PathRise d q (fun t => Q (t₀ * t)) ∧
        if high then decreasesCertificate d.rate (2 * r' + 1) (ball y r') q (Q t₀)
        else localPowerVariation q (Q t₀) (ball y r') ≤ d.T / 8 := by
  intro G
  have small (q : Config (Site R R) n) (hq : Ecut d.rate q ≤ 6 * d.T) (e : Bond R) :
      chord q e < d.τ / 32 := by
    have h32 : 0 < d.τ / 32 := by positivity
    refine chord_lt_of_cut h32 (by linarith) ?_ hq e
    have : 0 < (d.τ / 32) ^ 3 := by positivity
    linarith
  refine ⟨fun q hq e he y hy => ?_, fun q hq x hx => ?_, fun q hq y high => ?_⟩
  · have h8 : q ∈ chart (d.τ / 8) := fun e => (small q hq e).trans (by linarith)
    have h := hstrict q h8 e he y hy
    exact ⟨h.1, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans h.2⟩
  · exact strict_mass hn ch hC hc ha hpow hκ hd (min_le_right _ _) hcap hU hK
      (Nat.le_add_right _ _) hR (small q hq) hτ x hq hω (hfound q x hq hx)
  cases high
  · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, forall_const]
    intro htouch z hfirst hsecond Q hQ
    have h := hweak q hq y htouch z hsecond Q hQ
    refine weak_ordinary hT hω hσ0 hCf hC1 htO.le ?_ hσC hfirst h.1 h.2
    have : 0 ≤ hO * tO ^ 2 := by positivity
    linarith
  · simp only [↓reduceIte, forall_const]
    intro htouch hhigh z hfirst hsecond Q hQ
    obtain ⟨hA, hA12, h4⟩ := hhigh
    have hamin := ch.amin_pos
    have hA0 : 0 < squarePower q y l := lt_of_lt_of_le (by positivity) hA
    have hl : 100 * l ≤ R := by
      have : l + 1 ≤ (K + 1) * (l + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hmass : MassData C c N l d U q y := by
      refine ⟨⟨ch.two_le, hl, h4.trans_eq (by ring), hA0, ?_⟩, hU, hq, htouch⟩
      exact ch.large.trans (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
    refine weak_mass ch hmass hA hA12 hC hc hτ hζ hδ hω hκ0 hσ0 hσ hσC hCf hC2 ?_ z
      hfirst hsecond hQ
    have hS : 0 < energyScale d := div_pos (penScale_pos _ _ hδ) hζ
    have ht := ch.time_pos
    have h3 := mul_le_mul_of_nonneg_left hA
      (by positivity : 0 ≤ κ * tH ^ 2 / (2 * energyScale d))
    have h5 : 0 ≤ κ * amin * tH ^ 2 / energyScale d := by positivity
    refine hp2.trans ?_
    linear_combination h3 + h5 / 8

end SigmaModel.CompactRegularFlowTests

namespace SigmaModel

open CompactRegularFlowTests

/-- Strict and weak tests of the ordinary flow and of the mass flow, P2:L1586–1649, L1737. -/
theorem CompactRegularFlowTests.proof : CompactRegularFlowTests.Stmt := by
  intro n hn C c cstar Cstar csp hC hc hcstar hCstar hcsp π
  obtain ⟨ζ₀, τ₀, aS, hζ₀, hζ₀1, hτ₀, hτ₀1, haS, hspin⟩ :=
    CompactSpinTrace.proof n hn C c cstar Cstar csp hC hc hcstar hCstar hcsp π
  obtain ⟨am, ham, N, hN, hsquare⟩ := CompactMassSquare.proof
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨a, D, ha, hD, hpow⟩ := CompactPowerTrace.proof n hn (4 * (N : ℝ)) (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC₁ : 0 < massConst N := massConst_pos N
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = a / (20 * n) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨ζ₀, τ₀, hζ₀, hζ₀1, hτ₀, hτ₀1, fun ζ τ hζ hζle hτ hτle => ?_⟩
  refine ⟨(τ / 32) ^ 3 / 12, by positivity, fun T hT hTle => ?_⟩
  obtain ⟨tH, θ, htH0, ht8, htτ, htκ, ht48, hθ0, hθ4, hθlog⟩ := time_choice hκ0 hC₁ hτ
  obtain ⟨K, hK, hsq⟩ := hsquare θ hθ0 (hθ4.trans (by norm_num))
  obtain ⟨amin, hamin⟩ : ∃ A : ℝ, A = am * θ ^ 2 * T := ⟨_, rfl⟩
  have hamin0 : 0 < amin := by rw [hamin]; positivity
  obtain ⟨ω₀, hω₀, hω₀1, hrate⟩ := rate_choice hθ0 (half_pos hamin0) ha hD
  refine ⟨ω₀, hω₀, hω₀1, fun ω hω hωle => ?_⟩
  obtain ⟨hl2, hωl, hωθ, hlarge, hpower⟩ := hrate ω hω hωle
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊θ / ω⌋₊ := ⟨_, rfl⟩
  rw [← hl] at hl2 hωl hlarge hpower
  have hE0 : 0 < massError l ζ C := by
    unfold massError jetBound
    positivity
  obtain ⟨ε, δ₀, hδ₀, herr1, herr2, herr3, herr4, herr⟩ :=
    error_choice hE0 (half_pos hamin0) ha hκ0 htH0 hn0
  refine ⟨δ₀, hδ₀, fun d hd hπ hζd hτd hTd hωd hδle => ?_⟩
  subst π ζ τ T ω
  have hd' := hd
  obtain ⟨-, -, -, -, -, hτ1, -, -, -, -, -, -, -, hδ, -⟩ := hd'
  have ch : Choice n N l C a D κ tH θ amin ε d :=
    ⟨hl2, hamin0, hlarge, hpower, htH0, ht8, htτ, htκ, ht48, hωl, hωθ, hθ4, hθlog,
      herr d.δ hδ hδle, herr1, herr2, herr3, herr4⟩
  -- the ordinary flow and the caps of the mass flow
  obtain ⟨DS, hDS, htrace⟩ := hspin d hd rfl hζle hτle
  obtain ⟨r, tO, hO, mO, hr2, htO, -, hhO, hmO, hord⟩ :=
    ordinary_tests (cstar := cstar) (Cstar := Cstar) (csp := csp) hn hC hc d hd haS hDS htrace
  obtain ⟨mH, hmH, hcap⟩ := flow_caps n (by omega) (massConst N + 1) κ (by positivity) hκ0
  have hS : 0 < energyScale d := div_pos (penScale_pos _ _ hδ) hζ
  obtain ⟨hpath, hhp⟩ : ∃ h : ℝ,
      h = min (hO * tO ^ 2 / 4) (κ * amin * tH ^ 2 / (8 * energyScale d)) := ⟨_, rfl⟩
  have hhp0 : 0 < hpath := by
    rw [hhp]; exact lt_min (by positivity) (by positivity)
  obtain ⟨Cflow, hCf⟩ : ∃ X : ℝ, X = max tO (tH / energyScale d) := ⟨_, rfl⟩
  have hCf0 : 0 < Cflow := by rw [hCf]; exact lt_max_of_lt_left htO
  obtain ⟨b₀, hb₀⟩ : ∃ X : ℝ, X = max 1 (max ((2 * Cflow / hpath) ^ 2)
    ((16 / (κ * (amin / 2) * tH)) ^ 2)) := ⟨_, rfl⟩
  have h2l : 2 * (l + 1) ≤ (K + 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨(K + 1) * (l + 1) + r, r, l, tO, tH, hO, κ, amin, 2 * N, energyScale d, hpath,
    Cflow, min mO mH, b₀, hr2, by omega, Nat.le_add_left _ _, by omega, htO, htH0, hhO, hκ0,
    hamin0, by positivity, hS, hhp0, hCf0, lt_min hmO hmH,
    by rw [hb₀]; exact le_max_left _ _, ?_⟩
  intro R _ hR U M hU hM hquad b hb
  obtain ⟨hstrict, hweak⟩ := hord R (by omega) U M hU hM hquad
  have hfound (q : Config (Site R R) n) (x : Site R R) (hq : Ecut d.rate q ≤ 6 * d.T)
      (hx : 3 * d.T < weightedEnergy d.rate q x) :
      ∃ y ∈ ball x (K * l), amin ≤ squarePower q y l ∧
        squarePower q y (4 * l) ≤ 2 * N * squarePower q y l := by
    have hsq' := hsq d.rate hω
    dsimp only at hsq'
    rw [← hl] at hsq'
    have hRl : 100 * (K + 1) * (l + 1) ≤ R := by
      rw [mul_assoc]; omega
    rw [hamin]
    exact hsq' hl2 d.T hT n R (by omega) hRl q x hx hq
  have hb1 : (2 * Cflow / hpath) ^ 2 ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hb₀ ▸ hb))
  have hb2 : (16 / (κ * (amin / 2) * tH)) ^ 2 ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hb₀ ▸ hb))
  refine all_tests hn ch hC.le hc.le ha hpow hκ hκ0 hd hτ hτ1 hζ hδ hT hω.le hTle
    hK hR hU hfound hstrict hweak hcap htO hhO (by rw [hhp]; exact min_le_left _ _)
    (by rw [hhp]; exact min_le_right _ _) (by rw [hCf]; exact le_max_left _ _)
    (by rw [hCf]; exact le_max_right _ _) hCf0
    (Real.rpow_nonneg ((sq_nonneg _).trans hb1) _)
    ((rpow_neg_half_le_inv (by positivity) hb1).trans_eq (inv_div _ _))
    ((rpow_neg_half_le_inv (by positivity) hb2).trans_eq (inv_div _ _))

end SigmaModel
