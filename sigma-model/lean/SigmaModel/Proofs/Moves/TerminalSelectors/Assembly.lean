module

public import SigmaModel.Proofs.Moves.TerminalSelectors.Clauses
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# CompactTerminalSelectors: from the flow tests to the computed tests of one torus

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536). The clauses of
`CompactRegularFlowTests` in the constants of `Par` (P2:L1586-1649), the smallness which the two
small numbers need (P2:L1716-1725), and the facts which the selectors use.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactTerminalSelectors

variable {R n : ℕ} [NeZero R]

/-- The strict tests at running fields and the weak tests, in the constants of `P`. -/
structure FlowFacts (P : Par) (d : Tests) (U : Config (Site R R) n → ℝ)
    (Cflow hpath m₀ : ℝ) : Prop where
  low : ∀ q : Config (Site R R) n, Ecut d.rate q ≤ 6 * d.T → ∀ e : Bond R, d.δ ≤ chord q e →
    ∀ y, y = e.1 ∨ y = e.tip →
    let good : Set (Sph n) := {z |
      flowFirst (logMoveCutoff y P.rOrd) (spinEnergy d U) q z ≤ 0 ∧
      flowSecond (logMoveCutoff y P.rOrd) (spinEnergy d U) q z ≤ -4 * P.hOrd}
    MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good
  high : ∀ q : Config (Site R R) n, Ecut d.rate q ≤ 6 * d.T → ∀ x,
    3 * d.T < weightedEnergy d.rate q x →
    ∃ y ∈ ball x P.k, P.amin ≤ squarePower q y P.l ∧ squarePower q y P.l ≤ 10 * d.T ∧
      squarePower q y (4 * P.l) ≤ P.Λ * squarePower q y P.l ∧
      let good : Set (Sph n) := {z |
        flowFirst (massMoveCutoff y P.l) (fun q => P.S * spinEnergy d U q) q z ≤ 0 ∧
        flowSecond (massMoveCutoff y P.l) (fun q => P.S * spinEnergy d U q) q z ≤
          -4 * (P.κ * squarePower q y P.l)}
      MeasurableSet good ∧ ENNReal.ofReal m₀ ≤ sphUnif n good
  weak : ∀ q ∈ chart (n := n) d.τ, ∀ (y : Site R R) (high : Bool),
    let r := if high then 2 * P.l else P.rOrd
    let η := if high then massMoveCutoff y P.l else logMoveCutoff y P.rOrd
    let H := if high then fun q => P.S * spinEnergy d U q else spinEnergy d U
    let h₀ := if high then P.κ * squarePower q y P.l else P.hOrd
    let t₀ := if high then P.tHigh else P.tOrd
    (∀ e : Bond R, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord q e ≤ d.τ / 8) →
    (high = true → P.amin / 2 ≤ squarePower q y P.l ∧ squarePower q y P.l ≤ 12 * d.T ∧
      squarePower q y (4 * P.l) ≤ 2 * P.Λ * squarePower q y P.l) →
    ∀ z : Sph n, flowFirst η H q z ≤ P.b ^ (-1 / 2 : ℝ) → flowSecond η H q z ≤ -2 * h₀ →
    ∀ Q : ℝ → Config (Site R R) n, IsProjectedPath η z q Q →
      (∀ t, 0 ≤ t → t ≤ 1 →
        spinEnergy d U (Q (t₀ * t)) - spinEnergy d U q ≤
          Cflow * P.b ^ (-1 / 2 : ℝ) * t - hpath * t ^ 2 ∧
        ∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
      spinEnergy d U (Q t₀) - spinEnergy d U q ≤ -hpath / 2 ∧
      PathRise d q (fun t => Q (t₀ * t)) ∧
      if high then decreasesCertificate d.rate (2 * r + 1) (ball y r) q (Q t₀)
      else localPowerVariation q (Q t₀) (ball y r) ≤ d.T / 8

/-- The weak tests in the form which `weak_of_good` takes. -/
theorem FlowFacts.weakTests {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
    {Cflow hpath m₀ : ℝ} (F : FlowFacts P d U Cflow hpath m₀) :
    WeakTests P n R d U Cflow hpath := by
  intro q hq y high hch hmass z h1 h2 Q hQ
  have key := F.weak q hq y high
  cases high
  · have e1 : P.eta false y = logMoveCutoff y P.rOrd := funext (P.eta_ord y)
    have e2 : (fun x => P.lam false * spinEnergy d U x) = spinEnergy d U :=
      funext fun x => one_mul _
    rw [e1, e2] at h1 h2
    rw [e1] at hQ
    exact key hch (fun h => Bool.noConfusion h) z h1 h2 Q hQ
  · have e1 : P.eta true y = massMoveCutoff y P.l := funext (P.eta_high y)
    rw [e1] at h1 h2 hQ
    exact key hch hmass z h1 h2 Q hQ

/-- The factor between the error of a chord power and the smoothing radius. -/
@[expose] def readFactor (k : ℕ) (L : ℝ) : ℝ :=
  (((2 * (4 * k) + 1) ^ 2 : ℕ) : ℝ) * (((2 * (4 * k) + 1) ^ 2 : ℕ) : ℝ) * L

theorem readFactor_nonneg (k : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ readFactor k L :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL

/-- What the small numbers `w` and `h` have to satisfy. -/
structure Small (P : Par) (d : Tests) (Bd Ez L tm : ℝ) : Prop where
  w_pos : 0 ≤ P.w
  switch : Ez * P.w ≤ d.T / 4
  move : ∀ high, (Real.exp (2 * |P.time high|) + 1) * P.w ≤ d.τ / 96
  e_amin : readFactor P.k L * P.w ≤ P.amin / 4
  e_T : readFactor P.k L * P.w ≤ d.T
  e_Λ : (3 / 2 * P.Λ + 1) * (readFactor P.k L * P.w) ≤ P.Λ * P.amin / 4
  e_κ : 3 * P.κ * (readFactor P.k L * P.w) + 2 * P.lam true * Bd * P.h ≤ P.κ * P.amin / 2
  e_κ' : 3 * P.κ * (readFactor P.k L * P.w) + P.lam true * Bd * P.h ≤ P.κ * P.amin / 2
  ord : 2 * Bd * P.h ≤ P.hOrd
  ord' : Bd * P.h ≤ P.hOrd
  inv : ∀ high, P.lam high * Bd * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2

/-- At a running field every chord is below `τ / 32`. -/
theorem chord_le_of_running {d : Tests} {q : Config (Site R R) n}
    (hq : Ecut d.rate q ≤ 6 * d.T) (hT : 0 < d.T)
    (hsmall : 1 * (8 * d.T) ^ (1 / Compact.p) < d.τ / 32) (e : Bond R) :
    chord q e ≤ d.τ / 32 := by
  have h1 := CompactMargins.chord_le_of_Ecut q d.rate hq e
  have hp : (0 : ℝ) ≤ 1 / Compact.p := by norm_num [Compact.p]
  have h2 : (6 * d.T) ^ (1 / Compact.p) ≤ (8 * d.T) ^ (1 / Compact.p) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp
  rw [one_mul] at hsmall
  linarith

theorem tested_of_flow {P : Par} {d : Tests} {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    {C CG c agr : ℝ} {s : ℕ} (S : Setup P d U Δ C CG c agr s) {Cflow hpath m₀ Bd Ez L tm : ℝ}
    (hderiv : ∀ (high : Bool) (y : Site R R) (z : Sph n) (p q : Config (Site R R) n),
      q ∈ chart d.τ → (∀ a ∈ P.readSet y, ‖(p a : Amb n) - q a‖ ≤ P.w) →
      (∀ a ∈ P.readSet y, ∀ c' ∈ P.readSet y, siteDist a c' = 1 →
        ‖(p a : Amb n) - p c'‖ ≤ d.τ / 24) →
      (∀ e : Bond R, e.1 ∈ ball y P.k ∨ e.tip ∈ ball y P.k → chord q e ≤ d.τ / 8) →
      |P.slope S.dim d Δ high y z p - flowFirst (P.eta high y) (spinEnergy d U) q z| ≤ Bd * P.h ∧
      |P.curv S.dim d Δ high y z p - flowSecond (P.eta high y) (spinEnergy d U) q z| ≤ Bd * P.h)
    (F : FlowFacts P d U Cflow hpath m₀) (Sm : Small P d Bd Ez L tm)
    (hEz : ∀ x (q q' : Config (Site R R) n), (∀ a ∈ switchSet d x, ‖(q a : Amb n) - q' a‖ ≤ P.w) →
      |ezeroPair d x q - ezeroPair d x q'| ≤ Ez * P.w)
    (hL : 0 ≤ L)
    (hlip : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2,
      |a ^ Compact.p - b ^ Compact.p| ≤ L * |a - b|)
    (hΛ : 0 < P.Λ) (hκ : 0 < P.κ) (hamin : 0 < P.amin) (hT : 0 < d.T) (hδ : 0 ≤ d.δ)
    (hchord : 1 * (8 * d.T) ^ (1 / Compact.p) < d.τ / 32) :
    Tested P S.dim d U Δ Cflow hpath m₀ := by
  have hW := F.weakTests
  have he3' := le_trans (mul_le_mul_of_nonneg_right
    (show P.Λ + 1 ≤ 3 / 2 * P.Λ + 1 by linarith)
    (mul_nonneg (readFactor_nonneg P.k hL) Sm.w_pos)) Sm.e_Λ
  refine ⟨⟨Ez * P.w, hEz, Sm.switch⟩, Sm.move, fun high y I q z hq hsup => ?_,
    fun q hq e he => ?_, fun q hq x hx => ?_⟩
  · obtain ⟨p, hpq, hg⟩ := hsup.good
    exact (weak_of_good S (B := Bd) (L := L) hderiv hW hL hlip le_rfl Sm.e_amin Sm.e_T Sm.e_Λ
      Sm.e_κ' Sm.ord' Sm.inv hΛ hκ hq hpq hg).2
  · have hqc := chord_le_of_running hq hT hchord
    obtain ⟨good, hgood⟩ : ∃ good : Set (Sph n), good = {z |
        flowFirst (logMoveCutoff e.1 P.rOrd) (spinEnergy d U) q z ≤ 0 ∧
        flowSecond (logMoveCutoff e.1 P.rOrd) (spinEnergy d U) q z ≤ -4 * P.hOrd} := ⟨_, rfl⟩
    have hm := F.low q hq e (le_trans (by linarith) he) e.1 (Or.inl rfl)
    refine ⟨good, hgood ▸ hm, fun z hz p hp => ?_⟩
    rw [hgood] at hz
    have e1 : P.eta false e.1 = logMoveCutoff e.1 P.rOrd := funext (P.eta_ord e.1)
    have e2 : (fun x => P.lam false * spinEnergy d U x) = spinEnergy d U :=
      funext fun x => one_mul _
    refine good_of_strict S (B := Bd) (L := L) hderiv hW hL hlip le_rfl Sm.e_amin Sm.e_T he3'
      Sm.e_κ Sm.ord Sm.inv hΛ hκ hamin hT (high := false) (y := e.1) (z := z) (q := q)
      hqc (fun h => Bool.noConfusion h) ?_ ?_ hp
    · rw [e1, e2]
      exact hz.1
    · rw [e1, e2]
      exact hz.2
  · have hqc := chord_le_of_running hq hT hchord
    obtain ⟨y, hy, ha1, ha2, ha3, hm⟩ := F.high q hq x hx
    refine ⟨y, hy, ?_⟩
    obtain ⟨good, hgood⟩ : ∃ good : Set (Sph n), good = {z |
        flowFirst (massMoveCutoff y P.l) (fun q => P.S * spinEnergy d U q) q z ≤ 0 ∧
        flowSecond (massMoveCutoff y P.l) (fun q => P.S * spinEnergy d U q) q z ≤
          -4 * (P.κ * squarePower q y P.l)} := ⟨_, rfl⟩
    refine ⟨good, hgood ▸ hm, fun z hz p hp => ?_⟩
    rw [hgood] at hz
    have e1 : P.eta true y = massMoveCutoff y P.l := funext (P.eta_high y)
    refine good_of_strict S (B := Bd) (L := L) hderiv hW hL hlip le_rfl Sm.e_amin Sm.e_T he3'
      Sm.e_κ Sm.ord Sm.inv hΛ hκ hamin hT (high := true) (y := y) (z := z) (q := q)
      hqc (fun _ => ⟨ha1, ha2, ha3⟩) ?_ ?_ hp
    · rw [e1]
      exact hz.1
    · rw [e1]
      exact hz.2

/-! ### The smallness -/

/-- The inverse square root of `b` dominates `K / b` for large `b`. -/
theorem div_le_rpow_half {K b h : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b) (hKb : (2 * K) ^ 2 ≤ b)
    (hh : h ≤ 1 / b) : K * h ≤ b ^ (-1 / 2 : ℝ) / 2 := by
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt b := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.mpr hb0
  have hs2 : s ^ 2 = b := hs ▸ Real.sq_sqrt hb0.le
  have h1 : b ^ (-1 / 2 : ℝ) = s⁻¹ := by
    rw [hs, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hb0.le, ← Real.sqrt_eq_rpow]
  have h2 : 2 * K ≤ s := by
    have := Real.sqrt_le_sqrt hKb
    rwa [Real.sqrt_sq (by positivity), ← hs] at this
  refine (mul_le_mul_of_nonneg_left hh hK).trans ?_
  rw [h1, ← hs2, mul_one_div, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

private theorem exists_le_eight (a b c e f g h i : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) :
    ∃ η : ℝ, 0 < η ∧ η ≤ a ∧ η ≤ b ∧ η ≤ c ∧ η ≤ e ∧ η ≤ f ∧ η ≤ g ∧ η ≤ h ∧ η ≤ i := by
  refine ⟨min a (min b (min c (min e (min f (min g (min h i)))))),
    lt_min ha (lt_min hb (lt_min hc (lt_min he (lt_min hf (lt_min hg (lt_min hh hi)))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [min_le_iff, le_refl, true_or, or_true]

private theorem small_of_le (Ke : ℝ) (hOrd κ amin Λ Sc τ T Bd Ez L tm η : ℝ)
    (hκ : 0 < κ) (hamin : 0 < amin) (hΛ : 0 < Λ) (hS : 0 < Sc) (hBd : 0 < Bd) (hEz : 0 ≤ Ez)
    (hKe0 : 0 ≤ Ke) (η2 : η ≤ τ / (96 * (Real.exp (2 * tm) + 1)))
    (η3 : η ≤ T / (4 * (Ez + 1))) (η4 : η ≤ amin / (12 * (Ke + 1))) (η5 : η ≤ T / (Ke + 1))
    (η6 : η ≤ Λ * amin / (4 * (3 / 2 * Λ + 1) * (Ke + 1)))
    (η7 : η ≤ κ * amin / (8 * Sc * Bd)) (η8 : η ≤ hOrd / (2 * Bd)) (P : Par) (d : Tests)
    (hKe : readFactor P.k L = Ke) (eO : P.hOrd = hOrd) (eκ : P.κ = κ) (ea : P.amin = amin)
    (eΛ : P.Λ = Λ) (eS : P.S = Sc) (eτ : d.τ = τ) (eT : d.T = T) (hw0 : 0 ≤ P.w)
    (hh0 : 0 ≤ P.h) (hwη : P.w ≤ η) (hhη : P.h ≤ η)
    (htime : ∀ high, 0 ≤ P.time high ∧ P.time high ≤ tm)
    (hbh : ∀ high, P.lam high * Bd * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2) :
    Small P d Bd Ez L tm := by
  have hsw : Ez * P.w ≤ d.T / 4 := by
    have h1 := hwη.trans η3
    rw [le_div_iff₀ (by positivity)] at h1
    rw [eT]
    nlinarith
  have hmove : ∀ high, (Real.exp (2 * |P.time high|) + 1) * P.w ≤ d.τ / 96 := by
    intro high
    have h1 : Real.exp (2 * |P.time high|) ≤ Real.exp (2 * tm) := by
      rw [abs_of_nonneg (htime high).1]
      exact Real.exp_le_exp.mpr (by linarith [(htime high).2])
    have h2 := hwη.trans η2
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 (le_refl (1 : ℝ))) hw0
    rw [eτ]
    nlinarith
  have ha : Ke * P.w ≤ amin / 4 := by
    have h1 := hwη.trans η4
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hTe : Ke * P.w ≤ T := by
    have h1 := hwη.trans η5
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hΛe : (3 / 2 * Λ + 1) * (Ke * P.w) ≤ Λ * amin / 4 := by
    have h1 := hwη.trans η6
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ (3 / 2 * Λ + 1) * P.w := mul_nonneg (by linarith) hw0
    nlinarith
  have hk1 : 3 * κ * (Ke * P.w) ≤ κ * amin / 4 := by
    have h1 := hwη.trans η4
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 12 * (Ke * P.w) ≤ amin := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hκ.le
    linarith
  have hk2 : 2 * Sc * Bd * P.h ≤ κ * amin / 4 := by
    have h1 := hhη.trans η7
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hk3 : 0 ≤ Sc * Bd * P.h := mul_nonneg (mul_nonneg hS.le hBd.le) hh0
  have hO : 2 * Bd * P.h ≤ hOrd := by
    have h1 := hhη.trans η8
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlam : P.lam true = Sc := eS
  have hκa : 0 ≤ κ * amin := (mul_pos hκ hamin).le
  refine ⟨hw0, hsw, hmove, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbh⟩
  · rw [hKe, ea]
    exact ha
  · rw [hKe, eT]
    exact hTe
  · rw [hKe, eΛ, ea]
    exact hΛe
  · rw [hKe, eκ, ea, hlam]
    linarith
  · rw [hKe, eκ, ea, hlam]
    linarith
  · rw [eO]
    exact hO
  · rw [eO]
    have : 0 ≤ Bd * P.h := mul_nonneg hBd.le hh0
    linarith

/-- There is one bound of `w` and `h` which gives every smallness, uniformly in `b`. -/
theorem exists_small (k : ℕ) (hOrd κ amin Λ Sc τ T Bd Ez L tm : ℝ) (hhO : 0 < hOrd)
    (hκ : 0 < κ) (hamin : 0 < amin) (hΛ : 0 < Λ) (hS : 0 < Sc) (hτ : 0 < τ) (hT : 0 < T)
    (hBd : 0 < Bd) (hEz : 0 ≤ Ez) (hL : 0 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ η ≤ τ / 192 ∧ ∀ (P : Par) (d : Tests), P.k = k → P.hOrd = hOrd →
      P.κ = κ → P.amin = amin → P.Λ = Λ → P.S = Sc → d.τ = τ → d.T = T →
      0 ≤ P.w → 0 ≤ P.h → P.w ≤ η → P.h ≤ η →
      (∀ high, 0 ≤ P.time high ∧ P.time high ≤ tm) →
      (∀ high, P.lam high * Bd * P.h ≤ P.b ^ (-1 / 2 : ℝ) / 2) → Small P d Bd Ez L tm := by
  obtain ⟨Ke, hKe⟩ : ∃ Ke : ℝ, Ke = readFactor k L := ⟨_, rfl⟩
  have hKe0 : 0 ≤ Ke := hKe ▸ readFactor_nonneg k hL
  have h1 := Real.exp_pos (2 * tm)
  obtain ⟨η, hη0, η1, η2, η3, η4, η5, η6, η7, η8⟩ := exists_le_eight (τ / 192)
    (τ / (96 * (Real.exp (2 * tm) + 1))) (T / (4 * (Ez + 1))) (amin / (12 * (Ke + 1)))
    (T / (Ke + 1)) (Λ * amin / (4 * (3 / 2 * Λ + 1) * (Ke + 1))) (κ * amin / (8 * Sc * Bd))
    (hOrd / (2 * Bd)) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨η, hη0, η1, fun P d ek eO eκ ea eΛ eS eτ eT hw0 hh0 hwη hhη htime hbh => ?_⟩
  exact small_of_le Ke hOrd κ amin Λ Sc τ T Bd Ez L tm η hκ hamin hΛ hS hBd hEz hKe0 η2 η3 η4
    η5 η6 η7 η8 P d (by rw [ek, hKe]) eO eκ ea eΛ eS eτ eT hw0 hh0 hwη hhη htime hbh

end SigmaModel.CompactTerminalSelectors
