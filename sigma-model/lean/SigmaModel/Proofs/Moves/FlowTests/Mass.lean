module

public import SigmaModel.Proofs.Moves.FlowTests.MassPath
public import SigmaModel.Proofs.Moves.FlowTests.Forms
public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity
public import SigmaModel.Statements.Moves.Trace

/-!
# The tests of the mass flow (CompactRegularFlowTests)

P2:L1618–1642. The strict tests of the scaled energy at a field with a good mass square, and the
path estimates from the weak tests.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set MeasureTheory

namespace SigmaModel.CompactRegularFlowTests

variable {n R : ℕ} [NeZero R]

/-- A square of side `l` whose mass controls the errors of the mass flow. -/
structure MassSquare (N l : ℕ) (q : Config (Site R R) n) (y : Site R R) : Prop where
  two_le : 2 ≤ l
  side : 100 * l ≤ R
  ratio : squarePower q y (4 * l) ≤ 4 * N * squarePower q y l
  mass_pos : 0 < squarePower q y l
  large : 72 ≤ squarePower q y l * √(l : ℝ)

/-- The conclusion of the power trace, P2:L1620, for one ratio. -/
@[expose] def PowerBound (n N : ℕ) (a D : ℝ) : Prop :=
  ∀ (R l : ℕ) [NeZero R], 2 ≤ l → 100 * l ≤ R →
  ∀ (y : Site R R) (q : Config (Site R R) n),
    squarePower q y (4 * l) ≤ 4 * N * squarePower q y l →
  ∀ η : Site R R → ℝ, (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x ∈ ball y l, η x = 1) →
    (∀ x ∉ ball y (2 * l), η x = 0) → (∀ e : Bond R, |η e.1 - η e.tip| ≤ 2 / (l : ℝ)) →
    let P := fun q : Config (Site R R) n => ∑ e : Bond R, chord q e ^ p
    flowTrace η P q ≤ -a * squarePower q y l + D * (l : ℝ) ^ (2 - p)

/-- The mass flow of one square, for one field, with the energies it reads. -/
structure MassData (C c : ℝ) (N l : ℕ) (d : Tests) (U : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (y : Site R R) : Prop where
  square : MassSquare N l q y
  regular : IsRegularEnergy d.τ C c U
  chart : q ∈ chart d.τ
  touched : ∀ e : Bond R, e.1 ∈ ball y (2 * l) ∨ e.tip ∈ ball y (2 * l) →
    chord q e ≤ d.τ / 8

variable {C c : ℝ} {N l : ℕ} {d : Tests} {U : Config (Site R R) n → ℝ}
  {q : Config (Site R R) n} {y : Site R R}

/-- Derivatives of the scaled energy and of the powers along one direction. -/
theorem mass_twin (hC : 0 ≤ C) (hc : 0 ≤ c) (hτ : 0 < d.τ) (hζ : 0 < d.ζ) (hδ : 0 < d.δ)
    (h : MassData C c N l d U q y) (z : Sph n) {ε : ℝ}
    (hε : massError l d.ζ C * √(√(4 * d.δ)) ≤ ε) :
    let η := massMoveCutoff y l
    let G := fun v => energyScale d * spinEnergy d U v
    ∃ g1 g2 : ℝ → ℝ,
      (∀ t ∈ times d.τ, HasDerivAt (fun t => G (flowConfig η z q t)) (g1 t) t ∧
        HasDerivAt g1 (g2 t) t ∧ |g1 t - pathP1 η z q t| ≤ ε ∧
        |g2 t - pathP2 η z q t| ≤ ε) ∧
      flowFirst η G q z = g1 0 ∧ flowSecond η G q z = g2 0 := by
  intro η G
  obtain ⟨g1, g2, hg⟩ := mass_path z q hC hc d hτ hζ hδ h.regular
    (l := l) (by have := h.square.two_le; omega) h.square.side y h.chart h.touched
  have h0 : (0 : ℝ) ∈ times d.τ := ⟨by linarith, by linarith⟩
  refine ⟨g1, g2, fun t ht => ?_, ?_⟩
  · obtain ⟨a, b, e1, e2⟩ := hg t ht
    exact ⟨a, b, e1.trans hε, e2.trans hε⟩
  · exact flow_first_second (B := G) isOpen_Ioo h0 (fun t ht => (hg t ht).1)
      (fun t ht => (hg t ht).2.1)

private theorem mass_size_le (h : MassSquare N l q y) :
    bondConst * totalSize (massMoveCutoff y l) q ≤ massConst N * squarePower q y l := by
  have hs := mass_size h.two_le h.side y q h.ratio h.large
  rw [massConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs bondConst_pos.le

/-- The strict tests, P2:L1636: a set of directions of positive area. -/
theorem mass_strict (hn : 4 ≤ n) (hC : 0 ≤ C) (hc : 0 ≤ c) {a D κ m : ℝ} (ha : 0 < a)
    (hpow : PowerBound n N a D) (hκ : κ = a / (20 * n)) (hd : d.Valid)
    (hcap : ∀ (X : Type) [Fintype X] (B : Config X n → ℝ) (η : X → ℝ) (q : Config X n)
      (w : ℝ), 0 < w → ContDiffAt ℝ 2 (normalizedExtension B) (fun x => (q x : Amb n)) →
      (∀ z : Sph n, |flowSecond η B q z| ≤ (massConst N + 1) * w) →
      flowTrace η B q ≤ -5 * n * (κ * w) →
      let good : Set (Sph n) := {z |
        flowFirst η B q z ≤ 0 ∧ flowSecond η B q z ≤ -4 * (κ * w)}
      MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good)
    (h : MassData C c N l d U q y) {ε : ℝ} (hε : massError l d.ζ C * √(√(4 * d.δ)) ≤ ε)
    (hεA : ε ≤ squarePower q y l) (hεn : n * ε ≤ a * squarePower q y l / 4)
    (hD : D * (√(l : ℝ))⁻¹ ≤ a * squarePower q y l / 2) :
    let G := fun v => energyScale d * spinEnergy d U v
    let good : Set (Sph n) := {z |
      flowFirst (massMoveCutoff y l) G q z ≤ 0 ∧
      flowSecond (massMoveCutoff y l) G q z ≤ -4 * (κ * squarePower q y l)}
    MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good := by
  intro G
  set η := massMoveCutoff y l with hηd
  set A := squarePower q y l with hA
  have hd' := hd
  obtain ⟨-, -, hζ, -, hτ, -, -, -, -, -, -, -, -, hδ, -⟩ := hd'
  have hA0 : 0 < A := h.square.mass_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : (0 : ℝ) ∈ times d.τ := ⟨by linarith, by linarith⟩
  have h08 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := by constructor <;> norm_num
  have hη : ∀ x, η x ∈ Icc (0 : ℝ) 1 := mass_bounds y l
  -- the second derivatives in one direction
  have second (z : Sph n) : |flowSecond η G q z - pathP2 η z q 0| ≤ ε ∧
      flowSecond η (powerSum) q z = pathP2 η z q 0 := by
    obtain ⟨g1, g2, hg, -, h2⟩ := mass_twin hC hc hτ hζ hδ h z hε
    refine ⟨?_, ?_⟩
    · rw [h2]
      exact (hg 0 h0).2.2.2
    · exact (flow_first_second (B := powerSum) isOpen_univ (mem_univ 0)
        (fun t _ => pathP_deriv η z q t) (fun t _ => pathP1_deriv η z q t)).2
  have hsm : ContDiffAt ℝ 2 (normalizedExtension G) (fun x => (q x : Amb n)) := by
    obtain ⟨CV, -, hV⟩ := CompactPenaltyRegularity.proof n (by omega) d hd 1 one_pos
    have hR3 : 3 ≤ R := by
      have := h.square.side
      have := h.square.two_le
      omega
    exact smooth_sum (smooth_energy h.regular h.chart)
      (smooth_energy (hV R hR3).1 h.chart) (energyScale d)
  have hb (z : Sph n) : |flowSecond η G q z| ≤ (massConst N + 1) * A := by
    have h1 := (path_bounds η z q hη h08).1
    have h2 := mass_size_le h.square
    have h3 := (second z).1
    have h4 := abs_sub_abs_le_abs_sub (flowSecond η G q z) (pathP2 η z q 0)
    linarith
  have htr : flowTrace η G q ≤ -5 * n * (κ * A) := by
    let e (i : Fin n) : Sph n := ⟨EuclideanSpace.single i 1, by simp⟩
    have hG : flowTrace η G q = ∑ i, flowSecond η G q (e i) := rfl
    have hP : flowTrace η powerSum q = ∑ i, flowSecond η powerSum q (e i) := rfl
    have hcmp : flowTrace η G q ≤ flowTrace η powerSum q + n * ε := by
      have hsum : ∑ i : Fin n, ε = n * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hG, hP, ← hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [(second (e i)).2]
      have := (abs_le.mp (second (e i)).1).2
      linarith
    have hl0 : 0 < l := by have := h.square.two_le; omega
    have htrP : flowTrace η powerSum q ≤ -a * A + D * (l : ℝ) ^ (2 - p) :=
      hpow R l h.square.two_le h.square.side y q h.square.ratio η (fun x => hη x)
        (fun x hx => mass_one hl0 hx) (fun x hx => mass_zero hl0 hx)
        (fun e => (mass_slope y hl0 e).trans (by
          exact div_le_div_of_nonneg_right one_le_two (Nat.cast_nonneg _)))
    have hrp : (l : ℝ) ^ (2 - p) = (√(l : ℝ))⁻¹ := by
      rw [show 2 - p = -(1 / 2 : ℝ) by norm_num [p], Real.rpow_neg (Nat.cast_nonneg _),
        Real.sqrt_eq_rpow]
    have hk : -5 * (n : ℝ) * (κ * A) = -(a * A / 4) := by
      rw [hκ]
      field_simp
      ring
    rw [hrp] at htrP
    have : 0 < a * A := mul_pos ha hA0
    linarith
  exact hcap _ G η q A hA0 hsm hb htr

/-- The path estimates from the weak tests, P2:L1638–1642. -/
theorem mass_weak (hC : 0 ≤ C) (hc : 0 ≤ c) (hτ : 0 < d.τ) (hζ : 0 < d.ζ) (hδ : 0 < d.δ)
    (h : MassData C c N l d U q y) {κ t₀ ε : ℝ} (hκ : 0 < κ) (ht₀ : 0 < t₀)
    (ht8 : t₀ ≤ 1 / 8) (htτ : t₀ ≤ d.τ / 128) (htκ : massConst N * √t₀ ≤ κ / 2)
    (hε : massError l d.ζ C * √(√(4 * d.δ)) ≤ ε)
    (hεA : ε ≤ κ * squarePower q y l / 4) (z : Sph n) {σ : ℝ}
    (hfirst : flowFirst (massMoveCutoff y l)
      (fun v => energyScale d * spinEnergy d U v) q z ≤ σ)
    (hsecond : flowSecond (massMoveCutoff y l)
      (fun v => energyScale d * spinEnergy d U v) q z ≤
        -2 * (κ * squarePower q y l))
    {Q : ℝ → Config (Site R R) n} (hQ : IsProjectedPath (massMoveCutoff y l) z q Q) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      energyScale d * spinEnergy d U (Q (t₀ * t)) - energyScale d * spinEnergy d U q ≤
        σ * (t₀ * t) - κ * squarePower q y l / 2 * (t₀ * t) ^ 2 ∧
      (∀ x, ‖(Q (t₀ * t) x : Amb n) - q x‖ ≤ d.τ / 64) ∧
      ∑ e : Bond R, |chord (Q (t₀ * t)) e ^ p - chord q e ^ p| ≤
        massConst N * squarePower q y l * (t₀ * t)) ∧
    (∑ e : Bond R, (chord (Q t₀) e ^ p - chord q e ^ p) ≤
      (σ + ε) * t₀ - κ * squarePower q y l / 4 * t₀ ^ 2) ∧
    ∀ x ∉ ball y (2 * l), Q t₀ x = q x := by
  set η := massMoveCutoff y l with hηd
  set A := squarePower q y l with hA
  set G := fun v => energyScale d * spinEnergy d U v with hG
  have hA0 : 0 < A := h.square.mass_pos
  have hη : ∀ x, η x ∈ Icc (0 : ℝ) 1 := mass_bounds y l
  have hη1 (x : Site R R) : |η x| ≤ 1 := by
    rw [abs_of_nonneg (hη x).1]
    exact (hη x).2
  obtain ⟨g1, g2, hg, h1, h2⟩ := mass_twin hC hc hτ hζ hδ h z hε
  have htimes : Icc 0 t₀ ⊆ times d.τ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h8 (s : ℝ) (hs : s ∈ Icc 0 t₀) : s ∈ Icc (0 : ℝ) (1 / 8) := ⟨hs.1, hs.2.trans ht8⟩
  have h00 : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀.le⟩
  have hsize := mass_size_le h.square
  have hκA : 0 < κ * A := mul_pos hκ hA0
  have g2le (s : ℝ) (hs : s ∈ Icc 0 t₀) : g2 s ≤ -(κ * A) := by
    have hP := (path_bounds η z q hη (h8 s hs)).2
    have hsq : √s ≤ √t₀ := Real.sqrt_le_sqrt hs.2
    have hH : |pathP2 η z q s - pathP2 η z q 0| ≤ κ * A / 2 := by
      refine hP.trans ?_
      refine (mul_le_mul hsize hsq (Real.sqrt_nonneg _)
        (mul_nonneg (massConst_pos N).le hA0.le)).trans ?_
      have := mul_le_mul_of_nonneg_right htκ hA0.le
      linarith
    have e0 := abs_le.mp ((hg 0 (htimes h00)).2.2.2)
    have es := abs_le.mp ((hg s (htimes hs)).2.2.2)
    have hH' := abs_le.mp hH
    change flowSecond η G q z ≤ -2 * (κ * A) at hsecond
    rw [h2] at hsecond
    linarith [es.2, e0.1, hH'.2]
  have pathQ (t : ℝ) : Q t = flowConfig η z q t := path_eq_flowConfig hQ t
  have start : flowConfig η z q 0 = q := by
    funext x
    exact Subtype.ext (projectedFlow_zero _ _ _)
  change flowFirst η G q z ≤ σ at hfirst
  rw [h1] at hfirst
  refine ⟨fun t ht ht1 => ?_, ?_, fun x hx => ?_⟩
  · have hs : t₀ * t ∈ Icc 0 t₀ :=
      ⟨mul_nonneg ht₀.le ht, mul_le_of_le_one_right ht₀.le ht1⟩
    rw [pathQ]
    refine ⟨?_, fun x => ?_, ?_⟩
    · have hh := taylor_upper isOpen_Ioo htimes (fun u hu => (hg u hu).1)
        (fun u hu => (hg u hu).2.1) g2le hs
      rw [start] at hh
      change G (flowConfig η z q (t₀ * t)) - G q ≤ _
      have := mul_le_mul_of_nonneg_right hfirst hs.1
      linarith
    · refine (flowConfig_dist _ hη1 z q _ x).trans ?_
      rw [abs_of_nonneg hs.1]
      linarith [hs.2]
    · refine (total_change _ z q hη (h8 _ hs)).trans ?_
      exact mul_le_mul_of_nonneg_right hsize hs.1
  · have hs : t₀ ∈ Icc 0 t₀ := ⟨ht₀.le, le_rfl⟩
    have P2le (s : ℝ) (hs : s ∈ Icc 0 t₀) : pathP2 η z q s ≤ -(κ * A / 2) := by
      have es := abs_le.mp ((hg s (htimes hs)).2.2.2)
      linarith [g2le s hs, es.1]
    have hh := taylor_upper isOpen_univ (subset_univ (Icc 0 t₀))
      (fun u _ => pathP_deriv η z q u) (fun u _ => pathP1_deriv η z q u) P2le hs
    have e : ∑ e : Bond R, (chord (Q t₀) e ^ p - chord q e ^ p) =
        pathP η z q t₀ - pathP η z q 0 := by
      rw [Finset.sum_sub_distrib, ← powerSum_flow, ← powerSum_flow, start, pathQ]
      rfl
    have e1 := abs_le.mp ((hg 0 (htimes h00)).2.2.1)
    have hP1 : pathP1 η z q 0 ≤ σ + ε := by linarith [e1.1]
    rw [e]
    have := mul_le_mul_of_nonneg_right hP1 ht₀.le
    linarith
  · rw [pathQ]
    exact flowConfig_still _ z q _ (mass_zero (by have := h.square.two_le; omega) hx)

end SigmaModel.CompactRegularFlowTests
