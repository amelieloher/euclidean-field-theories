module

public import SigmaModel.Proofs.Spin.MeanLinear.WeightedTelescope

/-!
# Descendant linear comparison on the admitted history
L3633–L3642 for SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory SpinMeanProof SpinPredictionBounds CostAngleChord
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n k h L : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
  {X : TorusChain} {D : SpinPredictionData n 1 g b k} {C : ℕ → Lattice → Lattice → ℝ}
  {A M Cg G T a Br W : ℝ} {d : ℕ} {p : ℝ≥0}

/-- Degree-one readout at the terminal level in the exact spin coordinates. -/
@[expose] def terminalSpin (X : TorusChain) (k h : ℕ) (Y : Lattice)
    (q : X.LocHistory (k+h) n) : Amb n :=
  q ⟨k+h,Nat.lt_succ_self _⟩ ((X.per (k+h)).proj Y)

/-- The folded full prediction row on the terminal level. -/
@[expose] def terminalRow (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (X : TorusChain) (k h : ℕ) (x : Lattice) (q : X.LocHistory (k+h) n) : Amb n :=
  ∑ y, (∑' z : {z : Lattice // (X.per (k+h)).proj z = y}, predChain g C k h x z.1) •
    (q ⟨k+h,Nat.lt_succ_self _⟩ y : Amb n)

/-- Input data on one history, with the terminal scale already fixed. -/
structure HistoryInput (D : SpinPredictionData n 1 g b k) (X : TorusChain)
    (L h : ℕ) (β : ℝ) (B : ℕ → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
    (A M Cg G T a Br W : ℝ) (d : ℕ) (p : ℝ≥0) : Prop where
  scales : MeanScales n L (k+h) b B
  large : 2*A ≤ B (k+h)
  tests : SpinPredictionTests C B (k+h) A d D
  moments : SpinPredictionMoments C B (k+h) β p M A X D
  groups : GroupedLinearHistory D X β h p M Cg
  geometric : ∑ m ∈ Finset.range h, geometricBudget n L 1 k h B m ≤ G
  power : ∑ m ∈ Finset.range h, powerBudget n 1 k h b B M m ≤ T*(B (k+h))^(1-M)
  rows : ∀ x, StarLe a (ancestor g k x h) (predChain g C k h x) Br ∧
    HasSum (predChain g C k h x) 1
  chord : ∀ x y : Lattice, SpinLpLe (X.locHistoryLaw (n := n) g b β (k+h)) (2*(2*p))
    (terminalSpin X k h y - terminalSpin X k h x)
    (W*spinNoise (b (k+h))*euclNorm (y-x))
  tail : Real.exp (-a*((spinRadius 1 (b (k+h)) : ℝ)/10)) ≤ spinNoise (b (k+h))^3

theorem terminal_history {Ag : ℕ → ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hX : X.IsCompatible g (k+h)) (hr : ∀ i < k+h, (g i).IsRegular Ag ∧ 0 < b i)
    (hA : 0 ≤ A) (ha : 0 < a) (hBr : 0 < Br) (hW : 0 ≤ W) (hp : 1 ≤ p)
    (hi : HistoryInput D X L h β B C A M Cg G T a Br W d p) (x : Lattice) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let η := spinNoise (b (k+h))
    let P := Br*W+(Br*W^2+(Br*W)^2)
    let e := terminalSpin (n := n) X k h (ancestor g k x h)
    ∃ R : X.LocHistory (k+h) n → ℝ,
      SpinLpLe μ p R ((4*A+4*P)*(1+2*Br)*η^2) ∧
      SpinLpLe μ p (fun q => normalizedWeight D B h h x •
        (degreeOneIso n).symm (historyTest D X h h x q)-terminalRow g C X k h x q-R q • e q)
        ((3*A+(4*A+4*P)*P+2*Br)*η^3) := by
  intro μ η P e
  let J : Fin (k+h+1) := ⟨k+h,Nat.lt_succ_self _⟩
  let o := ancestor g k x h
  let r := spinRadius 1 (b (k+h))
  let row := predChain g C k h x
  let o' : spinPredWindow g b k h x := ⟨o,spinWindow_centre o r⟩
  have hpos := hi.scales.noise_terminal.1.le
  have hpres := Tools.history_level_measurePreserving (β := β) hn hX hr J
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β (k+h) X hX hr).1
  have hF := ((hi.moments h (by omega) x).2.2.1 o' rfl).1.pullback hpres
  have hF' : SpinLpLe μ p (fun z => historyTest D X h h x z -
      spinLinear 1 (spinSharp ⟨o,spinWindow_centre o r⟩ r row)
        (Bg.ambientConfig (spinRestrict (X.per (k+h)) (spinWindow o r) (z J))))
      (A*η^3) := by
    convert hF using 1
    funext z
    rw [historyTest_at D X le_rfl]
    rfl
  have hw := (hi.tests h (by omega) x).2.2.2.2.2.1
  have hw' : |normalizedWeight D B h h x-1| ≤ 2*A*η^2 := by
    refine hw.trans ?_
    have hh := mul_le_mul_of_nonneg_left hi.scales.noise_terminal.2.2 hA
    dsimp [η]
    rw [div_eq_mul_inv]
    linarith
  have hw₀ : |normalizedWeight D B h h x| ≤ 3 := by
    have hh := normalizedWeight_bound hn hL hi.scales hA hi.large hi.tests (m := h) le_rfl x
    have hb : B (k+h) ≠ 0 := by linarith [hi.scales.terminal]
    simpa [div_self hb] using hh
  have H := terminal_site hp (X.per (k+h)) (fun z : X.LocHistory (k+h) n => z J)
    (measurable_pi_apply _) o r a Br ha hBr row (hi.rows x).1 (hi.rows x).2 η A W hpos hA hW
    (normalizedWeight D B h h x) hw' hw₀ (historyTest D X h h x) hF'
    (fun y => hi.chord o y) hi.tail
  dsimp only at H
  refine ⟨_, H.1, ?_⟩
  exact H.2

/-- Average the terminal radial corrections in one cell, before choosing the
probability weights on cells. -/
theorem terminal_cell {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (S : Finset Lattice) (hS : S.Nonempty) (V U : Lattice → Ω → Amb n)
    (e : Ω → Amb n) (R : Lattice → Ω → ℝ) (D₁ D₂ : ℝ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hr : ∀ x ∈ S, SpinLpLe μ p (R x) D₁)
    (hv : ∀ x ∈ S, SpinLpLe μ p (fun q => V x q - U x q - R x q • e q) D₂) :
    let R' := fun q => (S.card : ℝ)⁻¹ * ∑ x ∈ S, R x q
    SpinLpLe μ p R' D₁ ∧
      SpinLpLe μ p (fun q => (S.card : ℝ)⁻¹ • (∑ x ∈ S, V x q) -
        (S.card : ℝ)⁻¹ • (∑ x ∈ S, U x q) - R' q • e q) D₂ := by
  intro R'
  have hR := moment_average hp S hS R D₁ hD₁ hr
  have hV := moment_average hp S hS _ D₂ hD₂ hv
  refine ⟨?_, ?_⟩
  · convert hR using 1
    funext q
    simp [R',Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · convert hV using 1
    funext q
    simp only [R',Pi.smul_apply,Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_smul,
      smul_sub,mul_smul]

theorem history_comparison {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hg : g = fun _ => ordinaryGrid φ L)
    (hX : X.IsCompatible g (k+h)) (hr : ∀ i < k+h, (g i).IsRegular Ag ∧ 0 < b i)
    (hA : 0 ≤ A) (hCg : 0 ≤ Cg) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (ha : 0 < a) (hBr : 0 < Br) (hW : 0 ≤ W) (hM : 3 ≤ M) (hp : 1 ≤ p)
    (hi : HistoryInput D X L h β B C A M Cg G T a Br W d p)
    (S : Finset Lattice) (hS : Set.InjOn (X.per (k+h)).proj S)
    (line : S → Option (Fin 2 × Fin (L^h))) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let η := spinNoise (b (k+h))
    let P := Br*W+(Br*W^2+(Br*W)^2)
    let Q := (4*A+4*P)*(1+2*Br) + (3*A+(4*A+4*P)*P+2*Br) + Cg*(6*G+12*T)
    ∃ R : S → X.LocHistory (k+h) n → ℝ,
      (∀ Y, SpinLpLe μ p (R Y) (Q*η^2)) ∧
      ∀ c : S → ℝ, (∀ Y, 0 ≤ c Y) → (∑ Y, c Y) = 1 →
        SpinLpLe μ p (fun q => ∑ Y, c Y •
          (spinMeanVector k (L^h) (spinAmplitude n 1 (B k) (B (k+h))) X Y.1 (line Y)
            (q ⟨k,by omega⟩) - spinMeanLinear g C k h (L^h) X Y.1 (line Y)
            (q ⟨k+h,Nat.lt_succ_self _⟩) - R Y q • terminalSpin X k h Y.1 q))
          (Q*(η*Real.sqrt (∑ Y,c Y^2)+η^3)) := by
  classical
  intro μ η P Q
  have hη := hi.scales.noise_terminal.1.le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let V := fun x q => normalizedWeight D B h h x • (degreeOneIso n).symm (historyTest D X h h x q)
  let U := terminalRow (n := n) g C X k h
  let D₁ := (4*A+4*P)*(1+2*Br)
  let D₂ := 3*A+(4*A+4*P)*P+2*Br
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  choose R hR using fun x => terminal_history hn hL hX hr hA ha hBr hW hp hi x
  have H (Y : S) := terminal_cell hp (spinDescendants (L^h) Y.1 (line Y))
    (descendants_nonempty (pow_pos (by omega : 0 < L) h) Y.1 (line Y)) V U
    (terminalSpin X k h Y.1) R (D₁*η^2) (D₂*η^3) (by positivity) (by positivity)
    (fun x _ => (hR x).1) (fun x hx => by
      have hh := (hR x).2
      have he : ancestor g k x h = Y.1 := by
        rw [hg]
        exact descendant_ancestor (by omega : 0 < L) hx
      rw [he] at hh
      exact hh)
  let RR := fun (Y : S) q => ( (spinDescendants (L^h) Y.1 (line Y)).card : ℝ)⁻¹ *
    ∑ x ∈ spinDescendants (L^h) Y.1 (line Y), R x q
  refine ⟨RR, fun Y => (H Y).1.mono ?_, ?_⟩
  · dsimp [Q,D₁,D₂]
    nlinarith [mul_nonneg (sq_nonneg η) hD₂,
      mul_nonneg (sq_nonneg η) (show 0 ≤ Cg*(6*G+12*T) by positivity)]
  intro c hc hc₁
  let E (Y : S) := fun q =>
    spinCellMean (L^h) Y.1 (line Y) (fun x => V x q) -
    spinCellMean (L^h) Y.1 (line Y) (fun x => U x q) -
    RR Y q • terminalSpin X k h Y.1 q
  have hE (Y : S) : SpinLpLe μ p (E Y) (D₂*η^3) := (H Y).2
  have hsum := SpinLpLe.sum hp (Finset.univ : Finset S) (fun Y => c Y • E Y)
    (fun Y => c Y*(D₂*η^3)) (fun Y _ => by
      simpa only [abs_of_nonneg (hc Y)] using (hE Y).smul (c Y))
    (fun Y _ => by have := hc Y; positivity)
  rw [← Finset.sum_mul,hc₁,one_mul] at hsum
  have hΔ := weighted_defects hn hL hg hX hi.scales hA hi.large hCg hG hT hM hp
    hi.tests hi.groups hi.geometric hi.power S hS line c hc hc₁
  have hΔ' := moment_isometry (degreeOneIso n).symm hΔ
  have heq : (fun q => ∑ Y : S, c Y •
      (spinMeanVector k (L^h) (spinAmplitude n 1 (B k) (B (k+h))) X Y.1 (line Y)
        (q ⟨k,by omega⟩) - spinMeanLinear g C k h (L^h) X Y.1 (line Y)
        (q ⟨k+h,Nat.lt_succ_self _⟩) - RR Y q • terminalSpin X k h Y.1 q)) =
      (∑ Y : S, c Y • E Y) + (fun q => (degreeOneIso n).symm
        ((∑ m ∈ Finset.range h, groupedDefect D X h m
          (cellCoefficients D B L h m S line c)) q)) := by
    funext q
    simp only [E,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,map_sum,
      smul_sub,Finset.sum_sub_distrib]
    rw [weighted_telescope (by omega : 0 < L) hi.tests S line c q]
    have hU (Y : S) : spinCellMean (L^h) Y.1 (line Y) (fun x => U x q) =
        spinMeanLinear g C k h (L^h) X Y.1 (line Y) (q ⟨k+h,Nat.lt_succ_self _⟩) := rfl
    simp_rw [hU]
    change _ = _
    abel
  rw [heq]
  have hh := hsum.add hp hΔ' (by positivity) (by positivity)
  apply hh.mono
  let z := η*Real.sqrt (∑ Y, c Y^2)
  have hz : 0 ≤ z := by positivity
  change D₂*η^3+Cg*(6*G*η*Real.sqrt (∑ Y,c Y^2)+12*T*η^3) ≤ Q*(z+η^3)
  have hQ : Q = D₁+D₂+Cg*(6*G+12*T) := rfl
  rw [hQ]
  dsimp only [z] at hz ⊢
  nlinarith [mul_nonneg hD₁ hz, mul_nonneg hD₁ (pow_nonneg hη 3),
    mul_nonneg hD₂ hz, mul_nonneg (mul_nonneg hCg hG) (pow_nonneg hη 3),
    mul_nonneg (mul_nonneg hCg hT) hz]

end

end SigmaModel.SpinMeanLinear
