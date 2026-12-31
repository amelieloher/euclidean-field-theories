module

public import SigmaModel.Proofs.Spin.Means.Scales
public import SigmaModel.Proofs.Spin.Means.MomentCalculus
public import SigmaModel.Proofs.Spin.Means.Telescope
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm

/-!
# Axis moments on a fixed history
L3619–L3629. The grouped defects are summed using the descendant fibre
count and the common terminal moment estimates.
-/

public section

namespace SigmaModel.SpinMeanProof

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n l k h L : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
  {X : TorusChain} {D : SpinPredictionData n l g b k}

@[expose] def normalizedWeight (D : SpinPredictionData n l g b k) (B : ℕ → ℝ)
    (h m : ℕ) (x : Lattice) : ℝ :=
  D.amplitude m x / spinAmplitude n l (B k) (B (k+h))

theorem normalizedWeight_bound {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (s : MeanScales n L (k+h) b B)
    (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h))
    (ht : SpinPredictionTests C B (k+h) A d D) {m : ℕ} (hm : m ≤ h) (x : Lattice) :
    |normalizedWeight D B h m x| ≤ 3 * (B (k+m) / B (k+h))^spinNu n l := by
  have hB : 0 < B (k+h) := by linarith [s.terminal]
  have hpos i (hi : i ≤ k+h) := hB.trans_le (s.B_large hn hL hi)
  have hlarge' := hlarge.trans (s.B_large hn hL (i := k+m) (by omega))
  have hZ : 0 < spinAmplitude n l (B k) (B (k+h)) :=
    Real.rpow_pos_of_pos (div_pos hB (hpos k (by omega))) _
  have htest := (ht m (by omega) x).2.2.2.2.2.1
  have hzero : |spinAmplitude n l (B k) (B (k+h)) /
      spinAmplitude n l (B k) (B (k+h))-1| ≤ A/B (k+h) := by
    rw [div_self hZ.ne', sub_self, abs_zero]
    positivity
  obtain ⟨ha, _, hratio⟩ := amplitude_ratio_bound (hpos k (by omega))
    (hpos (k+m) (by omega)) hB hA hlarge' hlarge htest hzero
  simpa only [normalizedWeight, abs_of_pos (div_pos ha hZ)] using hratio

@[expose] def terminalAxis (X : TorusChain) (h : ℕ) (Y : Lattice)
    (q : X.LocHistory (k+h) n) : Tensor n l :=
  harmonic l (q ⟨k+h, Nat.lt_succ_self _⟩ ((X.per (k+h)).proj Y))

theorem terminalAxis_measurable (X : TorusChain) (h : ℕ) (Y : Lattice) :
    StronglyMeasurable (terminalAxis (n := n) (l := l) (k := k) X h Y) := by
  have hq : Measurable (fun q : X.LocHistory (k+h) n =>
      (q ⟨k+h, Nat.lt_succ_self _⟩ ((X.per (k+h)).proj Y) : Amb n)) := by fun_prop
  exact ((measurable_harmonic l).comp hq).stronglyMeasurable

theorem terminalAxis_norm (hn : 3 ≤ n) (hl : 1 ≤ l) (Y : Lattice)
    (q : X.LocHistory (k+h) n) : ‖terminalAxis (l := l) X h Y q‖ = 1 :=
  (HarmonicNorm.proof n l (by omega) hl (q ⟨k+h, Nat.lt_succ_self _⟩
    ((X.per (k+h)).proj Y))).2

/-- Terminal moment bounds, pulled back from the marginal to the history. -/
theorem terminal_moment {C : ℕ → Lattice → Lattice → ℝ} {A M : ℝ} {d : ℕ}
    {Ag : ℕ → ℝ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hl : 1 ≤ l) (hL : 2 ≤ L)
    (hX : X.IsCompatible g (k+h)) (hr : ∀ i < k+h, (g i).IsRegular Ag ∧ 0 < b i)
    (s : MeanScales n L (k+h) b B) (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h))
    (hp : 1 ≤ p) (ht : SpinPredictionTests C B (k+h) A d D)
    (hmom : SpinPredictionMoments C B (k+h) β p M A X D)
    (Y x : Lattice) (hx : ancestor g k x h = Y) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let a := spinNoise (b (k+h))
    AxisBound μ p (terminalAxis X h Y)
      (normalizedWeight D B h h x • historyTest D X h h x - terminalAxis X h Y)
      (5*A*a) (5*A*a^2) := by
  intro μ a
  let J : Fin (k+h+1) := ⟨k+h, Nat.lt_succ_self _⟩
  have hpres := Tools.history_level_measurePreserving (β := β) hn hX hr J
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g Ag b β (k+h) X hX hr).1
  obtain ⟨hf,hpar,_,_,_⟩ := hmom h (by omega) x
  have hF : SpinLpLe μ p (historyTest D X h h x - terminalAxis X h Y) (A*a) := by
    simpa [historyTest_at D X (le_rfl : h ≤ h), terminalAxis, J, hx,
      Function.comp_def, Pi.sub_def, μ, a]
      using hf.pullback hpres
  have hP : SpinLpLe μ p (fun q => inner ℝ (historyTest D X h h x q)
      (terminalAxis X h Y q) - 1) (A*a^2) := by
    simpa [historyTest_at D X (le_rfl : h ≤ h), terminalAxis, J, hx,
      Function.comp_def, μ, a]
      using hpar.pullback hpres
  have hw := (ht h (by omega) x).2.2.2.2.2.1
  have hw' : |normalizedWeight D B h h x - 1| ≤ 2*A*a^2 := by
    refine hw.trans ?_
    have := mul_le_mul_of_nonneg_left s.noise_terminal.2.2 hA
    dsimp [a]
    rw [div_eq_mul_inv]
    linarith
  have hw₀ : |normalizedWeight D B h h x| ≤ 3 := by
    have hh := normalizedWeight_bound hn hL s hA hlarge ht (m := h) le_rfl x
    have hb : B (k+h) ≠ 0 := by linarith [s.terminal]
    simpa [div_self hb] using hh
  exact terminal_axis hp (terminalAxis_measurable X h Y) (terminalAxis_norm hn hl Y)
    s.noise_terminal.1.le s.noise_terminal.2.1 hA hw₀ hw' hF hP

/-- The weighted defect on the full history at a relative level m. -/
@[expose] def groupedDefect (D : SpinPredictionData n l g b k) (X : TorusChain)
    (h m : ℕ) (c : Lattice →₀ ℝ) (q : X.LocHistory (k+h) n) : Tensor n l :=
  c.sum fun x a => a • (historyTest D X h m x q - D.factor m x •
    historyTest D X h (m+1) x q)

theorem groupedDefect_at (D : SpinPredictionData n l g b k) (X : TorusChain)
    {h m : ℕ} (hm : m < h) (c : Lattice →₀ ℝ) (q : X.LocHistory (k+h) n) :
    groupedDefect D X h m c q =
      c.sum (fun x a => a • D.defect X m x (q ⟨k+m, by omega⟩) (q ⟨k+m+1, by omega⟩)) := by
  simp only [groupedDefect, historyTest_at D X hm.le, historyTest_at D X (Nat.succ_le_of_lt hm),
    SpinPredictionData.defect, Nat.succ_eq_add_one]
  rfl

/-- Grouped error estimates in the form used by the average. -/
@[expose] def GroupedHistory (D : SpinPredictionData n l g b k) (X : TorusChain)
    (β : ℝ) (h : ℕ) (p : ℝ≥0) (M Cg : ℝ) : Prop :=
  ∀ m < h, ∀ (c : Lattice →₀ ℝ) (Y : Lattice),
    (∀ x ∈ c.support, ancestor g k x h = Y) →
    let Γ := spinAncestorMass (X.per (k+m)) g k m c
    let a := spinNoise (b (k+m)) * Real.sqrt (∑ y, Γ y^2)
    let e := (b (k+m))^(-M) * c.sum (fun _ v => |v|)
    AxisBound (X.locHistoryLaw (n := n) g b β (k+h)) p (terminalAxis X h Y)
      (groupedDefect D X h m c) (Cg*(a+e)) (Cg*((h-m : ℕ) * spinNoise (b (k+h))*a+e))

/-- The two summands in the normalized error budget of L3626. -/
@[expose] def geometricBudget (n L l k h : ℕ) (B : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 + (h-m : ℕ) : ℝ) * (B (k+m) / B (k+h))^spinNu n l *
    Real.sqrt ((L : ℝ)^m / (L : ℝ)^h)

@[expose] def powerBudget (n l k h : ℕ) (b B : ℕ → ℝ) (M : ℝ) (m : ℕ) : ℝ :=
  (B (k+m) / B (k+h))^spinNu n l * (b (k+m))^(-M)

theorem grouped_moment {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {A M Cg : ℝ}
    {d : ℕ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hg : g = fun _ => ordinaryGrid φ L)
    (hX : X.IsCompatible g (k+h))
    (s : MeanScales n L (k+h) b B) (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h))
    (hCg : 0 ≤ Cg) (ht : SpinPredictionTests C B (k+h) A d D)
    (hgroup : GroupedHistory D X β h p M Cg)
    (Y : Lattice) (line : Option (Fin 2 × Fin (L^h))) {m : ℕ} (hm : m < h) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let a := spinNoise (b (k+h))
    let S := spinDescendants (L^h) Y line
    let c := averageCoefficients S (normalizedWeight D B h m)
    let geo := geometricBudget n L l k h B m
    let tail := powerBudget n l k h b B M m
    AxisBound μ p (terminalAxis X h Y) (groupedDefect D X h m c)
      (Cg*(6*a*geo+3*tail)) (Cg*(6*a^2*geo+3*tail)) := by
  intro μ a S c geo tail
  have hLo : 0 < L := by omega
  have hancestor x (hx : x ∈ S) : ancestor g k x h = Y := by
    rw [hg]; exact descendant_ancestor hLo hx
  have hgroup' := hgroup m hm c Y fun x hx =>
    hancestor x (averageCoefficients_support S _ hx)
  let r := (B (k+m) / B (k+h))^spinNu n l
  have hBi : 0 ≤ B (k+m) := (by norm_num : (0 : ℝ) ≤ 1).trans
    (s.terminal.trans (s.B_large hn hL (i := k+m) (by omega)))
  have hBj : 0 ≤ B (k+h) := by linarith [s.terminal]
  have hr : 0 ≤ r := Real.rpow_nonneg (div_nonneg hBi hBj) _
  have hmass := descendant_mass hLo (by rwa [hg] at hX) hm.le (le_refl (k+h)) Y line
    (normalizedWeight D B h m) (3*r) (by positivity)
    (fun x _ => normalizedWeight_bound hn hL s hA hlarge ht hm.le x)
  let Γ := spinAncestorMass (X.per (k+m)) g k m c
  have hmass' : c.sum (fun _ v => |v|) ≤ 3*r ∧
      Real.sqrt (∑ y, Γ y^2) ≤ 3*r*Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) := by
    simpa only [Γ, hg, c, S] using hmass
  have ha := s.noise_terminal.1.le
  have hai := (noise_pos (s.b_pos (i := k+m) (by omega))).le
  have hbase : spinNoise (b (k+m)) * Real.sqrt (∑ y, Γ y^2) ≤
      6*a*r*Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) := by
    have hh := mul_le_mul (s.noise_le hn hL (i := k+m) (by omega)) hmass'.2
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ha)
    convert hh using 1; ring
  have herr : (b (k+m))^(-M) * c.sum (fun _ v => |v|) ≤ 3*tail := by
    have hh := mul_le_mul_of_nonneg_left hmass'.1 (Real.rpow_nonneg
      (s.b_pos (i := k+m) (by omega)).le (-M))
    convert hh using 1; simp only [tail, powerBudget, r]; ring
  have ht₀ : 0 ≤ ((h-m : ℕ) : ℝ) := by positivity
  have hR : 0 ≤ Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) := Real.sqrt_nonneg _
  have hbase' : spinNoise (b (k+m)) * Real.sqrt (∑ y, Γ y^2) ≤ 6*a*geo := by
    refine hbase.trans ?_
    dsimp only [geo, geometricBudget, r, a] at *
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hr) hR) ht₀]
  have hparallel : (h-m : ℕ) * a *
      (spinNoise (b (k+m)) * Real.sqrt (∑ y, Γ y^2)) ≤ 6*a^2*geo := by
    have hh := mul_le_mul_of_nonneg_left hbase (mul_nonneg ht₀ ha)
    refine hh.trans ?_
    dsimp only [geo, geometricBudget, r]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) hr) hR]
  exact hgroup'.mono (mul_le_mul_of_nonneg_left (add_le_add hbase' herr) hCg)
    (mul_le_mul_of_nonneg_left (add_le_add hparallel herr) hCg)

theorem axis_estimate {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {A M Cg G T : ℝ} {d : ℕ} {Ag : ℕ → ℝ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hl : 1 ≤ l) (hL : 2 ≤ L) (hg : g = fun _ => ordinaryGrid φ L)
    (hX : X.IsCompatible g (k+h)) (hr : ∀ i < k+h, (g i).IsRegular Ag ∧ 0 < b i)
    (s : MeanScales n L (k+h) b B) (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h))
    (hCg : 0 ≤ Cg) (hG : 0 ≤ G) (hT : 0 ≤ T) (hM : 2 ≤ M) (hp : 1 ≤ p)
    (ht : SpinPredictionTests C B (k+h) A d D)
    (hmom : SpinPredictionMoments C B (k+h) β p M A X D)
    (hgroup : GroupedHistory D X β h p M Cg)
    (hgeo : ∑ m ∈ Finset.range h, geometricBudget n L l k h B m ≤ G)
    (htail : ∑ m ∈ Finset.range h, powerBudget n l k h b B M m ≤ T*(B (k+h))^(1-M))
    (Y : Lattice) (line : Option (Fin 2 × Fin (L^h))) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let a := spinNoise (b (k+h))
    let V := fun q : X.LocHistory (k+h) n =>
      spinMeanHarmonic l k (L^h) (spinAmplitude n l (B k) (B (k+h))) X Y line (q ⟨k,by omega⟩)
    let Q := 5*A+Cg*(6*G+6*T)
    AxisBound μ p (terminalAxis X h Y) (V-terminalAxis X h Y) (Q*a) (Q*a^2) := by
  intro μ a V Q
  let S := spinDescendants (L^h) Y line
  let c := fun m => averageCoefficients S (normalizedWeight D B h m)
  let U := terminalAxis (n := n) (l := l) (k := k) X h Y
  let F := historyTest D X h
  let R := (S.card : ℝ)⁻¹ • ∑ x ∈ S, (normalizedWeight D B h h x • F h x-U)
  let Δ := fun m => groupedDefect D X h m (c m)
  let geo := geometricBudget n L l k h B
  let tail := powerBudget n l k h b B M
  have hLo : 0 < L := by omega
  have hS := descendants_nonempty (pow_pos hLo h) Y line
  have ha : 0 ≤ a := s.noise_terminal.1.le
  have ha₁ : a ≤ 1 := s.noise_terminal.2.1
  have hR : AxisBound μ p U R (5*A*a) (5*A*a^2) :=
    AxisBound.average hp S hS _ (by positivity) (by positivity) fun x hx =>
      terminal_moment hn hl hL hX hr s hA hlarge hp ht hmom Y x (by
        rw [hg]; exact descendant_ancestor hLo hx)
  have hBi i (hi : i ≤ k+h) : 0 ≤ B i :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (s.terminal.trans (s.B_large hn hL hi))
  have hgeop m (hm : m ∈ Finset.range h) : 0 ≤ geo m := by
    have hmh := Finset.mem_range.mp hm
    dsimp [geo, geometricBudget]
    have hratio := div_nonneg (hBi (k+m) (by omega)) (hBi (k+h) le_rfl)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hratio _)) (Real.sqrt_nonneg _)
  have htailp m (hm : m ∈ Finset.range h) : 0 ≤ tail m := by
    have hmh := Finset.mem_range.mp hm
    dsimp [tail, powerBudget]
    have hratio := div_nonneg (hBi (k+m) (by omega)) (hBi (k+h) le_rfl)
    exact mul_nonneg (Real.rpow_nonneg hratio _)
      (Real.rpow_nonneg (s.b_pos (i := k+m) (by omega)).le _)
  have hΔ := AxisBound.sum hp (Finset.range h) Δ
    (fun m => Cg*(6*a*geo m+3*tail m)) (fun m => Cg*(6*a^2*geo m+3*tail m))
    (fun m hm => grouped_moment hn hL hg hX s hA hlarge hCg ht hgroup Y line
      (Finset.mem_range.mp hm))
    (fun m hm => by have := hgeop m hm; have := htailp m hm; positivity)
    (fun m hm => by have := hgeop m hm; have := htailp m hm; positivity)
  have htail' : ∑ m ∈ Finset.range h, tail m ≤ 2*T*a^2 := by
    have hpow : (B (k+h))^(1-M) ≤ (B (k+h))⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le s.terminal (by linarith)
    refine htail.trans ((mul_le_mul_of_nonneg_left hpow hT).trans ?_)
    have := mul_le_mul_of_nonneg_left s.noise_terminal.2.2 hT
    linarith
  have htail'' : ∑ m ∈ Finset.range h, tail m ≤ 2*T*a := by
    have hsq : a^2 ≤ a := by nlinarith
    exact htail'.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hΔ' : AxisBound μ p U (∑ m ∈ Finset.range h, Δ m)
      ((Cg*(6*G+6*T))*a) ((Cg*(6*G+6*T))*a^2) := by
    apply hΔ.mono
    · simp_rw [mul_add, ← mul_assoc]
      calc
        _ ≤ (Cg*(6*a))*G + (Cg*3)*(2*T*a) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc Cg 6 a]
          exact add_le_add (mul_le_mul_of_nonneg_left hgeo (by positivity))
            (mul_le_mul_of_nonneg_left htail'' (by positivity))
        _ = _ := by ring
    · simp_rw [mul_add, ← mul_assoc]
      calc
        _ ≤ (Cg*(6*a^2))*G + (Cg*3)*(2*T*a^2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc Cg 6 (a^2)]
          exact add_le_add (mul_le_mul_of_nonneg_left hgeo (by positivity))
            (mul_le_mul_of_nonneg_left htail' (by positivity))
        _ = _ := by ring
  have he : V-U = R + ∑ m ∈ Finset.range h, Δ m := by
    funext q
    have hh := average_telescope S hS (fun m x => F m x q) D.factor h
      (spinAmplitude n l (B k) (B (k+h))) (U q)
    simp_rw [show ∀ x, F 0 x q = harmonic l (q ⟨k,by omega⟩ ((X.per k).proj x)) from
      fun x => historyTest_zero ht X x q] at hh
    change V q - U q = R q + (∑ m ∈ Finset.range h, Δ m) q
    simp only [V, U, R, Δ, c, F, groupedDefect, spinMeanHarmonic, spinCellMean,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    unfold normalizedWeight
    exact hh
  rw [he]
  have hs := hR.add hp hΔ' (by positivity) (by positivity) (by positivity) (by positivity)
  simpa only [Q, add_mul] using hs

end

end SigmaModel.SpinMeanProof
