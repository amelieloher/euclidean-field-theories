module

public import SigmaModel.Proofs.Spin.MeanLinear.Mass
public import SigmaModel.Proofs.Spin.MeanLinear.Terminal

/-!
# Weighted descendant telescope
L3620–L3627 and L3633 for SpinMeanLinearComparison.
-/

public section

namespace SigmaModel.SpinMeanLinear

open MeasureTheory SpinMeanProof SpinPredictionBounds CostAngleChord
open scoped ENNReal NNReal

noncomputable section

variable {n k h L : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
  {X : TorusChain} {D : SpinPredictionData n 1 g b k}

/-- The combined descendant coefficients for the telescope. -/
def cellCoefficients (D : SpinPredictionData n 1 g b k) (B : ℕ → ℝ)
    (L h m : ℕ) (S : Finset Lattice) (line : S → Option (Fin 2 × Fin (L^h)))
    (c : S → ℝ) : Lattice →₀ ℝ :=
  ∑ Y : S, c Y • averageCoefficients (spinDescendants (L^h) Y.1 (line Y))
    (normalizedWeight D B h m)

/-- Unprojected grouped error bound from l.spin.errors/ii. -/
@[expose] def GroupedLinearHistory (D : SpinPredictionData n 1 g b k) (X : TorusChain)
    (β : ℝ) (h : ℕ) (p : ℝ≥0) (M Cg : ℝ) : Prop :=
  ∀ m < h, ∀ c : Lattice →₀ ℝ,
    let Γ := spinAncestorMass (X.per (k+m)) g k m c
    let a := spinNoise (b (k+m)) * Real.sqrt (∑ y, Γ y^2)
    let e := (b (k+m))^(-M) * c.sum (fun _ v => |v|)
    SpinLpLe (X.locHistoryLaw (n := n) g b β (k+h)) p (groupedDefect D X h m c)
      (Cg*(a+e))

theorem weighted_defect_moment {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {A M Cg : ℝ} {d : ℕ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hg : g = fun _ => ordinaryGrid φ L)
    (hX : X.IsCompatible g (k+h)) (s : MeanScales n L (k+h) b B)
    (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h)) (hCg : 0 ≤ Cg)
    (ht : SpinPredictionTests C B (k+h) A d D)
    (hgroup : GroupedLinearHistory D X β h p M Cg)
    (S : Finset Lattice) (hS : Set.InjOn (X.per (k+h)).proj S)
    (line : S → Option (Fin 2 × Fin (L^h))) (c : S → ℝ)
    (hc : ∀ Y, 0 ≤ c Y) (hc₁ : ∑ Y, c Y = 1) {m : ℕ} (hm : m < h) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let a := spinNoise (b (k+h))
    let geo := geometricBudget n L 1 k h B m
    let tail := powerBudget n 1 k h b B M m
    SpinLpLe μ p (groupedDefect D X h m (cellCoefficients D B L h m S line c))
      (Cg*(6*a*geo*Real.sqrt (∑ Y, c Y^2)+3*tail)) := by
  intro μ a geo tail
  let coeff := cellCoefficients D B L h m S line c
  let Γ := spinAncestorMass (X.per (k+m)) g k m coeff
  let r := (B (k+m)/B (k+h))^spinNu n 1
  have hLo : 0 < L := by omega
  have hBi : 0 ≤ B (k+m) := (by norm_num : (0 : ℝ) ≤ 1).trans
    (s.terminal.trans (s.B_large hn hL (i := k+m) (by omega)))
  have hBj : 0 ≤ B (k+h) := by linarith [s.terminal]
  have hr : 0 ≤ r := Real.rpow_nonneg (div_nonneg hBi hBj) _
  have hmass := descendant_mass_weighted hLo (by rwa [hg] at hX) hm.le S hS line c hc hc₁
    (normalizedWeight D B h m) (3*r) (by positivity)
    (normalizedWeight_bound hn hL s hA hlarge ht hm.le)
  have hmass' : coeff.sum (fun _ v => |v|) ≤ 3*r ∧
      Real.sqrt (∑ y, Γ y^2) ≤ 3*r*Real.sqrt ((L : ℝ)^m/(L : ℝ)^h) *
        Real.sqrt (∑ Y, c Y^2) := by
    simpa only [Γ,hg,coeff,cellCoefficients] using hmass
  have ha := s.noise_terminal.1.le
  have hbase : spinNoise (b (k+m))*Real.sqrt (∑ y, Γ y^2) ≤
      6*a*r*Real.sqrt ((L : ℝ)^m/(L : ℝ)^h)*Real.sqrt (∑ Y, c Y^2) := by
    have hh := mul_le_mul (s.noise_le hn hL (i := k+m) (by omega)) hmass'.2
      (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ha)
    convert hh using 1
    ring
  have herr : (b (k+m))^(-M)*coeff.sum (fun _ v => |v|) ≤ 3*tail := by
    have hh := mul_le_mul_of_nonneg_left hmass'.1 (Real.rpow_nonneg
      (s.b_pos (i := k+m) (by omega)).le (-M))
    convert hh using 1
    simp only [tail,powerBudget,r]
    ring
  have hbase' : spinNoise (b (k+m))*Real.sqrt (∑ y, Γ y^2) ≤
      6*a*geo*Real.sqrt (∑ Y, c Y^2) := by
    refine hbase.trans ?_
    have hh : 1 ≤ (1 + (h-m : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (h-m)]
    have hmul : 0 ≤ 6*a*r*Real.sqrt ((L : ℝ)^m/(L : ℝ)^h)*
        Real.sqrt (∑ Y, c Y^2) := by positivity
    convert le_mul_of_one_le_right hmul hh using 1
    dsimp only [geo,geometricBudget,r]
    ring
  exact (hgroup m hm coeff).mono (mul_le_mul_of_nonneg_left (add_le_add hbase' herr) hCg)

/-- Sum the normalized errors of the telescope, with the geometric factor
coming from the number of distinct ancestors. -/
theorem weighted_defects {φ : ℝ → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    {A M Cg G T : ℝ} {d : ℕ} {p : ℝ≥0}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hg : g = fun _ => ordinaryGrid φ L)
    (hX : X.IsCompatible g (k+h)) (s : MeanScales n L (k+h) b B)
    (hA : 0 ≤ A) (hlarge : 2*A ≤ B (k+h)) (hCg : 0 ≤ Cg)
    (_hG : 0 ≤ G) (hT : 0 ≤ T) (hM : 3 ≤ M) (hp : 1 ≤ p)
    (ht : SpinPredictionTests C B (k+h) A d D)
    (hgroup : GroupedLinearHistory D X β h p M Cg)
    (hgeo : ∑ m ∈ Finset.range h, geometricBudget n L 1 k h B m ≤ G)
    (htail : ∑ m ∈ Finset.range h, powerBudget n 1 k h b B M m ≤ T*(B (k+h))^(1-M))
    (S : Finset Lattice) (hS : Set.InjOn (X.per (k+h)).proj S)
    (line : S → Option (Fin 2 × Fin (L^h))) (c : S → ℝ)
    (hc : ∀ Y, 0 ≤ c Y) (hc₁ : ∑ Y, c Y = 1) :
    let μ := X.locHistoryLaw (n := n) g b β (k+h)
    let a := spinNoise (b (k+h))
    SpinLpLe μ p (∑ m ∈ Finset.range h, groupedDefect D X h m
      (cellCoefficients D B L h m S line c))
      (Cg*(6*G*a*Real.sqrt (∑ Y, c Y^2)+12*T*a^3)) := by
  intro μ a
  let geo := geometricBudget n L 1 k h B
  let tail := powerBudget n 1 k h b B M
  let r := Real.sqrt (∑ Y, c Y^2)
  have ha := s.noise_terminal.1.le
  have ha₁ := s.noise_terminal.2.1
  have hBi i (hi : i ≤ k+h) : 0 ≤ B i :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (s.terminal.trans (s.B_large hn hL hi))
  have hgeop m (hm : m ∈ Finset.range h) : 0 ≤ geo m := by
    have hmh := Finset.mem_range.mp hm
    dsimp [geo,geometricBudget]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg
      (div_nonneg (hBi _ (by omega)) (hBi _ le_rfl)) _)) (Real.sqrt_nonneg _)
  have htailp m (hm : m ∈ Finset.range h) : 0 ≤ tail m := by
    have hmh := Finset.mem_range.mp hm
    dsimp [tail,powerBudget]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (hBi _ (by omega)) (hBi _ le_rfl)) _)
      (Real.rpow_nonneg (s.b_pos (i := k+m) (by omega)).le _)
  have hΔ := SpinLpLe.sum hp (Finset.range h)
    (fun m => groupedDefect D X h m (cellCoefficients D B L h m S line c))
    (fun m => Cg*(6*a*geo m*r+3*tail m))
    (fun m hm => weighted_defect_moment hn hL hg hX s hA hlarge hCg ht hgroup
      S hS line c hc hc₁ (Finset.mem_range.mp hm))
    (fun m hm => by have := hgeop m hm; have := htailp m hm; positivity)
  have htail' : ∑ m ∈ Finset.range h, tail m ≤ 4*T*a^3 := by
    have hpow : (B (k+h))^(1-M) ≤ ((B (k+h))⁻¹)^2 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (B (k+h) ^ (-1 : ℝ)),
        ← Real.rpow_mul (hBi _ le_rfl)]
      exact Real.rpow_le_rpow_of_exponent_le s.terminal (by norm_num; linarith)
    refine htail.trans ((mul_le_mul_of_nonneg_left hpow hT).trans ?_)
    have hsq := (sq_le_sq₀ (inv_nonneg.mpr (hBi _ le_rfl)) (by positivity : 0 ≤ 2*a^2)).mpr
      s.noise_terminal.2.2
    have hh : a^4 ≤ a^3 := by nlinarith [mul_nonneg (pow_nonneg ha 3) (sub_nonneg.mpr ha₁)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hT, mul_le_mul_of_nonneg_left hh hT]
  apply hΔ.mono
  change (∑ m ∈ Finset.range h, Cg*(6*a*geo m*r+3*tail m)) ≤ _
  have he : (∑ m ∈ Finset.range h, Cg*(6*a*geo m*r+3*tail m)) =
      ∑ m ∈ Finset.range h, ((Cg*6*a*r)*geo m+(Cg*3)*tail m) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  calc
    _ ≤ (Cg*6*a*r)*G+(Cg*3)*(4*T*a^3) :=
      add_le_add (mul_le_mul_of_nonneg_left hgeo (by positivity))
        (mul_le_mul_of_nonneg_left htail' (by positivity))
    _ = _ := by ring

/-- The weighted history telescope is linear in the deterministic arrays. -/
theorem weighted_telescope {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    (hL : 0 < L) (ht : SpinPredictionTests C B (k+h) A d D)
    (S : Finset Lattice) (line : S → Option (Fin 2 × Fin (L^h))) (c : S → ℝ)
    (q : X.LocHistory (k+h) n) :
    (∑ Y : S, c Y • spinMeanVector k (L^h) (spinAmplitude n 1 (B k) (B (k+h)))
      X Y.1 (line Y) (q ⟨k,by omega⟩)) =
      (∑ Y : S, c Y • spinCellMean (L^h) Y.1 (line Y) (fun x =>
        normalizedWeight D B h h x • (degreeOneIso n).symm (historyTest D X h h x q))) +
      ∑ m ∈ Finset.range h, (degreeOneIso n).symm
        (groupedDefect D X h m (cellCoefficients D B L h m S line c) q) := by
  classical
  have htY (Y : S) :
      spinMeanVector k (L^h) (spinAmplitude n 1 (B k) (B (k+h))) X Y.1 (line Y)
        (q ⟨k,by omega⟩) =
        spinCellMean (L^h) Y.1 (line Y) (fun x =>
          normalizedWeight D B h h x • (degreeOneIso n).symm (historyTest D X h h x q)) +
        ∑ m ∈ Finset.range h, (degreeOneIso n).symm
          (groupedDefect D X h m (averageCoefficients
            (spinDescendants (L^h) Y.1 (line Y)) (normalizedWeight D B h m)) q) := by
    have hh := average_telescope (spinDescendants (L^h) Y.1 (line Y))
      (descendants_nonempty (pow_pos hL h) Y.1 (line Y))
      (fun m x => historyTest D X h m x q) D.factor h
      (spinAmplitude n 1 (B k) (B (k+h))) (0 : Tensor n 1)
    have hh' := congrArg (degreeOneIso n).symm hh
    simp only [sub_zero,map_add,map_smul,map_sum,historyTest_zero ht,
      harmonic_one_eq,LinearIsometryEquiv.symm_apply_apply] at hh'
    exact hh'
  simp_rw [htY,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  let F := Finsupp.linearCombination ℝ (fun x =>
    (degreeOneIso n).symm (historyTest D X h m x q - D.factor m x •
      historyTest D X h (m+1) x q))
  have hF (cc : Lattice →₀ ℝ) : (degreeOneIso n).symm (groupedDefect D X h m cc q) =
      F cc := by
    simp only [F, Finsupp.linearCombination_apply,groupedDefect,Finsupp.sum,map_sum,map_smul]
  simp_rw [hF,cellCoefficients,map_sum,map_smul]

end

end SigmaModel.SpinMeanLinear
