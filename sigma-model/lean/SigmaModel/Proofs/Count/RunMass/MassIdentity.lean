module

public import SigmaModel.Statements.Count.Chain
public import SigmaModel.Proofs.Count.RunMass.ObservedMass
public import SigmaModel.Proofs.Count.RunMass.TerminalMass
public import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! # CountRunMassIdentity (L7104–L7108)

The common terminal volume scalar is removed from the two literal observation masses.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel
namespace CountRunMass

private theorem fine_matrix (g : CountGridKind) (φ : ℝ → ℝ) {L N : ℕ}
    (hN : 1 ≤ N) (D : Matrix (Fin 2) (Fin 2) ℤ) :
    countPeriodMatrix (g.grid φ L 0) L N D 0 =
      (g.grid (fun _ => 0) (L ^ N) 0).mat * D := by
  rw [countPeriodMatrix, Matrix.mul_smul, ← Matrix.smul_mul]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [CountGridKind.grid, ordinaryGrid, inclinedGrid, reflectedInclinedGrid,
      StepGrid.swapGrid, StepGrid.mat, pow_succ] <;> ring

private theorem quotient_partition_congr {E F : Matrix (Fin 2) (Fin 2) ℤ}
    [Finite (Lattice ⧸ Bg.periodLattice E)] [Finite (Lattice ⧸ Bg.periodLattice F)]
    (h : E = F) (n : ℕ) (β : ℝ) :
    quotientPartition (Bg.periodLattice E) n β = quotientPartition (Bg.periodLattice F) n β := by
  subst F
  rfl

private theorem initial_partition (g : CountGridKind) (φ : ℝ → ℝ) {L N n : ℕ}
    (hL : 0 < L) (hN : 1 ≤ N) (D : Matrix (Fin 2) (Fin 2) ℤ)
    (hD : D.det ≠ 0) (β : ℝ) :
    let X := countLatticeChain g φ L N D hL hD
    periodPartition (X.per 0).proj n β = countInclinedPartition g n β (L ^ N) D
      (pow_pos hL _) hD := by
  dsimp only
  unfold countInclinedPartition
  let E := countPeriodMatrix (g.grid φ L 0) L N D 0
  let := countPeriodFinite E (countPeriodMatrix_det _ N D hL
    (countGridMat_det_ne_zero g φ hL) hD 0)
  let F := (g.grid (fun _ => 0) (L ^ N) 0).mat * D
  let := countPeriodFinite F (by
    dsimp [F]
    rw [Matrix.det_mul]
    exact mul_ne_zero (countGridMat_det_ne_zero g _ (pow_pos hL N)) hD)
  change quotientPartition (Bg.periodLattice E) n β =
    quotientPartition (Bg.periodLattice F) n β
  exact quotient_partition_congr (fine_matrix g φ hN D) n β

private theorem strengths_pos {n : ℕ} (s : StepScales n) (hn : 3 ≤ n) (hL : 2 ≤ s.L)
    (hH : 1 < s.H) {b : ℕ → ℝ} (hr : ∀ i ≤ s.N, s.InRange i (b i)) :
    ∀ i < s.N, 0 < b i := by
  have hγ : 0 ≤ stiffGamma n s.L := by
    unfold stiffGamma
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (mul_nonneg (by linarith)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ s.L by omega)))) (by positivity)
  intro i hi
  have hh : 1 < s.h i := by
    unfold StepScales.h stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (s.N - i))]
  exact lt_of_lt_of_le (by linarith) (hr i hi.le).1

private theorem terminal_mass {n : ℕ} (hn : 3 ≤ n) (s : StepScales n)
    (hL : 2 ≤ s.L) (hH : 1 < s.H) (hN : 1 ≤ s.N)
    (g : CountGridKind) (φ : ℝ → ℝ) (T : CountTower) (𝒞 : StepClass)
    (hT : T.IsRegular g φ n s.L 𝒞)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) (w C : ℝ) (hw : 0 ≤ w)
    (hperiod : CountRunPeriods (n := n) φ s.L s.H C D w)
    (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
    (hr : ∀ i ≤ s.N, s.InRange i (b i))
    (a : (j : ℕ) → CountRemainder n (CountRemaining s.L D j))
    (hobs : CountRunObserved g φ T 𝒞 s D hD (zero_lt_two.trans_le hL) β b Y a) :
    letI := remainingFintype s.L D (zero_lt_two.trans_le hL) hD 0
    let f := (a 0).density (remainingPeriods s.L D 0) (T.rules 𝒞) s.N (b s.N) (s.u s.N)
    let Z := countInclinedPartition g n β (s.L ^ s.N) D
      (pow_pos (zero_lt_two.trans_le hL) _) hD
    (∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re) ∧
      Integrable (fun x => (f x).re) (productUnif _ n) ∧
      0 < (∫ x, (f x).re ∂productUnif _ n) ∧ 0 < Z ∧
      Real.log Z = (Y s.N).vol * Fintype.card (CountRemaining s.L D 0) +
        Real.log (∫ x, (f x).re ∂productUnif _ n) := by
  let hl := zero_lt_two.trans_le hL
  let X := countLatticeChain g φ s.L s.N D hl hD
  let K := T.rules 𝒞
  have hgrid : K.grid = g.grid φ s.L := hT.2.1
  obtain ⟨hgibbs, hZ, _⟩ := PeriodNormalisation.proof n (by omega) β (X.per 0).proj
  have hcomp : X.IsCompatible K.grid s.N := by
    rw [hgrid]
    exact (countChain_admitted (P := s.P) (Dlog := s.D) hl hD hN hw hperiod g).compatible
  have hregular (i : ℕ) (_ : i < s.N) : (K.grid i).IsRegular 𝒞.A :=
    (hT.2.2.2.adapted i).regular.grid
  obtain ⟨hint, hp, hm⟩ := observed_real_mass (by omega : 2 ≤ n) X K.grid 𝒞.A b s.N hcomp
    (fun i hi => ⟨hregular i hi, strengths_pos s hn hL hH hr i hi⟩)
    (X.gibbs β) hgibbs (fun _ => (Real.exp_pos _).le) hZ s.N le_rfl
  have hpartition := initial_partition (n := n) g φ hl hN D hD β
  have hsite : X.Grp s.N = CountRemaining s.L D 0 := by
    simpa only [Nat.sub_self] using countRunLevelSites (N := s.N) g φ D hl hD
      (i := s.N) (by omega)
  dsimp only
  let := remainingFintype s.L D hl hD 0
  let r (x : Config (CountRemaining s.L D 0) n) :=
    X.observed K.grid b (X.gibbs β) s.N (x ∘ cast hsite)
  have htransport := reindex_mass hsite n (X.observed K.grid b (X.gibbs β) s.N)
  have hmass : (∫ x, r x ∂productUnif _ n) = _ :=
    htransport.2.trans (hm.trans hpartition)
  have hZ' := hpartition ▸ hZ
  have hobs₀ := hobs 0 (by omega)
  obtain ⟨hf, hfint, hfpos, hlog⟩ := remove_volume r _ _ _
    hobs₀ (htransport.1.mpr hint) (fun x => hp (x ∘ cast hsite)) hmass hZ'
  exact ⟨hf, hfint, hfpos, hZ', hlog⟩

end CountRunMass

theorem CountRunMassIdentity.proof : CountRunMassIdentity.Stmt := by
  intro n hn φ hφ 𝒞 h𝒞 L hL he T V hT hV σ C hC hcoef all e v h hA
    H P Dlog W Kc C₀ hH hC₀ hRestore D hD w hw hl hperiod β hβ
    N s hN b b' Y Y' hb hb' hrange hprefix s' p q hp hq
  obtain ⟨hpval, hpint, hppos, hpZ, hplog⟩ :=
    CountRunMass.terminal_mass hn s hL hH hN .plus φ T 𝒞 hT D hD w (max C₀ C)
      (by linarith) hperiod β b Y (fun i hi => (hrange i hi).1) p hp
  obtain ⟨hqval, hqint, hqpos, hqZ, hqlog⟩ :=
    CountRunMass.terminal_mass hn s hL hH hN .minus φ V 𝒞 hV D hD w (max C₀ C)
      (by linarith) hperiod β b' Y' (fun i hi => by
        rw [← (hrange i hi).2.1]
        exact (hrange i hi).1) q hq
  have hbN := (hrange N le_rfl).2.1
  have hvol := (hrange N le_rfl).2.2
  rw [← hbN] at hqval hqint hqpos hqlog
  rw [← hvol] at hqlog
  dsimp only
  exact ⟨fun x => ⟨(hpval x).1, (hqval x).1, (hpval x).2, (hqval x).2⟩,
    hpint, hqint, hppos, hqpos, hpZ, hqZ, _, hplog, hqlog⟩

end SigmaModel

