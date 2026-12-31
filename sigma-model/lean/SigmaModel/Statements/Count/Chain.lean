module

public import SigmaModel.Statements.Count.Runs
public import SigmaModel.Statements.Count.Common

/-! # The run periods at the constant of the prefix admit the whole chain (finding 17) -/

@[expose] public section

open scoped Matrix

namespace SigmaModel

theorem mem_periodLattice_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (x : Lattice) :
    x ∈ Bg.periodLattice (A * B) ↔ ∃ Y ∈ Bg.periodLattice B, x = A *ᵥ Y := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨B *ᵥ z, ⟨z, rfl⟩, by simp [Matrix.mulVec_mulVec]⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by simp [Matrix.mulVec_mulVec]⟩

theorem countGrid_norm (g : CountGridKind) (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) :
    euclNorm ((g.grid φ L 0).mat *ᵥ Y) = (g.grid φ L 0).side * euclNorm Y := by
  set G := g.grid φ L 0
  have h0 : (G.mat *ᵥ Y) 0 = G.re * Y 0 - G.im * Y 1 := by
    simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : (G.mat *ᵥ Y) 1 = G.im * Y 0 + G.re * Y 1 := by
    simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs : ((G.re : ℝ)) ^ 2 + (G.im : ℝ) ^ 2 = (G.side : ℝ) ^ 2 := by
    cases g <;> simp [G, CountGridKind.grid, ordinaryGrid, inclinedGrid, reflectedInclinedGrid,
      StepGrid.swapGrid] <;> ring
  unfold euclNorm
  rw [h0, h1, ← Real.sqrt_sq (Nat.cast_nonneg G.side : (0 : ℝ) ≤ G.side),
    ← Real.sqrt_mul (sq_nonneg _), ← hs]
  push_cast
  ring_nf

theorem countChain_admitted {n L N : ℕ} {φ : ℝ → ℝ} {H P Dlog C w : ℝ} (hL : 0 < L)
    {D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det ≠ 0) (hN : 1 ≤ N) (hw : 0 ≤ w)
    (h : CountRunPeriods (n := n) φ L H C D w) (g : CountGridKind) :
    (countLatticeChain g φ L N D hL hD).IsAdmitted (g.grid φ L)
      (⟨L, H, P, Dlog, N⟩ : StepScales n) C N := by
  have hcomp : (countLatticeChain g φ L N D hL hD).IsCompatible (g.grid φ L) N := by
    let _ (i : ℕ) :
        Finite (Lattice ⧸ Bg.periodLattice (countPeriodMatrix (g.grid φ L 0) L N D i)) :=
      countPeriodFinite _ (countPeriodMatrix_det _ N D hL (countGridMat_det_ne_zero g φ hL) hD i)
    refine latticeChain_isCompatible
      (fun i => Bg.periodLattice (countPeriodMatrix (g.grid φ L 0) L N D i)) (g.grid φ L) N
      fun i hi x => ?_
    cases i with
    | zero =>
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      exact mem_periodLattice_mul (g.grid φ L 0).mat _ x
    | succ i =>
      rw [← mem_periodLattice_mul]
      suffices h : countPeriodMatrix (g.grid φ L 0) L N D (i + 1) =
          (g.grid φ L (i + 1)).mat * countPeriodMatrix (g.grid φ L 0) L N D (i + 2) by rw [← h]
      change ((L : ℤ) ^ (N - (i + 1))) • D =
        (ordinaryGrid φ L).mat * (((L : ℤ) ^ (N - (i + 2))) • D)
      have hm : (ordinaryGrid φ L).mat = (L : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [ordinaryGrid, StepGrid.mat]
      rw [hm, smul_mul_smul_comm, one_mul, ← pow_succ', show N - (i + 2) + 1 = N - (i + 1) by omega]
  refine ⟨le_rfl, hcomp, fun i hi => ?_⟩
  cases i with
  | succ i => exact (h (N - (i + 1))).1.mono (h (N - (i + 1))).2.1
  | zero =>
    have h1 : ((countLatticeChain g φ L N D hL hD).per 1).Long ((L : ℝ) ^ (N - 1) * w) :=
      (h (N - 1)).1
    have hs : L ≤ (g.grid φ L 0).side := by
      cases g <;> simp [CountGridKind.grid, ordinaryGrid, inclinedGrid, reflectedInclinedGrid,
        StepGrid.swapGrid] <;> omega
    have h2 : ((countLatticeChain g φ L N D hL hD).per 0).Long
        ((g.grid φ L 0).side * ((L : ℝ) ^ (N - 1) * w)) := by
      intro z hz hp
      obtain ⟨Y, hY, rfl⟩ := (hcomp 0 hN z).mp hp
      rw [countGrid_norm]
      exact mul_le_mul_of_nonneg_left (h1 Y (fun h0 => hz (by simp [h0])) hY) (Nat.cast_nonneg _)
    refine h2.mono ((h N).2.1.trans ?_)
    have h3 : (L : ℝ) ≤ (g.grid φ L 0).side := by exact_mod_cast hs
    calc (L : ℝ) ^ N * w = L * ((L : ℝ) ^ (N - 1) * w) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- `CountCommonIndices` for one choice of `H`, `C` is `CountRunGeometry` with the level zero: the
two statements repeat each other. -/
theorem countCommonIndices_of_geometry (h : CountRunGeometry.Stmt) : CountCommonIndices.Stmt := by
  intro n L hn hL φ hφ C H hC hH
  obtain ⟨w, hw, h⟩ := h n L hn hL φ hφ H (max C 3) hH (le_max_right _ _)
  refine ⟨w, hw, fun N hN D hD hl g P Dlog => ?_⟩
  have h' := countChain_admitted (P := P) (Dlog := Dlog) (zero_lt_two.trans_le hL) hD hN
    (by linarith) (h D hD hl) g
  exact ⟨h'.le, h'.compatible, fun i hi => (h'.long i hi).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩

end SigmaModel
