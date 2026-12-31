module

public import YMFlow.M1.Proofs.Stability.Final2
public import YMFlow.M1.Proofs.Stability.Third
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc13

public section

namespace YMFlow.M1.Stability

open YMFlow
open YMFlow.Stability (epsI accum Body)

/-- Statement 4.13 (Stability). The resolvent identity for the transverse inverses (`transDiff_perp`,
`delta_bound`) gives `|C̃_{i+1} - C_{(K̃_i)'}| ≤ Cε_i`; (e.covstep) of Statement 4.9(ii) for the two sequences and
the composition law of the conjugated symbols (`conj_succ`, `sandwich`) give
`C̃_m - C_m = Σ_{i<m} Π conj_{m-1-i}(C̃_{i+1} - C_{(K̃_i)'}) Π` (`induct_transInv`), bounded by (e.conj) of
Statement 4.5; then `K̂̃_m - K̂_m = -K̂̃_m (C̃_m - C_m) K̂_m` with `|K̂| ≤ C|k|²` (Statement 4.4, `symbolK_mnorm_le`).
The kernel is bounded by Fourier inversion (`kernel_le_of_symbol`), and the last clause is Statement 4.6. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧ _root_.YMFlow.Facts.LaplacianStmt) → (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Symbols.Stmt N ε K) → (_root_.YMFlow.Quadratic.Stmt) → (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.KmStrip.Stmt N ε K) → _root_.YMFlow.Stability.Stmt N ε K := by
  intro N ε K hF hL hSym hQ hFl hKm η ν hη hη1 hν
  obtain ⟨-, hL1, hLap⟩ := hF
  obtain ⟨cS, CS, hcS, hCS, hSy⟩ := hSym
  obtain ⟨c0, ν0, C0, hc0, hc01, hν0, hKs⟩ := hKm
  obtain ⟨c1, C1, hc1, hFl1⟩ := hFl η ν hη hη1 hν
  obtain ⟨c2, C2, hc2, hFl2⟩ := hFl c0 ν0 hc0 hc01 hν0
  obtain ⟨CQ, hCQ, hq⟩ := hQ.1
  have hClass : ∀ m, InClass c0 ν0 (Kseq K.params m) := fun m => (hKs m).1
  have hKb : ∀ m (e e' : Link ℤ), |Kseq K.params m e e'| ≤ C0 * Real.exp (-(3 * ν0 * (ldist e e' : ℝ))) :=
    fun m => (hKs m).2
  have hC : ∀ j, Symbols.Conj K.params.b K.params.r j CS := fun j => (hSy j).2.2.1
  have hP : Symbols.Proj K.params.b K.params.r 1 := (hSy 1).2.2.2.1
  set θ : ℝ := min c0 c1 with hθdef
  set μ : ℝ := min ν0 c1 with hμdef
  have hθ : 0 < θ := lt_min hc0 hc1
  have hμ : 0 < μ := lt_min hν0 hc1
  set B : ℝ := Bconst η ν c0 ν0 θ CS with hBdef
  have hB0 : 0 ≤ B := Bconst_nonneg hη hν hc0 hν0 hθ hCS
  refine ⟨min ν (3 * ν0), B + B * (2 * Real.pi) ^ 4 + η⁻¹ + |C0| + CQ + 1, lt_min hν (by positivity), ?_, ?_⟩
  · positivity
  intro m0 Kt hKt0 hKt
  have hD : CoreData K.params η ν c0 ν0 θ μ m0 Kt := by
    refine ⟨K.b_odd, hP, ?_, hKt, hClass, ?_, ?_, ?_⟩
    · rw [hKt0]; rfl
    · intro i hi
      rcases i with _ | i
      · have h0 : Kt 0 = Kseq K.params 0 := by rw [hKt0]; rfl
        rw [h0]
        exact Lib.Misc.cls_mono (hClass 1) hθ (min_le_left _ _) (min_le_left _ _)
      · exact Lib.Misc.cls_mono (hFl1 (Kt (i + 1)) (hKt (i + 1) (by omega) hi.le)).2.1.2.1 hθ (min_le_right _ _)
          (min_le_right _ _)
    · intro i hi k hk hk0
      rcases i with _ | i
      · have h0 : Kt 0 = Kseq K.params 0 := by rw [hKt0]; rfl
        rw [h0]
        exact (hFl2 (Kseq K.params 0) (hClass 0)).2.1.1 k hk hk0
      · exact (hFl1 (Kt (i + 1)) (hKt (i + 1) (by omega) hi.le)).2.1.1 k hk hk0
    · intro i k hk hk0
      exact (hFl2 (Kseq K.params i) (hClass i)).2.1.1 k hk hk0
  have hCpos : 0 < B + B * (2 * Real.pi) ^ 4 + η⁻¹ + |C0| + CQ + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro m hm k
    refine clause1 hL hLap hD hη hν hc0 hν0 hθ hμ hCS hC ?_ hCpos hm k
    have : 0 ≤ B * (2 * Real.pi) ^ 4 := by positivity
    linarith [abs_nonneg C0, inv_nonneg.2 hη.le, hCQ]
  · intro m hm e e'
    refine clause2 hL hLap hL1 hD hη hν hc0 hν0 hθ hμ hCS hC hKb ?_ ?_ (min_le_left _ _)
      (le_trans (min_le_right _ _) (by linarith)) hCpos hm e e'
    · linarith [abs_nonneg C0, inv_nonneg.2 hη.le, hCQ]
    · linarith [le_abs_self C0, hB0, mul_nonneg hB0 (by positivity : 0 ≤ (2 * Real.pi) ^ 4), hCQ]
  · intro i hi hs1 hs2 hmax
    have h := third_clause CQ hCQ hq (hKt (i + 1) (by omega) (by omega)) (hD.clsY i hi) hη hθ hs1 hs2 hmax
    refine h.trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : 0 ≤ B * (2 * Real.pi) ^ 4 := by positivity
    linarith [abs_nonneg C0, inv_nonneg.2 hη.le]

end YMFlow.M1.Stability
