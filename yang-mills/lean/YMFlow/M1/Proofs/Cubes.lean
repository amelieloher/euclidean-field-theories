module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Facts
import YMFlow.M1.Proofs.Cubes.Final

/-!
# Statement 5.8 (Cubes)

(e.additive) is `additive_flow` (the rows of Statement 5.6, the mean value bound with the logarithm of
Statement 2.8, and the counting of the depths of the links); (e.glue) is `glue_flow` (independence of the
cubes under the product Haar measure, the face classes, `H - S` constant on small fields).
-/

public section

namespace YMFlow.M1.Cubes

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Rows.Stmt N ε K) →
    _root_.YMFlow.Cubes.Stmt N ε K := by
  intro N ε K hHaar hSU hRows
  obtain ⟨⟨-, hright, hinvH⟩, -, -⟩ := hHaar
  have hN2 := K.two_le_N
  obtain ⟨hprod, hconj, hinv, -, ⟨Clog, hClog, hlog⟩, -, cb, hcb, -, hball⟩ := hSU hN2
  obtain ⟨Cr0, hrows⟩ := rowsAt_of hRows
  have hN : 0 < N := by omega
  have hCr : 0 ≤ max Cr0 0 := le_max_right _ _
  have hA : 0 ≤ Clog * max Cr0 0 := mul_nonneg hClog.le hCr
  have hD := glueD_nonneg N cb K.c
  refine ⟨130 * Clog * max Cr0 0 * 96 + 128 * glueD N cb K.c + 1, by nlinarith, ?_⟩
  intro F m hm hm1 R hR hRL
  dsimp only
  have hr := rowsAt_mono (hrows F m hm hm1)
  have hS := S_continuous hlog hClog.le hN F m hm hCr hr
  have hb := βs_pos F m hm
  have hadd := additive_flow hlog hClog.le F m hm hCr hr hR hRL
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hx : 0 ≤ F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R := by positivity
  have key : (130 * Clog * max Cr0 0 * 96 + 128 * glueD N cb K.c + 1) * F.βs m *
      (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R =
      130 * Clog * max Cr0 0 * 96 * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R +
      128 * glueD N cb K.c * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R +
      F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R := by ring
  have hDx : 0 ≤ 128 * glueD N cb K.c * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R := by
    have : 128 * glueD N cb K.c * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R =
        128 * glueD N cb K.c * (F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R) := by ring
    rw [this]; positivity
  refine ⟨fun U => (hadd U).trans ?_, ?_⟩
  · rw [key]; linarith
  · have hg := glue_flow hN hprod hconj hinv hright hinvH hcb hball F m hm hS hR hRL hadd
    rw [key]; linarith

end YMFlow.M1.Cubes
