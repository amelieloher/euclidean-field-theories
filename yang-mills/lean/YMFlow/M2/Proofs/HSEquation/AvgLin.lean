module

public import YMFlow.M2.Proofs.HSEquation.Support

/-!
# HSEquation, helper: the average `⟨·⟩(V)` is linear on integrable functions
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.HSEquation

open MeasureTheory YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D) (V : Field (Torus (F.side (m + 1))) (SU N))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fine and coarse fields as functions on `Ω`-space. -/
abbrev FF (N : ℕ) (Lf Lc : ℕ+) (E : Type) : Type :=
  Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → E

theorem avgInt_add {g g' : FF N (F.side m) (F.side (m + 1)) E} (hg : M2.AvgIntegrable S g V)
    (hg' : M2.AvgIntegrable S g' V) : M2.AvgIntegrable S (fun A B => g A B + g' A B) V := by
  unfold M2.AvgIntegrable at *
  simp only [smul_add]
  exact hg.add hg'

theorem avgInt_sub {g g' : FF N (F.side m) (F.side (m + 1)) E} (hg : M2.AvgIntegrable S g V)
    (hg' : M2.AvgIntegrable S g' V) : M2.AvgIntegrable S (fun A B => g A B - g' A B) V := by
  unfold M2.AvgIntegrable at *
  simp only [smul_sub]
  exact hg.sub hg'

theorem avgInt_smul (r : ℝ) {g : FF N (F.side m) (F.side (m + 1)) E} (hg : M2.AvgIntegrable S g V) :
    M2.AvgIntegrable S (fun A B => r • g A B) V := by
  unfold M2.AvgIntegrable at *
  simp only [smul_comm _ r]
  exact hg.smul r

theorem avgInt_sum {ι : Type*} (T : Finset ι) {g : ι → FF N (F.side m) (F.side (m + 1)) E}
    (hg : ∀ i ∈ T, M2.AvgIntegrable S (g i) V) : M2.AvgIntegrable S (fun A B => ∑ i ∈ T, g i A B) V := by
  unfold M2.AvgIntegrable at *
  simp only [Finset.smul_sum]
  exact integrable_finsetSum T hg

theorem avgInt_inner (t : Lie N) {g : FF N (F.side m) (F.side (m + 1)) (Lie N)}
    (hg : M2.AvgIntegrable S g V) : M2.AvgIntegrable S (fun A B => inner ℝ t (g A B)) V := by
  unfold M2.AvgIntegrable at *
  simp only [smul_eq_mul, ← inner_smul_right]
  exact hg.const_inner t

theorem avg_add {g g' : FF N (F.side m) (F.side (m + 1)) E} (hg : M2.AvgIntegrable S g V)
    (hg' : M2.AvgIntegrable S g' V) : S.avg (fun A B => g A B + g' A B) V = S.avg g V + S.avg g' V := by
  unfold EventSetting.avg
  simp only [smul_add]
  exact integral_add hg hg'

theorem avg_sub {g g' : FF N (F.side m) (F.side (m + 1)) E} (hg : M2.AvgIntegrable S g V)
    (hg' : M2.AvgIntegrable S g' V) : S.avg (fun A B => g A B - g' A B) V = S.avg g V - S.avg g' V := by
  unfold EventSetting.avg
  simp only [smul_sub]
  exact integral_sub hg hg'

theorem avg_smul (r : ℝ) (g : FF N (F.side m) (F.side (m + 1)) E) :
    S.avg (fun A B => r • g A B) V = r • S.avg g V := by
  unfold EventSetting.avg
  simp only [smul_comm _ r]
  exact integral_smul r _

theorem avg_sum {ι : Type*} (T : Finset ι) {g : ι → FF N (F.side m) (F.side (m + 1)) E}
    (hg : ∀ i ∈ T, M2.AvgIntegrable S (g i) V) :
    S.avg (fun A B => ∑ i ∈ T, g i A B) V = ∑ i ∈ T, S.avg (g i) V := by
  unfold EventSetting.avg
  simp only [Finset.smul_sum]
  exact integral_finsetSum T hg

theorem avg_inner (t : Lie N) {g : FF N (F.side m) (F.side (m + 1)) (Lie N)}
    (hg : M2.AvgIntegrable S g V) : S.avg (fun A B => inner ℝ t (g A B)) V = inner ℝ t (S.avg g V) := by
  unfold EventSetting.avg
  simp only [smul_eq_mul, ← inner_smul_right]
  exact integral_inner hg t

end YMFlow.M2.Proofs.HSEquation
