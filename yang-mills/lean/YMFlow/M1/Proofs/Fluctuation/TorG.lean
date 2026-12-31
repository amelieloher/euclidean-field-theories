module

public import YMFlow.M1.Proofs.Fluctuation.TorF
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus15

/-!
# Periodic kernels at arbitrary lifts; transposed sums (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem lift_proj_eq (L : ℕ+) (x : Pt ℤ) : liftPt (proj L x) = x + (L : ℤ) • (-Lib.Misc.qof L x) := by
  have h := Lib.Torus.eq_lift_add L x
  unfold Lib.Misc.qof
  rw [smul_neg]
  exact eq_add_neg_of_add_eq h.symm

/-- A kernel between links of `ℤ⁴` invariant under the simultaneous translations by `L₁ q`, `L₂ q`. -/
def PerInv (L₁ L₂ : ℕ+) (K : Link ℤ → Link ℤ → ℝ) : Prop :=
  ∀ (q : Pt ℤ) (e f : Link ℤ), K (e.1 + (L₁ : ℤ) • q, e.2) (f.1 + (L₂ : ℤ) • q, f.2) = K e f

/-- The periodic kernel at arbitrary lifts. -/
theorem perKern_proj {L₁ L₂ : ℕ+} {K : Link ℤ → Link ℤ → ℝ} (hK : PerInv L₁ L₂ K) (e f : Link ℤ) :
    perKern L₁ L₂ K (projLink L₁ e) (projLink L₂ f) = ∑' v : Pt ℤ, K e (f.1 + (L₂ : ℤ) • v, f.2) := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  rw [perKern_eq_tsum_translates]
  simp only [liftLink, projLink]
  rw [lift_proj_eq L₁ e1]
  rw [lift_proj_eq L₂ f1, ← (Equiv.addRight (Lib.Misc.qof L₂ f1 - Lib.Misc.qof L₁ e1)).tsum_eq]
  refine tsum_congr fun v => ?_
  have h := hK (Lib.Misc.qof L₁ e1) (e1 + (L₁ : ℤ) • -Lib.Misc.qof L₁ e1, e2)
    (f1 + (L₂ : ℤ) • -Lib.Misc.qof L₂ f1 + (L₂ : ℤ) • (v + (Lib.Misc.qof L₂ f1 - Lib.Misc.qof L₁ e1)), f2)
  simp only [Equiv.coe_addRight]
  rw [← h]
  congr 2
  · simp only [smul_neg]; abel
  · simp only [smul_add, smul_sub, smul_neg]; abel

end YMFlow.M1.Fluctuation
