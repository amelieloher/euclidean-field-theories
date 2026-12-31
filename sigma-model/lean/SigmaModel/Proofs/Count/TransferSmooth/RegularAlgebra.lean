module

public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! # Algebra of tested regular smooth families (L7005–L7021). -/

public section

namespace SigmaModel.CountTransfer

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n r M : ℕ}
  {T : Periods G} {u p A B : ℝ} {F H : TermFamily 𝕜 n G}

/-- Subtraction preserves the locality and smoothness conditions. -/
theorem local_sub (hF : F.IsLocal T r u) (hH : H.IsLocal T r u) :
    (F - H).IsLocal T r u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o P E h
    by_cases hz : F o P E = 0
    · exact hH.supp o P E fun hH0 => h (by simp [Pi.sub_apply, hz, hH0])
    · exact hF.supp o P E hz
  · intro o P E q q' hq
    exact congrArg₂ (· - ·) (hF.isLocal o P E hq) (hH.isLocal o P E hq)
  · intro o P E g q
    exact congrArg₂ (· - ·) (hF.invariant o P E g q) (hH.invariant o P E g q)
  · intro o P E q hq m Z
    exact (hF.smooth o P E q hq m Z).sub (hH.smooth o P E q hq m Z)

/-- Subtraction preserves regularity with the sum of the two budgets. -/
theorem regular_sub (hF : F.IsRegular T r M u p A) (hH : H.IsRegular T r M u p B) :
    (F - H).IsRegular T r M u p (A + B) := by
  obtain ⟨hM, hFL, hFN⟩ := (TermFamily.isRegular_iff T).mp hF
  obtain ⟨_, hHL, hHN⟩ := (TermFamily.isRegular_iff T).mp hH
  exact (TermFamily.isRegular_iff T).mpr ⟨hM, local_sub hFL hHL,
    hFN.sub_of_smooth hHN hFL.smooth hHL.smooth⟩

/-- Lowering the derivative order preserves regularity. -/
theorem regular_order {r' : ℕ} (hr : r' ≤ r) (hu : 0 ≤ u)
    (hF : F.IsRegular T r M u p A) : F.IsRegular T r' M u p A := by
  refine ⟨hF.scale_pos, hF.supp, hF.isLocal, hF.invariant,
    fun o P E q hq m Z => (hF.smooth o P E q hq m Z).of_le (by exact_mod_cast hr), ?_⟩
  obtain ⟨N, hN, hsum⟩ := hF.bound
  exact ⟨N, fun o P E => Tools.jetLe_mono_order (hN o P E) hr hu, hsum⟩

/-- A scalar multiple of a regular smooth family is regular. -/
theorem regular_mul (hF : F.IsRegular T r M u p A) (c : 𝕜) :
    TermFamily.IsRegular (fun o P E q => c * F o P E q) T r M u p (‖c‖ * A) := by
  obtain ⟨hM, hFL, hFN⟩ := (TermFamily.isRegular_iff T).mp hF
  obtain ⟨hL,hB⟩ := TermFamily.const_mul_tested hFL hFN c
  exact (TermFamily.isRegular_iff T).mpr ⟨hM,hL,hB⟩

end SigmaModel.CountTransfer

