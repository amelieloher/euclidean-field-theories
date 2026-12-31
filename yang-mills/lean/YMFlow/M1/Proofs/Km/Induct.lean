module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent02

/-!
# The induction over `m` for the class and the symmetries (helper of Km)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow

/-- The class of `K_m`, for constants which depend on `m`. -/
theorem class_all {N : ℕ} {ε : ℝ} (K : Construction N ε) (hF : Fluctuation.Stmt N ε K) (m : ℕ) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (Kseq K.params m) := by
  induction m with
  | zero =>
    exact ⟨etaK0 1, 1, etaK0_pos 1, etaK0_le_one 1 zero_le_one, one_pos,
      curlKern_inClass 1 zero_le_one⟩
  | succ m ih =>
    obtain ⟨η, ν, hη, hη1, hν, hK⟩ := ih
    obtain ⟨c, C, hc, hB⟩ := hF η ν hη hη1 hν
    have h2 := (hB _ hK).2.1
    refine ⟨min c 1, c, lt_min hc one_pos, min_le_right _ _, hc, ?_⟩
    exact Lib.Misc.InClass.mono (lt_min hc one_pos) (min_le_left _ _) le_rfl h2.2.1

/-- The symmetries of `K_m`. -/
theorem symInv_all {N : ℕ} {ε : ℝ} (K : Construction N ε) (hF : Fluctuation.Stmt N ε K) (m : ℕ) :
    (Kseq K.params m).SymInv := by
  induction m with
  | zero => exact fun σ => Lib.Resolvent.curlKern_symInv σ
  | succ m ih =>
    obtain ⟨η, ν, hη, hη1, hν, hK⟩ := class_all K hF m
    obtain ⟨c, C, hc, hB⟩ := hF η ν hη hη1 hν
    exact (hB _ hK).2.2.1.2.2.1 ih

/-- (e.covstep) for `K_m`. -/
theorem covstep_all {N : ℕ} {ε : ℝ} (K : Construction N ε) (hF : Fluctuation.Stmt N ε K) (m : ℕ) :
    ∀ k ∈ kbox, k ≠ 0 → (Kseq K.params (m + 1)).transInv k =
      piK k * (1 + conjSymbol K.b K.r 1 (Kseq K.params m).transInv k) * piK k := by
  obtain ⟨η, ν, hη, hη1, hν, hK⟩ := class_all K hF m
  obtain ⟨c, C, hc, hB⟩ := hF η ν hη hη1 hν
  exact (hB _ hK).2.1.1

end YMFlow.M1.Km
