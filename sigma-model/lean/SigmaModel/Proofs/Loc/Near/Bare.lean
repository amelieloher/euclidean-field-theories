module

public import SigmaModel.Statements.Loc.Derivatives
public import SigmaModel.Proofs.Loc.PrefixExtension.BareDensity

/-! Level-zero cancellation for `LocDerivativeNear` (L2858–L2864 and L2876). -/

public section

namespace SigmaModel.LocNear

theorem bare_word_eq_zero {n : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (w : LocWord (X.Grp 0) n) (hw : 1 ≤ w.length)
    (q : Config (X.Grp 0) n) :
    locWordDeriv w (fun q' => X.locAction g b β 0 q' - periodEnergy (X.per 0).proj β q') q =
      0 := by
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := (LocBareDensity.proof n hn X g b β q).1
  have he (p : Config (X.Grp 0) n) :
      X.locAction g b β 0 p - periodEnergy (X.per 0).proj β p = Real.log Z := by
    have h := (LocBareDensity.proof n hn X g b β p).2
    change Real.exp (-periodEnergy (X.per 0).proj β p) =
      Z * Real.exp (-X.locAction g b β 0 p) at h
    rw [← Real.exp_log hZ, ← Real.exp_add] at h
    linarith [Real.exp_injective h]
  simp only [locWordDeriv, he]
  rw [iteratedFDeriv_const_of_ne (by omega : w.length ≠ 0)]
  rfl

end SigmaModel.LocNear
