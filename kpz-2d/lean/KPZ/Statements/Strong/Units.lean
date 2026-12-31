module

public import KPZ.Defs.Strong.Units
public import KPZ.Statements.Window

/-!
# Paper 2: the parameters in units of `R_*` lie in the windows

Source: `paper-strong/sections/02-setting.tex:5–14`.
-/

@[expose] public section

namespace KPZ.Strong

/-- **The windows in units of `R_*`.**

Paper 2, `02-setting.tex:11`: "The difference in (e.window) is `(2π)⁻¹ log(ε e^{2π/v})`, so the
condition says that the length `ε e^{2π/v}` ... is of order one. In units of `R_*` it is equal to
one, and (e.window) holds with `V' = max(V,1)`." (e.window) (`02-setting.tex:8–10`) is
`TwoSidedWindow V' ε v` and (e.window.one) (`:12–14`) is `Window V' ε v`
(`Statements/Window.lean`).

Lean form: for every `V > 0` and `0 < v ≤ V`, the pair `(e^{-2π/v}, v)` lies in
`TwoSidedWindow (max V 1)`, hence in `Window (max V 1)`; and `1 ≤ max V 1`, the condition
`V' ≥ 1` of the paper. -/
def StarWindow.Stmt : Prop :=
  ∀ V v : ℝ, 0 < v → v ≤ V →
    1 ≤ max V 1 ∧ TwoSidedWindow (max V 1) (starCutoff v) v ∧ Window (max V 1) (starCutoff v) v

end KPZ.Strong
