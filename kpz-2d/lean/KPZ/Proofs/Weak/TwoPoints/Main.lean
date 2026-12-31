module

public import KPZ.Statements.Weak.TwoPoints
import KPZ.Proofs.Weak.TwoPoints
import KPZ.Proofs.Weak.TwoPoints.FixedCutoff
import KPZ.Proofs.Weak.TwoPoints.Limit

/-!
# Remark 6.7 of paper 1 (two positions)

Source: `paper-weak/sections/06-expansion.tex:363-373` (claim at `:70-77`, (e.ex.a) at `:72-75`).

The remark from its two steps (`KPZ.Weak.twoPoints_of_steps`): the first-order coefficient at fixed cutoff and torus
(`KPZ.Weak.twoPoints_fixedCutoff`) and its limit (`KPZ.Weak.twoPoints_limit`).
-/

namespace KPZ.Weak

/-- **Remark 6.7 of paper 1**: the first-order coefficient of `E[m₁^{⊗2}]` has the density `p₁(y)p₁(z)a(y,z)`. -/
public theorem twoPoints : TwoPoints.Stmt :=
  twoPoints_of_steps twoPoints_fixedCutoff twoPoints_limit

end KPZ.Weak
