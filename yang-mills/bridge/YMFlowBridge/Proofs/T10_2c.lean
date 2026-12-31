import YMFlowBridge.Statements.Admissible

/-!
# Proof of T10.2c

The combination `T10_2c.of_parts` of `Statements/Admissible.lean` (proved there in Lean): T10.2c follows from T10.2c1 and T10.2c2.
-/

namespace Bridge.T10_2c

theorem proof (n : ℕ) (h1 : T10_2c1.Stmt n) (h2 : T10_2c2.Stmt) : T10_2c.Stmt n :=
  T10_2c.of_parts h1 h2

end Bridge.T10_2c
