import YMFlowBridge.Statements.Hessian

/-!
# Proof of T10.2b

The combination `T10_2b.of_parts` of `Statements/Hessian.lean` (proved there in Lean): T10.2b follows from T10.2b1 to T10.2b4.
-/

namespace Bridge.T10_2b

theorem proof (n : ℕ) (h1 : T10_2b1.Stmt n) (h2 : T10_2b2.Stmt) (h3 : T10_2b3.Stmt n) (h4 : T10_2b4.Stmt n) :
    T10_2b.Stmt n :=
  T10_2b.of_parts h1 h2 h3 h4

end Bridge.T10_2b
