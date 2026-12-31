import YMFlowBridge.Assembly

/-!
# Proof of T11

The assembly `Bridge.bridge` of `Assembly.lean` (proved there in Lean) from the statements it uses, for every `n`.
-/

namespace Bridge.T11

theorem proof (h0b : T0b.Stmt) (h1 : ∀ n, T1.Stmt n) (h2 : ∀ n, T2.Stmt n) (h3 : ∀ n, T3.Stmt n) (h7 : ∀ n, T7.Stmt n)
    (h9 : ∀ n, T9.Stmt n) (h9f : ∀ n, T9F.Stmt n) (h10 : ∀ n, T10.Stmt n) (hw : ∀ n, TW.Stmt n) : T11.Stmt :=
  bridge fun n => ⟨h0b, h1 n, h2 n, h3 n, h7 n, h9 n, h9f n, h10 n, hw n⟩

end Bridge.T11
