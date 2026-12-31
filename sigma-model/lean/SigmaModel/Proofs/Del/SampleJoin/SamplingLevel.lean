module

public import SigmaModel.Proofs.Del.SampleJoin.PatchWindow
public import SigmaModel.Statements.Del.Refinement

/-!
# Actual level and energy for DelSampleJoin

These are the fixed level data across the D3 and D4 increment comparisons
and the concatenation in P2:L4505–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Stiff Compact

structure SamplingLevel {L : ℕ} (r : Rules 3 L) where
  H : ℝ
  β : ℝ
  R : ℕ
  hs : (r.schedule H β R).Valid
  chain : Chain (r.schedule H β R) hs
  valid : r.ChainValid chain
  i : Fin ((r.schedule H β R).J + 1)

namespace SamplingLevel

variable {L : ℕ} {r : Rules 3 L}

@[expose] noncomputable def side (J : SamplingLevel r) : ℕ :=
  (r.schedule J.H J.β J.R).sideAt false J.i

instance (J : SamplingLevel r) : NeZero J.side :=
  (r.schedule J.H J.β J.R).levelNeZero J.hs false J.i

@[expose] noncomputable def energy (J : SamplingLevel r) : Spins J.side 3 → ℝ :=
  spinEnergy r.t ((J.chain.laws false).U J.i)

@[expose] def stiffness (J : SamplingLevel r) : ℝ := J.chain.b J.i.val

theorem le_stiffness (J : SamplingLevel r) : J.H ≤ J.stiffness :=
  J.valid.2.2.2.1.2.2.1 J.i.val (Nat.le_of_lt_succ J.i.isLt)

end SamplingLevel
end SigmaModel.DelSampleJoin
