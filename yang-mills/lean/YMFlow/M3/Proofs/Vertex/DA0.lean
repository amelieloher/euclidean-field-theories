module

public import YMFlow.Lib.Taylor.PI1

/-!
# l.vertex, helper: `𝒟(A)φ` and its first derivative at `A = 0`, `t = 0`

At `t = 0` the transports are `1` and `U^{(0)} = 1`, so `(𝒟(A)φ)_k = w_{(φ(k₋),φ(k₊))}(A_k)` for small `A_k` (`transDA_zero_t`). Hence
`⟨u_γ,(𝒟(0)φ)_k⟩ = ⟨u_γ,φ(k₊) - φ(k₋)⟩` and `∂_{(e,Y)}⟨u_γ,(𝒟(·)φ)_k⟩ = ½ 1[k=e] ⟨u_γ,[Y,φ(k₋)+φ(k₊)]⟩`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

namespace YMFlow.M3.Proofs.Vertex

open YMFlow

variable {N : ℕ}

theorem Gd_nil (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) :
    Lib.Taylor.Gd X 0 x Z k γ [] = inner ℝ (lieBasis N γ) ((Lib.Taylor.endsZ x Z k).2 - (Lib.Taylor.endsZ x Z k).1) := by
  unfold Lib.Taylor.Gd
  rw [Lib.Taylor.dD_nil, Lib.Taylor.transDA_zero_t X x Z 0 k (Lib.Taylor.eventually_good (N := N)).self_of_nhds]
  exact congrArg _ (Lib.Taylor.ww_at_zero _)

end YMFlow.M3.Proofs.Vertex
