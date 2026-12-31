module

public import Phi44.Defs.S7.Reference
public import Phi44.Defs.S8a.StepObjects

/-!
# Background: `J_{i,m} = J_i ⋯ J_{m-1}` (paper line 608)

`condMean b i m N ν t = J_{i,m}` is defined by the closed formula of line 675 (`Defs/Reference`); the paper defines
`J_{i,m} = J_i ⋯ J_{m-1}`, `J_{m,m} = I` (line 608). This file states that the two agree. The sides of the tori are equal only
propositionally (`b^(k-i) * (b^(m-k) * N) = b^(m-i) * N`), so sites are transported by `siteCast` (`S8a/StepObjects`).
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Background** (paper line 608: "`J_{i,m} = J_i ⋯ J_{m-1}` and `J_{m,m} = I`"; used at lines 1665 and 2130:
`J_{0,m+1} = J_{0,m} J_m`; 3666–3676: `J_{0,i} = J_{0,m} J_{m,i}` and `J_{m,2m}`; 1905, 3802: `e.profile` with `m - i = 1`
applied to `J_m`). Not a numbered statement. For odd `b`, `ν, t > 0`, in the chain whose mass at level `m` (side `N`) is `t`:
* (composition) for `i ≤ k ≤ m`, `J_{i,m} = J_{i,k} J_{k,m}`, where `J_{i,k}` belongs to the same chain, whose mass at level `k`
  (side `b^(m-k) N`) is `b^{2(k-m)} t = t/(b^(m-k))²`;
* (`J_{m,m} = I`) `J_{m,m}` is the identity;
* (the link) `J_m = refJ b m N ν t`, the matrix `Γ_m T*` at level `m` (side `b N`) with mass `t` there, is `J_{m,m+1}` of the
  chain whose mass at level `m + 1` is `b² t`.
Proof: `C_i T^{(k-i)*} C_k⁻¹ · C_k T^{(m-k)*} C_m⁻¹ = C_i T^{(m-i)*} C_m⁻¹`, as `T_{b^{m-k}} T_{b^{k-i}} = T_{b^{m-i}}`
for odd `b`
(the blocks nest) and the masses at level `i` agree; the link is the third identity of `ReferenceChain.Stmt`. -/
def ReferenceChain.compose.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N] (ν t : ℝ), 0 < ν → 0 < t →
    (∀ (i k m : ℕ) (hik : i ≤ k) (hkm : k ≤ m) (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
      condMean b i m N ν t x y =
        ∑ z : TorusSite (b ^ (m - k) * N),
          condMean b i k (b ^ (m - k) * N) ν (t / ((b : ℝ) ^ (m - k)) ^ 2)
              ((siteCast (by rw [← mul_assoc, ← pow_add, show k - i + (m - k) = m - i by omega])).symm x) z *
            condMean b k m N ν t z y) ∧
    (∀ (m : ℕ) (x y : TorusSite N),
      condMean b m m N ν t (siteCast (by simp) x) y = if x = y then 1 else 0) ∧
    ∀ (m : ℕ) (x : TorusSite (b * N)) (y : TorusSite N),
      refJ b m N ν t x y = condMean b m (m + 1) N ν ((b : ℝ) ^ 2 * t) (siteCast (by simp) x) y

end Phi44
