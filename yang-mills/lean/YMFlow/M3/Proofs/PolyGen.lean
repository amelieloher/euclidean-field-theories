module

public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Frames
public import YMFlow.M3.Proofs.PolyGen.Sc

/-!
# l.polygen (Lemma B.10): `ℳ̇` is a polynomial generator

`(ℳ̇,1)` is a pair symmetric kernel (helper Pair: the magnetic phase, the colour, the inversion and the growth,
from the explicit form of `ℳ̇`); (e.polygen) holds coefficient by coefficient (helper Gen: the products with `𝒟`
are finite, and the four terms `±E(Rt)P(p,q)(t)` give `polygenRHS`); `ℳ̇𝒦` converges absolutely (helper Kc: `𝒦` is
symmetric and dominated with polynomial weights) and vanishes (helpers Af, Pp, Dd, Sc: the weights of `ℳ̇` are
polynomials in `m'' - m_e`, whose moments against `[tʲ]Φ` are those of the symbols of x.spin at `k = 0`, helper Mom).
-/

public section

namespace YMFlow.M3.Proofs.PolyGen

open YMFlow YMFlow.LocalTerms YMFlow.M3

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M3.Spin.Stmt N ε K) →
    _root_.YMFlow.M3.PolyGen.Stmt N ε K := by
  intro N ε K hS q hq Fd X hX
  obtain ⟨C, hC⟩ := hS q hq Fd
  have hX1 : ‖X‖ ≤ 1 := hX.le
  have h := hC X hX1
  dsimp only at h
  obtain ⟨_, _, _, _, hsym⟩ := h
  have H0 : ∀ f, Lib.Series.MomH0 (Fd.Winf 0).toLocalTerms X f := fun f i' β γ =>
    Lib.Series.moments0 _ hX1 i' f β γ (fun m k hk => (hsym f i' β γ m k hk).1)
  have H1 : ∀ f, Lib.Series.MomH1 (Fd.Winf 0).toLocalTerms X f := fun f i' β γ =>
    Lib.Series.moments1 _ hX1 i' f β γ (fun m k hk => (hsym f i' β γ m k hk).2.1)
  exact ⟨Lib.Critical.Mdot_pairSymm X, Lib.Critical.mulSummable_MK _ hX1, MK_zero _ hX1 H0 H1, Lib.Critical.polygen_eq X⟩

end YMFlow.M3.Proofs.PolyGen
