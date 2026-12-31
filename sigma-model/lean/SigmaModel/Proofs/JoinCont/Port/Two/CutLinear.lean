module

public import SigmaModel.Proofs.JoinCont.Port.Two.PathSupport
public import SigmaModel.Statements.JoinCont.LinearCut

/-! # `JoinContCutLinear`
Combine the reciprocal tail cut with interpolation to the linear profiles
(P2:L4129–4144, C4).

-/

public section

open Set

namespace SigmaModel

namespace JoinContCutLinear

open JoinContExteriorStages (widen_homotopy)

/-- Choose the spatial cutoff before the height, and concatenate the two paths. -/
theorem proof_of (h1 : JoinContCutTail.Stmt) (h2 : JoinContReplaceLinear.Stmt) :
    JoinContCutLinear.Stmt := by
  intro ψ hψ R r α hr hrR hα v hv hcol K hK hreg
  obtain ⟨M, C, hC, h1⟩ := h1 ψ hψ R r hr hrR v hv hcol K hK hreg
  obtain ⟨C', hC', h2⟩ := h2 ψ hψ R r hr hrR v hv hcol K hK hreg
  refine ⟨M, C', 1 + 4 * C / α, hC', by linarith [show 0 < 4 * C / α by positivity], ?_⟩
  intro Q hQ
  have hdiv : 0 < 4 * C / α := by positivity
  have hQ1 : 1 ≤ Q := by linarith
  have hQ' : C * (1 / Q ^ 2) ≤ α / 4 := by
    have : 4 * C / α ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ hα] at this
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨e1, he1, h1⟩ := h1 Q hQ1
  obtain ⟨e2, he2, h2⟩ := h2 Q (α / 2) hQ1 (by positivity)
  refine ⟨min (min e1 e2) (min 1 (α / (4 * C))), by positivity, ?_⟩
  intro η hη hη' y hy
  have a1 : η ≤ e1 := hη'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : η ≤ e2 := hη'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : η ≤ 1 := hη'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : η ≤ α / (4 * C) := hη'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have a5 : C * η ^ 2 ≤ α / 4 := by
    rw [le_div_iff₀ (by positivity)] at a4; nlinarith
  obtain ⟨roots, hcard, hdisk, -, hp⟩ := h1 η hη a1 y hy
  obtain ⟨z, A, w, p, -, -, hA, hw, hp'⟩ := h2 η hη a2 y hy roots hdisk
  have hE := (joinContHomotopyCalculus _ _ _ _ _ _ hp).2.1
  obtain ⟨q, hq⟩ := joinContHomotopyTrans _ _
    (joinContEnergy (joinMobiusInterior v r (y, η)) (joinContDisk R) + α) _ _ _ _ _
    (widen_homotopy hp Subset.rfl (by nlinarith)) (widen_homotopy hp' Subset.rfl (by nlinarith))
  exact ⟨_, z, A, w, q, hcard, hA, hw, hq⟩

end JoinContCutLinear
end SigmaModel
