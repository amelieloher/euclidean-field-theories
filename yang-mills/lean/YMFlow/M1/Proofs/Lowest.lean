module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.Lowest.Const
public import YMFlow.M1.Proofs.Lowest.Eval
public import YMFlow.M1.Proofs.Lowest.Flat
public import YMFlow.M1.Proofs.Lowest.Gauge

/-!
# Statement 2.20 (s:lowest): the lowest Taylor form of a gauge invariant function

Proof of `YMFlow.Lowest.Stmt` (note:527-536). Differences from the
note: the logarithm of the product `exp(τφ_x) exp(B_e) exp(-τφ_y)` is taken with a local inverse of the
matrix exponential built from the inverse function theorem (`Lowest/Log.lean`, `Lowest/LogPath.lean`),
and the homogeneity-and-polarization argument of the note is replaced by differentiating the identity
`Df(B)(ξ B) = 0` (`Lowest/Gauge.lean`, `Lowest/Flat.lean`), which gives the multilinear statement at once.
-/

public section

namespace YMFlow.M1.Lowest

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Mixed.Stmt N) → (_root_.YMFlow.Commutant.Stmt N) →
    _root_.YMFlow.Lowest.Stmt N := by
  intro N _ hC X F hDep hCk hGI
  refine ⟨derivForm_one_eq_zero hC X F hDep hCk hGI, ?_⟩
  intro k hk hlow A i φ
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨ξ, hξs, hξ0, hξid⟩ := exists_vector_field X F hDep hCk hGI (fun x => -φ x)
  rw [evalFin_derivForm]
  have hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (chart F X 1) 0 :=
    (hCk 1).of_le (by exact_mod_cast le_top)
  have hξ : ContDiffAt ℝ (n : WithTop ℕ∞) ξ 0 := hξs.of_le (by exact_mod_cast le_top)
  have hflat : ∀ j, 1 ≤ j → j ≤ n → iteratedFDeriv ℝ j (chart F X 1) 0 = 0 := fun j hj hjn =>
    derivX_eq_zero_of_derivForm F X (hlow j hj (by omega))
  refine iteratedFDeriv_eq_zero_of_flat hf hξ hξid hflat i _ ?_
  rw [hξ0]
  funext e
  simp only [Function.update_self, gradFin_apply, grad, Link.tgt]
  abel

end YMFlow.M1.Lowest
