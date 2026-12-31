module

public import SigmaModel.Proofs.Exp.Marginals.Mean

/-!
# RegionMarginals
The fixed sites, draws, affine means and covariance marginals agree under a regional
restriction containing the supports (L1471, L1501–L1505).
-/

public section

namespace SigmaModel

open ExpMarginals Bg.Polymer

private theorem side_scale {X : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ} {k : ℕ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : Real.exp (500 * (L : ℝ) + 1) ≤ H)
    (hX : X.IsRegular Cl n L σ a W Kc P H k) : 100 * (X.g.side : ℝ) ≤ X.M := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
  have hheight : H ≤ stepH n L H k := le_add_of_nonneg_right (by positivity)
  have hlog := Real.log_le_log (Real.exp_pos (500 * (L : ℝ) + 1)) (hH.trans hheight)
  rw [Real.log_exp] at hlog
  have hM : Real.log (stepH n L H k) ^ 2 ≤ X.M := by
    rw [hX.scaleM.1,stepM]
    exact Nat.le_ceil _
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX.side with he | he
    · rw [he]
      linarith
    · rw [he]
      push_cast
      rfl
  nlinarith [mul_nonneg (show 0 ≤ Real.log (stepH n L H k) - 1 by linarith)
    (show 0 ≤ Real.log (stepH n L H k) by linarith)]

theorem RegionMarginals.proof : RegionMarginals.Stmt := by
  intro n Cl hn hCl
  refine ⟨0,2,0,fun L hL σ a => ⟨1,le_rfl,fun W hW =>
    ⟨1,le_rfl,fun Kc hKc => ⟨1,le_rfl,fun P hP => ?_⟩⟩⟩⟩
  refine ⟨Real.exp (500 * (L : ℝ) + 1),?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ hData hR
  subst X₀
  obtain ⟨ε,κ₀,C₀,_,hKer,_⟩ := hX.kernels
  have hg := hKer.grid.lawful
  have hc := hR.coarse
  have hM := side_scale hn hL hH hX
  intro B C S m hValid hB
  have hf := fixed_eq X hg hc hM hB
  refine ⟨hf,drawn_eq X hg hc hM hB,?_⟩
  intro U hU
  refine ⟨?_,?_⟩
  · intro x hx
    have hd : X.T.dist x x ≤ X.M / 2 := by
      have hd : X.T.dist x x ≤ 0 := by
        simpa [euclNorm] using ObsTorus.dist_le X.T (x := x) (y := x) (z := 0) (by simp)
      exact hd.trans (by positivity)
    exact ⟨free_near X hg hc hM hB hU hx hd m,
      fun V q => mu_local X hg hc hKer.step.2.2.1 hM hB hU hx m V q hf⟩
  · intro x hx y hy
    exact cov_local X hg hc hM hB hU hx hy m

end SigmaModel
