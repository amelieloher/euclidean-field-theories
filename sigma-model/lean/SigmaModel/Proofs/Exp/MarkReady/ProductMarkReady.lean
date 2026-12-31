module

public import SigmaModel.Statements.Exp.ProductStages
public import SigmaModel.Statements.Step.Assembly

/-!
# Eligibility for the finite mark expansion

`ProductMarkReady.Stmt` (L1306–L1311, L1485–L1497).
The positive step scales and regular input root give the density guard.
-/

public section

namespace SigmaModel

namespace MarkReady

private theorem stepU_pos {n L k : ℕ} {H P : ℝ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (hH : 2 ≤ H) : 0 < stepU n L H P k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL'))
      (by positivity)
  have hs : 2 ≤ stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  unfold stepU stepP
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
    (Real.sqrt_pos.2 (by linarith))

private theorem grid_guard {X : StepData} {Cl : StepClass} {n L k : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ}
    (hCl : Cl.IsValid) (hX : X.IsRegular Cl n L σ a W Kc P H k)
    (hb : 0 < X.b) (hu : 0 < X.u) :
    X.g.IsRegular Cl.A ∧ DensityGuard X.S X.lvl X.sym X.b X.u X.poly := by
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  refine ⟨hO.grid, ⟨hb, hu, ?_, ?_, ⟨σ, a, hX.coef⟩, ?_⟩⟩
  · rw [hS]
    exact hCl.radius_pos
  · rcases hX.sym with h | h
    · rw [h]
      exact Finset.univ_nonempty
    · rw [h]
      exact ⟨(false, false, false), by simp [turnCodes]⟩
  · intro μ
    rw [hS]
    exact hO.root.summable hCl.c_pos μ

end MarkReady

theorem ProductMarkReady.proof : ProductMarkReady.Stmt := by
  intro n Cl hn hCl
  refine ⟨0, 2, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ =>
    ⟨2, fun H hH k _ X₀ hX => ?_⟩⟩⟩⟩⟩
  intro 𝕜 _ G G' _ _ X r δ κ hData _
  subst X₀
  have hb : 0 < X.b := lt_of_lt_of_le (by norm_num)
    (hX.isNormal (by omega) (by omega) hH).strength
  have hu : 0 < X.u := hX.scaleU.1.symm ▸ MarkReady.stepU_pos hn hL hH
  have hu' : 0 < X.u' := hX.scaleU.2.symm ▸ MarkReady.stepU_pos hn hL hH
  have h := MarkReady.grid_guard hCl hX hb hu
  exact ⟨h.1, hu, hu', hX.scaleW.symm ▸ (by linarith : 0 < W), h.2⟩

end SigmaModel
