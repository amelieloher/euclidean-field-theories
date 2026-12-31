module

public import SigmaModel.Proofs.Exp.TorusGeometry.Transport

/-!
# TorusSelectionGeometry (L1049–L1055, L1471–L1477, L1752, L2112)

Selection geometry requires only exact block incidence and the small-support lift.
-/

public section

open scoped Classical

namespace SigmaModel

open Bg.Polymer TorusGeometry

private theorem stepM_ge_one {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L)
    {H : ℝ} (hH : Real.exp 1 ≤ H) (k : ℕ) : (1 : ℝ) ≤ stepM n L H k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hstep : H ≤ stepH n L H k := le_add_of_nonneg_right (by positivity)
  have hlog : 1 ≤ Real.log (stepH n L H k) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (hH.trans hstep)
  exact hlog.trans ((le_self_pow₀ hlog (by decide : 2 ≠ 0)).trans (Nat.le_ceil _))

private theorem make_patch {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {U : Periods G'} (hg : g.IsLawful)
    (hc : T.IsCoarse g U) (h₄ : U.Long 4) {w : ℝ} (hw : U.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) : Patch g T U P := by
  refine ⟨hg, hc, max w 4, (by linarith [le_max_right w (4 : ℝ)]), ?_, ?_⟩
  · intro z hz hp
    exact max_le (hw z hz hp) (h₄ z hz hp)
  · obtain ⟨c, h⟩ := hP
    exact ⟨c, fun _ hx => (h _ hx).trans (le_max_left _ _)⟩

theorem TorusSelectionGeometry.proof : TorusSelectionGeometry.Stmt := by
  intro n Cl hn _
  refine ⟨0, 1, 0, fun L hL σ a => ⟨1, le_rfl, fun W hW =>
    ⟨1, le_rfl, fun Kc hKc => ⟨4, by norm_num, fun P hP =>
      ⟨Real.exp 1, fun H hH k hk D hD => ?_⟩⟩⟩⟩⟩
  intro 𝕜 _ G G' _ _ X r δ κ hdata hR B w hB hf
  have hg : X.g.IsLawful := by
    obtain ⟨ε, c, C, _, hker, _⟩ := hD.kernels
    rw [show X.g = D.g from congrArg StepData.g hdata]
    exact hker.grid.lawful
  have hM : (1 : ℝ) ≤ X.M' := by
    rw [show X.M' = D.M' from congrArg StepData.M' hdata, hD.scaleM.2]
    exact stepM_ge_one hn hL hH _
  have hlong : X.T'.Long 4 := by
    intro z hz hp
    exact (show (4 : ℝ) ≤ 4 * X.M' by linarith).trans (hR.long z hz hp)
  let h : FoldGeometry B X := ⟨hf.data, hf.plane.1, hf.plane.2, hg, hR.coarse⟩
  constructor
  · intro C hs hc
    exact h.forward (make_patch hg hR.coarse hlong hf.long hs) hc (fun _ hx => hx)
  · intro P₀ C hs hc him
    exact h.backward (make_patch hg hR.coarse hlong hf.long hs) hc him

end SigmaModel
