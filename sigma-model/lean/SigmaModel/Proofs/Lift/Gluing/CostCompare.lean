module

public import SigmaModel.Proofs.Lift.Gluing.Cost

/-! Comparison of corresponding block costs across periods in LiftGluing (L4058). -/

public section

namespace SigmaModel.LiftGluingProof

open Classical

variable {n : ℕ} {g : StepGrid} {A : ℕ → ℝ}

private theorem same_offset {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {T : Periods G} {U : Periods H} (hg : g.IsLawful) (hc : T.IsCoarse g U)
    (Y : H) (j k : g.block) : T.siteOf g U Y j = T.siteOf g U Y k ↔ j = k := by
  constructor
  · intro h
    have h' : (Y, j) = (Y, k) := (ObsEnergy.blockSiteEquiv hg hc).injective (by
      simpa only [ObsEnergy.blockSiteEquiv_apply] using h)
    exact congrArg Prod.snd h'
  · rintro rfl
    rfl

/-- Updating matching input offsets changes the negative log transition by exactly the same
amount on both periods. -/
theorem cost_input_update_eq (X X' : TorusChain) (i j : ℕ) (hn : 0 < n)
    (hg : g.IsRegular A) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (hc' : (X'.per j).IsCoarse g (X'.per (j + 1))) (b : ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (q' : Config (X'.Grp j) n) (V' : Config (X'.Grp (j + 1)) n)
    (Y : X.Grp (i + 1)) (Y' : X'.Grp (j + 1)) (k : g.block) (u : Sph n)
    (hV : V Y = V' Y')
    (hq : ∀ m ∈ g.block, q ((X.per i).siteOf g (X.per (i + 1)) Y m) =
      q' ((X'.per j).siteOf g (X'.per (j + 1)) Y' m)) :
    let x := (X.per i).siteOf g (X.per (i + 1)) Y k
    let x' := (X'.per j).siteOf g (X'.per (j + 1)) Y' k
    (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i (Function.update q x u) V)) -
        (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V)) =
      (-Real.log (X'.locTransition (fun _ => g) (fun _ => b) j (Function.update q' x' u) V')) -
        (-Real.log (X'.locTransition (fun _ => g) (fun _ => b) j q' V')) := by
  classical
  intro x x'
  rw [cost_input_change X i hn hg hc b q V Y k u,
    cost_input_change X' j hn hg hc' b q' V' Y' k u]
  congr 1
  · apply blockCost_eq _ _ _ _ b _ _ _ _ Y Y' hV
    intro m hm
    let m' : g.block := ⟨m, hm⟩
    by_cases he : m' = k
    · have h₁ : m = k.val := congrArg Subtype.val he
      rw [h₁]
      simp
    · have h₁ : (X.per i).siteOf g (X.per (i + 1)) Y m ≠ x :=
        fun h => he ((same_offset hg.lawful hc Y m' k).mp h)
      have h₂ : (X'.per j).siteOf g (X'.per (j + 1)) Y' m ≠ x' :=
        fun h => he ((same_offset hg.lawful hc' Y' m' k).mp h)
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
      exact hq m hm
  · exact blockCost_eq _ _ _ _ b _ _ _ _ Y Y' hV hq

/-- The change of the negative log transition under an output update is local to its block. -/
theorem cost_output_update_eq (X X' : TorusChain) (i j : ℕ) (hn : 0 < n)
    (hg : g.IsRegular A) (b : ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (q' : Config (X'.Grp j) n) (V' : Config (X'.Grp (j + 1)) n)
    (Y : X.Grp (i + 1)) (Y' : X'.Grp (j + 1)) (u : Sph n)
    (hV : V Y = V' Y')
    (hq : ∀ m ∈ g.block, q ((X.per i).siteOf g (X.per (i + 1)) Y m) =
      q' ((X'.per j).siteOf g (X'.per (j + 1)) Y' m)) :
    (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q (Function.update V Y u))) -
        (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V)) =
      (-Real.log (X'.locTransition (fun _ => g) (fun _ => b) j q' (Function.update V' Y' u))) -
        (-Real.log (X'.locTransition (fun _ => g) (fun _ => b) j q' V')) := by
  classical
  rw [cost_output_change X i hn hg b q V Y u, cost_output_change X' j hn hg b q' V' Y' u]
  congr 1
  · exact blockCost_eq _ _ _ _ b _ _ _ _ Y Y' (by simp) hq
  · exact blockCost_eq _ _ _ _ b _ _ _ _ Y Y' hV hq

end SigmaModel.LiftGluingProof
