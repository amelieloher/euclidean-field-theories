module

public import SigmaModel.Proofs.Spin.Smoothing.MainJets

/-! Folded action readout used by the joint score, L4005. -/

public section

namespace SigmaModel.LiftUncut

open Bg SpinSmoothing

theorem main_patch_at {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) {σ : ℝ} (hσ : 3 ≤ σ)
    (b : ℝ) {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Lattice) (q : Config G n) :
    ambientMainPatch K i σ b κ (fun y => (q (T.proj (x + y.val)) : Amb n)) =
      spinActionMain K i σ b κ x (q ∘ T.proj) := by
  let u : Config (spinActionPatch σ 0) n := fun y => q (T.proj (x + y.val))
  let v : Config Lattice n := fun y => q (T.proj (y + x))
  have hp (y : Lattice) (hy : y ∈ (spinActionPatch σ 0 : Set Lattice)) :
      extend_patch (q (T.proj x)) u y = v y := by
    have hy' : y ∈ spinActionPatch σ 0 := hy
    simp [u, v, extend_patch, hy', add_comm]
  calc
    _ = spinActionMain K i σ b κ 0 (extend_patch (q (T.proj x)) u) :=
      ambientMainPatch_trace K i hσ b hκ (q (T.proj x)) u
    _ = spinActionMain K i σ b κ 0 v :=
      main_dependsOn (n := n) K i hσ b κ (x := extend_patch (q (T.proj x)) u)
        (y := v) hp
    _ = _ := (main_translate K i σ b κ x (q ∘ T.proj)).symm

end SigmaModel.LiftUncut
