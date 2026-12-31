module

public import SigmaModel.Proofs.Lift.Gluing.Derivative
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Rotation derivative of a single observation block in LiftGluing (L4058). -/

public section

namespace SigmaModel.LiftGluingProof

open LiftGluingTools Classical
open scoped Matrix

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {n : ℕ} {g : StepGrid} {A : ℕ → ℝ}

/-- Negative log likelihood contributed by one block. -/
noncomputable def blockCost (T : Periods G) (U : Periods H) (g : StepGrid) (b : ℝ)
    (q : Config G n) (V : Config H n) (Y : H) : ℝ :=
  -Real.log (g.blockKernel b (fun k => (q (T.siteOf g U Y k) : Amb n)) (V Y))

theorem transition_cost_sum (X : TorusChain) (i : ℕ) (hn : 0 < n)
    (hg : g.IsRegular A) (b : ℝ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    -Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V) =
      ∑ Y, blockCost (X.per i) (X.per (i + 1)) g b q V Y := by
  unfold TorusChain.locTransition blockCost
  rw [Real.log_prod (fun j _ => (LocDerivative.blockKernel_pos hn hg b _ _).ne'),
    Finset.sum_neg_distrib]

omit [Fintype G] [Fintype H] in
theorem blockCost_eq {G' H' : Type} [AddCommGroup G'] [AddCommGroup H']
    (T : Periods G) (U : Periods H) (T' : Periods G') (U' : Periods H')
    (b : ℝ) (q : Config G n) (V : Config H n) (q' : Config G' n) (V' : Config H' n)
    (Y : H) (Z : H') (hV : V Y = V' Z)
    (hq : ∀ k ∈ g.block, q (T.siteOf g U Y k) = q' (T'.siteOf g U' Z k)) :
    blockCost T U g b q V Y = blockCost T' U' g b q' V' Z := by
  unfold blockCost
  rw [hV, LocDerivative.blockKernel_congr g b _ (fun k hk => by rw [hq k hk])]

private theorem sum_change {I : Type*} [Fintype I] (Y : I) (f h : I → ℝ)
    (he : ∀ Z, Z ≠ Y → f Z = h Z) : (∑ Z, f Z) - (∑ Z, h Z) = f Y - h Y := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single Y]
  · intro Z _ hZ
    rw [he Z hZ, sub_self]
  · simp

theorem cost_input_change (X : TorusChain) (i : ℕ) (hn : 0 < n)
    (hg : g.IsRegular A) (hc : (X.per i).IsCoarse g (X.per (i + 1)))
    (b : ℝ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (Y : X.Grp (i + 1)) (k : g.block) (u : Sph n) :
    let T := X.per i
    let U := X.per (i + 1)
    let q' := Function.update q (T.siteOf g U Y k) u
    (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q' V)) -
        (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V)) =
      blockCost T U g b q' V Y - blockCost T U g b q V Y := by
  classical
  intro T U q'
  rw [transition_cost_sum X i hn hg, transition_cost_sum X i hn hg]
  apply sum_change
  intro Z hZ
  apply blockCost_eq T U T U b _ _ _ _ Z Z rfl
  intro j hj
  change Function.update q (T.siteOf g U Y k) u (T.siteOf g U Z j) = _
  apply Function.update_of_ne
  intro he
  have hh : (Z, (⟨j, hj⟩ : g.block)) = (Y, k) :=
    (ObsEnergy.blockSiteEquiv hg.lawful hc).injective (by
      simpa only [ObsEnergy.blockSiteEquiv_apply] using he)
  exact hZ (congrArg Prod.fst hh)

theorem cost_output_change (X : TorusChain) (i : ℕ) (hn : 0 < n)
    (hg : g.IsRegular A) (b : ℝ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (Y : X.Grp (i + 1)) (u : Sph n) :
    let T := X.per i
    let U := X.per (i + 1)
    let V' := Function.update V Y u
    (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V')) -
        (-Real.log (X.locTransition (fun _ => g) (fun _ => b) i q V)) =
      blockCost T U g b q V' Y - blockCost T U g b q V Y := by
  classical
  intro T U V'
  rw [transition_cost_sum X i hn hg, transition_cost_sum X i hn hg]
  apply sum_change
  intro Z hZ
  apply blockCost_eq T U T U b _ _ _ _ Z Z (Function.update_of_ne hZ _ _) (fun _ _ => rfl)

/-- Observational cost is invariant under translating both levels by a block displacement. -/
theorem cost_translate (X : TorusChain) (i : ℕ)
    (hc : (X.per i).IsCoarse g (X.per (i + 1))) (b : ℝ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (a : Lattice) :
    let T := X.per i
    let U := X.per (i + 1)
    let e := Equiv.addRight (T.proj (g.mat *ᵥ a))
    let p := Equiv.addRight (U.proj a)
    X.locTransition (fun _ => g) (fun _ => b) i (q ∘ e) (V ∘ p) =
      X.locTransition (fun _ => g) (fun _ => b) i q V := by
  classical
  intro T U e p
  unfold TorusChain.locTransition
  apply Fintype.prod_equiv p
  intro j
  apply LocDerivative.blockKernel_congr
  intro k hk
  have h : U.proj (U.lift (p j) - (U.lift j + a)) = 0 := by
    simp [p, U.proj_lift]
  have he := (hc _).mpr ⟨_, h, rfl⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, map_sub, map_add] at he
  change (q (T.siteOf g U j k + T.proj (g.mat *ᵥ a)) : Amb n) =
    q (T.siteOf g U (p j) k)
  congr 2
  unfold Periods.siteOf
  simp only [map_add]
  have h' := sub_eq_zero.mp he
  rw [h']
  abel

end SigmaModel.LiftGluingProof
