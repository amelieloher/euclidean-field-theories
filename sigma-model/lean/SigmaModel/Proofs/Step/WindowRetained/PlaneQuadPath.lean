module

public import SigmaModel.Proofs.Step.WindowRetained.QuadReadJets
public import SigmaModel.Proofs.Step.WindowRetained.BlockMeanPath
public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.IntegralBase.Wide

/-! Derivative estimates for the quadratic physical energy when the sampled
spins on a retained read set stay in their graph charts, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore Finset

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G')

/-- All constant matrix entries needed by the retained quadratic readout. -/
structure QuadraticKernelBound (K : ℝ) : Prop where
  kinetic : |Real.sqrt X.S.c₀| ≤ K
  root : ∀ e f : X.edges B, |X.ker.root e f| ≤ K
  root' : ∀ e f : X.T'.bondsIn B, |X.ker.root' e f| ≤ K
  isoM : ∀ i : (Fin 2 × X.edges B) ⊕ B, ∀ j : Fin 2 × X.T'.bondsIn B,
    |X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val i) (j.1,j.2)| ≤ K
  isoN : ∀ i : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B,
    ∀ j : Fin 2 × X.T'.bondsIn B,
    |X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val i) (j.1,j.2)| ≤ K

/-- A compact normalized-mean estimate and the elementary chord estimates give
one polynomial budget for the vector quantities of the quadratic energy. -/
theorem physical_energy_path_budget : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (B : Finset G') {Ag : ℕ → ℝ}
      (_hg : X.g.IsRegular Ag) (_hc : X.T.IsCoarse X.g X.T')
      (V : D → Config G' n) (q : D → Config G n) (a : D) (K R : ℝ),
      0 ≤ K → 1 ≤ R → QuadraticKernelBound X B K →
      (∀ y ∈ B, LiftFlatScore.JetAt 8 (fun t => (V t y : Amb n)) a R) →
      (∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (q t x : Amb n)) a R) →
      (∀ x ∈ X.sites B, ‖(q a x : Amb n) - X.parent (V a) x‖ ≤ 2 / 3) →
      let S := 3 * R + C * R ^ 17;
      let Q := S + (1 + (X.edges B).card) * K * S +
        (1 + (X.T'.bondsIn B).card) * K * S +
        (2 * (X.T'.bondsIn B).card) * K * ((1 + (X.T'.bondsIn B).card) * K * S);
      EnergyVectorJets (fun t => X.quad B (q t) (V t)) a K Q := by
  obtain ⟨C,hC,hmean⟩ := chosen_mean_path_jet
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X B Ag hg hc V q a K R hK hR hk hV hq hd S Q
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hgrad (e : X.edges B) :
      LiftFlatScore.JetAt 8 (fun t => X.T.diff (q t) e) a S := by
    have he := e.property
    simp only [StepOn.edges,Periods.bondsIn,mem_filter,mem_product,mem_univ,and_true] at he
    apply ((hq _ he.2).sub (hq _ he.1)).mono
    dsimp [S]
    have h := show 0 ≤ C * R ^ 17 by positivity
    linarith
  have hgrad' (e : X.T'.bondsIn B) :
      LiftFlatScore.JetAt 8 (fun t => X.T'.diff (V t) e) a S := by
    have he := e.property
    simp only [Periods.bondsIn,mem_filter,mem_product,mem_univ,and_true] at he
    apply ((hV _ he.2).sub (hV _ he.1)).mono
    dsimp [S]
    have h := show 0 ≤ C * R ^ 17 by positivity
    linarith
  have hobs (Y : B) : LiftFlatScore.JetAt 8
      (fun t => (V t Y : Amb n) - X.chosen (fun _ => none) (q t) Y) a S := by
    let q' : D → Config Lattice n := fun t k => q t (X.T.siteOf X.g X.T' Y k)
    have hm (k : Lattice) (hk : k ∈ X.g.block) :
        X.T.siteOf X.g X.T' Y k ∈ X.sites B :=
      mem_biUnion.mpr ⟨Y,Y.2,mem_image_of_mem _ hk⟩
    have hp (k : Lattice) (hk : k ∈ X.g.block) :
        X.parent (V a) (X.T.siteOf X.g X.T' Y k) = V a Y := by
      unfold StepOn.parent
      rw [IntegralBase.blockOf_siteOf X.g X.T X.T' hg.lawful hc Y hk]
    have hmean' := hmean hg q' a R (V a Y) hR (fun k hk => hq _ (hm k hk))
      (fun k hk => by simpa [q',hp k hk] using hd _ (hm k hk))
    have hchosen : LiftFlatScore.JetAt 8
        (fun t => X.chosen (fun _ => none) (q t) Y) a (C * R ^ 17) := hmean'
    apply ((hV Y Y.2).sub hchosen).mono
    dsimp [S]
    linarith
  have h := quad_energy_path X B V q a K S hk.kinetic hk.root hk.root'
    hk.isoM hk.isoN hgrad hgrad' hobs
  simpa [Q, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    energy_vector_jets _ a K S hK hS h

end SigmaModel.WindowRetained
