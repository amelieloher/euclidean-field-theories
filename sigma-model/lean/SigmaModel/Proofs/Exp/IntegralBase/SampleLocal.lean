module

public import SigmaModel.Proofs.Exp.IntegralBase.InputLocal

/-! Locality of the sampled field for SelectionIntegralBase, L1483–L1491. -/

public section

namespace SigmaModel.IntegralBase

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (m : Finset (Mark G G')) (V W : Config G' n)
    (h : ∀ y ∈ B, W y = V y)

include hg hc h in
theorem parent_on_region (x : G) (hx : x ∈ X.sites B) :
    X.parent W x = X.parent V x :=
  h _ ((sites_iff_block X hg hc B x).1 hx)

include hg hc h in
private theorem parent_diff (e : X.edges B) :
    X.T.diff (X.parent W) e = X.T.diff (X.parent V) e := by
  have he := e.property
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ,and_true] at he
  simp only [Periods.diff,parent_on_region X hg hc B V W h _ he.1,
    parent_on_region X hg hc B V W h _ he.2]

include h in
private theorem output_diff (f : X.T'.bondsIn B) : X.T'.diff W f = X.T'.diff V f := by
  have hf := f.property
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hf
  simp [Periods.diff,h _ hf.1,h _ hf.2]

include hg hc h in
private theorem parent_chosen (Y : B) :
    X.chosen (fun _ => none) (X.parent W) Y = X.chosen (fun _ => none) (X.parent V) Y := by
  have he : X.g.mean (fun k => (X.parent W (X.T.siteOf X.g X.T' Y k) : Amb n)) =
      X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) := by
    unfold StepGrid.mean
    apply Finset.sum_congr rfl
    intro k hk
    simp only [StepOn.parent,blockOf_siteOf X.g X.T X.T' hg hc _ hk,h _ Y.property]
  simp only [StepOn.chosen,he]

include hg hc h in
private theorem parent_quad_update :
    X.quad B (X.parent W) W =
      {X.quad B (X.parent V) V with
        mask := fun e => X.T.mask X.S.rStar X.u (X.parent W) e} := by
  have hgrad : (fun e : X.edges B => X.T.diff (X.parent W) e) =
      fun e : X.edges B => X.T.diff (X.parent V) e := funext (parent_diff X hg hc B V W h)
  have hg' : (fun f : X.T'.bondsIn B => X.T'.diff W f) =
      fun f : X.T'.bondsIn B => X.T'.diff V f := funext (output_diff X B V W h)
  have ho : (fun Y : B => (W Y : Amb n) - X.chosen (fun _ => none) (X.parent W) Y) =
      fun Y : B => (V Y : Amb n) - X.chosen (fun _ => none) (X.parent V) Y := by
    funext Y
    rw [h _ Y.property,parent_chosen X hg hc B V W h Y]
  unfold StepOn.quad StepOn.energyIn
  rw [hgrad,hg',ho]
  rfl

private theorem mask_independent {I J Y H : Type} [Fintype I] [Fintype J]
    [Fintype Y] [Fintype H] {n : ℕ} (D : EnergyData I J Y H n) (a : I → ℝ) :
    let E := {D with mask := a}
    E.X = D.X ∧ E.obs = D.obs ∧ E.zw = D.zw := ⟨rfl,rfl,rfl⟩

include hg hc h in
theorem phys_parent_congr (ρ : RowOf G ⊕ G') :
    X.phys B (X.parent W) W ρ = X.phys B (X.parent V) V ρ := by
  classical
  let D := X.quad B (X.parent V) V
  let E := X.quad B (X.parent W) W
  have he : E = {D with mask := fun e => X.T.mask X.S.rStar X.u (X.parent W) e} :=
    parent_quad_update X hg hc B V W h
  have hh : E.X = D.X ∧ E.obs = D.obs ∧ E.zw = D.zw :=
    he.symm ▸ mask_independent D _
  cases ρ with
  | inl r =>
    obtain ⟨i,e⟩ := r
    by_cases he : e ∈ X.edges B
    · simp only [StepOn.phys,dite_eq_left he]
      change E.X (i,⟨e,he⟩) - E.zw _ = D.X _ - D.zw _
      rw [hh.1,hh.2.2]
    · simp [StepOn.phys,he]
  | inr Y =>
    by_cases hY : Y ∈ B
    · simp only [StepOn.phys,dite_eq_left hY]
      change E.obs ⟨Y,hY⟩ - E.zw _ = D.obs _ - D.zw _
      rw [hh.2.1,hh.2.2]
    · simp [StepOn.phys,hY]

include hg hc h in
private theorem withFixed_affine_congr (η : Config (X.fixed B m) n) (ρ : RowOf G ⊕ G') :
    X.affine ⟨B,m,W,X.withFixed B m W η⟩ ρ =
      X.affine ⟨B,m,V,X.withFixed B m V η⟩ ρ := by
  classical
  dsimp only [StepOn.affine]
  rw [phys_parent_congr X hg hc B V W h ρ]
  apply congrArg (X.phys B (X.parent V) V ρ + ·)
  apply Finset.sum_congr rfl
  intro x hx
  have hp := parent_on_region X hg hc B V W h x (Finset.mem_filter.mp hx).1
  simp [StepOn.turnSq,StepOn.coord,StepOn.withFixed,hx,hp]

include hg hc h in
private theorem withFixed_mu_congr (η : Config (X.fixed B m) n) (x : G) :
    X.mu ⟨B,m,W,X.withFixed B m W η⟩ x =
      X.mu ⟨B,m,V,X.withFixed B m V η⟩ x := by
  classical
  have hp : (fun y : X.free B m => X.parent W y) = fun y : X.free B m => X.parent V y :=
    funext fun y => parent_on_region X hg hc B V W h _ (Finset.mem_filter.mp y.property).1
  have ha := funext (withFixed_affine_congr X hg hc B m V W h η)
  dsimp only [StepOn.mu]
  rw [hp,ha]

include hg hc h in
theorem sample_on_region (η : Config (X.fixed B m) n)
    (Z : X.free B m × Fin n → ℝ) (x : G) (hx : x ∈ X.sites B) :
    X.sample B m W η Z x = X.sample B m V η Z x := by
  classical
  have hp : (fun y : X.free B m => X.parent W y) = fun y : X.free B m => X.parent V y :=
    funext fun y => parent_on_region X hg hc B V W h _ (Finset.mem_filter.mp y.property).1
  have hmu : (fun y : X.free B m => X.mu ⟨B,m,W,X.withFixed B m W η⟩ y) =
      fun y : X.free B m => X.mu ⟨B,m,V,X.withFixed B m V η⟩ y :=
    funext fun y => withFixed_mu_congr X hg hc B m V W h η y
  dsimp only [StepOn.sample]
  split
  · rw [hp,hmu,parent_on_region X hg hc B V W h x hx]
  · simp [StepOn.withFixed,parent_on_region X hg hc B V W h x hx]

end SigmaModel.IntegralBase



