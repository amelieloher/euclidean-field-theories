module

public import SigmaModel.Proofs.Step.WindowRetained.LocalPath
public import SigmaModel.Proofs.Step.WindowRetained.QuadReadJets

/-! Assemble the local exponent's scalar jets from its vector-row, bond and
Jacobian jets, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G') (V : D → Config G' n)
  (q : D → Config G n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- The local exponent depends on the ordinary row squares, the two quadratic
bond terms, and the area logarithm. -/
structure LocalPhysicalInputs (K R : ℝ) : Prop where
  energy : EnergyVectorJets (fun t => X.quad B (q t) (V t)) a K R
  affine : ∀ i, LiftFlatScore.JetAt 8
    (fun t => X.affineAt (st t) (X.coord (V t) (q t)) i) a R
  residual : ∀ i, LiftFlatScore.JetAt 8 (fun t => X.resid (st t) i) a R
  area : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8
    (fun t => Real.log (inner ℝ (X.parent (V t) x : Amb n) (q t x))) a R

/-- A common bound for all scalar terms of the local exponent. -/
theorem local_physical_budget (K R : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (h : LocalPhysicalInputs X B V q a K R) (o : G') :
    let S₁ := 3 * 2 ^ 8 * (2 * R) ^ 2 / 2;
    let S₂ := 2 * 2 ^ 8 * R *
      (Fintype.card (Fin 2 × X.edges B) * K * R + B.card * K * R + R);
    let S₃ := 2 ^ 8 * R * (R + Fintype.card ((Fin 2 × X.edges B) ⊕ B) * K * R +
      Fintype.card ((Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) * K * R);
    let S₄ := 2 ^ 8 * R ^ 2 / 2;
    LocalPathBudget X B V q a (S₁ + S₂ + S₃ + 2 * S₄ + R) o := by
  intro S₁ S₂ S₃ S₄
  let S := S₁ + S₂ + S₃ + 2 * S₄ + R
  have h₁ : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have h₂ : 0 ≤ S₂ := by dsimp [S₂]; positivity
  have h₃ : 0 ≤ S₃ := by dsimp [S₃]; positivity
  have h₄ : 0 ≤ S₄ := by dsimp [S₄]; positivity
  have hrow (i : RowOf G ⊕ G') :
      LiftFlatScore.JetAt 8 (fun t => X.rowFar (st t) i) a S := by
    have hphys := physical_path_jet X B V q a K R hR h.energy i
    have hR' : R ≤ 2 * R := by linarith
    exact (rowFar_path_jet X B V q a (2 * R) i hphys
      ((h.affine i).mono hR') ((h.residual i).mono hR')).mono (by
        change S₁ ≤ S
        dsimp only [S]
        linarith)
  have hbond (f : X.T'.bondsIn B) :
      LiftFlatScore.JetAt 8 (fun t => X.bondFar (st t) f) a S := by
    have hU := bondU_path h.energy hK hR f
    have hZ := bondZ_path h.energy hK hR f
    have hN := LiftFlatScore.JetAt.sum (Finset.univ : Finset (Fin 2))
      (fun i _ => normal_square_path h.energy (Sum.inl (i,f)))
    have he : (fun t => X.bondFar (st t) f) = fun t =>
        (X.quad B (q t) (V t)).U f + ((X.quad B (q t) (V t)).Z f +
          ∑ i, (X.quad B (q t) (V t)).N (Sum.inl (i,f))) := by
      funext t
      simp [StepOn.bondFar, StepOn.beyond, StepOn.Near, IsNear, add_assoc]
    rw [he]
    apply (hU.add (hZ.add hN)).mono
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    simp only [Fintype.card_coe]
    change S₂ + (S₃ + 2 * S₄) ≤ S
    dsimp [S]
    linarith
  refine ⟨fun e _ _ i => hrow (Sum.inl (i,e)), fun _ => hrow (Sum.inr o),
    fun f _ => hbond f, ?_,fun x hx _ => (h.area x hx).mono (by
      change R ≤ S
      dsimp only [S]
      linarith)⟩
  intro Y _
  have he : (fun t => X.plaquetteFar (st t) Y) = fun t =>
      (X.quad B (q t) (V t)).N (Sum.inr Y) := by
    funext t
    simp [StepOn.plaquetteFar,StepOn.beyond,StepOn.Near,IsNear]
  rw [he]
  exact (normal_square_path h.energy (Sum.inr Y)).mono (by change S₄ ≤ S; dsimp only [S]; linarith)

end SigmaModel.WindowRetained
