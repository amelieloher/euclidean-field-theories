module

public import SigmaModel.Proofs.Exp.WeightLaw.AssignedBounds
public import SigmaModel.Proofs.Exp.WeightLaw.ReadGeometry
public import SigmaModel.Proofs.Exp.MarkedValue.Factor
public import SigmaModel.Proofs.Exp.MarkedValue.Normalization

/-! # Uniform compulsory-factor budget for all GoodOutput configurations (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Regional geometry fixed before the data fixes the lower bound for the assigned energy. -/
theorem assigned_uniform (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
      X.g = X₀.g → X.T = X₀.T → X.T' = X₀.T' → X.M = X₀.M →
      RegionalEntries X K → 0 ≤ X.S.c₀ → 0 ≤ X.S.dStar → 2*X.S.dStar ≤ X.S.c₀ →
      0 ≤ X.u → 0 ≤ X.u' →
      ∀ (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice),
      -J ≤ X.assigned ⟨B,m,V,q⟩ choice := by
  obtain ⟨A,hA,hAK,hvec⟩ := step_energy_vectors X₀ B K hK
  let L := (2*(X₀.edges B).card+B.card+
    Fintype.card ((Fin 2 × X₀.T'.bondsIn B) ⊕ X₀.T'.plaquettesIn B) : ℝ)*A^2
  let R := 2*A+(X₀.fixed B m).card*K+(X₀.free B m).card*K
  let J := (X₀.edges B).card*(2*A^2+R^2)+B.card*R^2/2+
    (X₀.T'.bondsIn B).card*(3*A*(L+A))
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨J,by dsimp [J]; positivity,?_⟩
  intro 𝕜 _ X hg hT hT' hM hEntry hc hd hc' hu hu' V q choice
  obtain ⟨hsite,he,hfixed,hfree,_,_⟩ := sampling_sets_eq_of_scales X X₀ hg hT hT' hM B m
  have hb : X.T'.bondsIn B = X₀.T'.bondsIn B := by rw [hT']
  have hp : X.T'.plaquettesIn B = X₀.T'.plaquettesIn B := by rw [hT']
  obtain ⟨hX,hX',hobs,hζ,hzw,hNζ⟩ := hvec 𝕜 X he hb hp hEntry hu' V q choice
    (decide (hasOutput m))
  obtain ⟨hXp,_,hobsp,_,hzwp,_⟩ := hvec 𝕜 X he hb hp hEntry hu' V (X.parent V)
    (fun _ => none) false
  let D := X.energyIn B (decide (hasOutput m)) q V (X.chosen choice q)
  have hmask (e : X.edges B) : 0 ≤ D.mask e := by
    change 0 ≤ X.T.mask X.S.rStar X.u q e
    unfold Periods.mask
    split <;> norm_num
  obtain ⟨hF,hC,_,_,hU,hZ⟩ := energy_components_lower D A hA₀ hc hd hu hc' hu'
    hmask hX hX' hobs hζ hzw hNζ (fun _ _ => (hEntry.isoM _ _).trans hAK)
    (fun _ _ => (hEntry.isoN _ _).trans hAK)
  let s : StepState n G G' := ⟨B,m,V,q⟩
  have hRow (h : RowOf G ⊕ G') : ‖X.affineAt s (X.coord V q) h‖ ≤ R := by
    have h := affineAt_value_bound X s K (2*A) hK₀ (by positivity) hEntry.row
      (fun h => phys_value_bound X B V A hA₀ hXp hobsp hzwp h) h
    simpa only [s,hfixed,hfree,R] using h
  have hL' : (2*(X.edges B).card+B.card+
      Fintype.card ((Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) : ℝ)*A^2 = L := by
    simp [L,he,hb,hp]
  have hU' : ∀ f, -(2*A*(L+A)) ≤ D.U f := by
    intro f
    rw [← hL']
    simpa only [Fintype.card_coe] using hU f
  have hZ' : ∀ f, -(A*(L+A)) ≤ D.Z f := by
    intro f
    rw [← hL']
    simpa only [Fintype.card_coe] using hZ f
  have hh := assigned_lower X s choice A R L hA₀ hL hRow hR hF hC hU' hZ'
  simpa only [s,J,he,hb] using hh

end SigmaModel.WeightLaw
