module

public import SigmaModel.Proofs.Exp.HolomorphicJets.Series
public import SigmaModel.Proofs.Exp.LogTuples.Proof

/-! Holomorphy of the selected background logarithm with fixed geometry (L7030–L7037). -/

public section

namespace SigmaModel.HolomorphicJets

open Filter Bg.Polymer
open scoped Topology

theorem summand_holomorphic {G Λ : Type} [AddCommGroup G] {n : ℕ}
    {U : Set ℂ} {S : ℂ → Selections ℂ n G Λ} {T : Periods G}
    (hgeom : ∀ z, S z = {S 0 with weight := (S z).weight})
    (hw : ∀ C V, DifferentiableOn ℂ (fun z => (S z).weight C V) U)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (V : Config G n) :
    DifferentiableOn ℂ (fun z => (S z).smoothSummand T sel o P E c V) U := by
  classical
  let S₀ := S 0
  let W (z : ℂ) := {S₀ with weight := (S z).weight}
  have he (z : ℂ) : S z = W z := hgeom z
  have hform (z : ℂ) : (S z).smoothSummand T sel o P E c V =
      if (∀ i, S₀.IsBase (c.2 i)) ∧ sel c ∧ S₀.tupleSupp c = P ∧
        S₀.tupleGraphOf T c = E then
        (S₀.tupleAnchor c o : ℂ) * (((factorialWeight c *
          ursell (tupleGraph S₀.support c) : ℝ) : ℂ) * ∏ i, (S z).weight (c.2 i) V)
        else 0 := by
    conv_lhs => rw [he z]
    rfl
  simp_rw [hform]
  split_ifs
  · exact (differentiableOn_const _).mul ((differentiableOn_const _).mul
      (DifferentiableOn.fun_finsetProd fun i _ => hw (c.2 i) V))
  · exact differentiableOn_const _

theorem tuple_series {G Λ : Type} [AddCommGroup G] {n r M : ℕ}
    {U : Set ℂ} {S : ℂ → Selections ℂ n G Λ} {T : Periods G}
    {u X B : ℝ} (hU : IsOpen U) (hu : 0 < u)
    (hgeom : ∀ z, S z = {S 0 with weight := (S z).weight})
    (hw : ∀ C V, DifferentiableOn ℂ (fun z => (S z).weight C V) U)
    (hl : ∀ z ∈ U, (S z).IsLocal T u)
    (hb : ∀ z ∈ U, ∃ Q m a, (S z).HasBounds T u r M Q X m a)
    (N : U → G → Tuple (Finset Λ) → ℝ) (hN : ∀ z o c, 0 ≤ N z o c)
    (hB : 0 ≤ B) (hsite : ∀ z o (Y : Finset (Tuple (Finset Λ))), ∑ c ∈ Y, N z o c ≤ B)
    (hj : ∀ (z : U) sel o P E c, T.JetLe r u o E ((S z).smoothSummand T sel o P E c) (N z o c))
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
    (j : ℕ) (hjr : j ≤ r) (A : Fin j → G → Skew n) :
    let jet := fun (f : Config G n → ℂ) => iteratedFDeriv ℝ j
      (fun v : Fin j → ℝ => f (rotateSpins A v V)) 0 (fun i => Pi.single i 1)
    let output := fun z => jet ((S z).smoothPart T u sel o P E)
    DifferentiableOn ℂ output U ∧ TendstoLocallyUniformlyOn
      (fun (Y : Finset (Tuple (Finset Λ))) z =>
        -∑ c ∈ Y, jet ((S z).smoothSummand T sel o P E c)) output atTop U := by
  classical
  exact holomorphic_rotation_series hU hu
    (fun c q => summand_holomorphic hgeom hw sel o P E c q)
    (fun z hz c => LogSmooth.summand_local (hl z hz) sel o P E c)
    (fun z hz c q hq k D => by
      obtain ⟨Q, m, a, ha⟩ := hb z hz
      exact LogSmooth.summand_smooth ha sel o P E c q hq k D)
    (fun z c => N z o c) (fun z c => hN z o c) hB
    (fun z Y => hsite z o Y) (fun z c => hj z sel o P E c) V hV j hjr A

end SigmaModel.HolomorphicJets
