module

public import SigmaModel.Proofs.Step.Contraction.Short
public import SigmaModel.Proofs.Step.Contraction.Long
public import SigmaModel.Proofs.Step.BallTransport.Gather
public import SigmaModel.Proofs.Step.FoldTerm.Projection

/-! The plane ball budget and its periodic pullback, L1804 and L1885–L1893. -/

public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n r m : ℕ} {δ C κ s A B : ℝ}
  {X₀ : StepData} {D : BulkPart 𝕜 n}

theorem plane_ball (I : InputBudget (X₀.onPlane D) r δ C m)
    (L : LongBudget (X₀.onPlane D) C m s A)
    (hD : D.IsRegular X₀.sym r X₀.M X₀.u 32 δ κ)
    (hsym : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes)
    (hB : 0 ≤ B)
    (hOrbit : ∀ (x : Lattice) (k : Key Lattice), ValidKey Periods.plane x k →
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
      Periods.plane.SmoothLe r X₀.u' (X₀.g.index x)
        (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)))
        ((X₀.onPlane (⟨0,0,0⟩ : BulkPart 𝕜 n)).movedOrbit x k.1 k.2 (D.smooth x k.1 k.2))
        (B / (X₀.g.side : ℝ)^4 * I.N x k.1 k.2))
    (Y : Lattice) :
    Periods.plane.JetLe r X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
      ((X₀.onPlane D).transfer Y (Periods.plane.ball X₀.M' Y)
        (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)))
      (441 * (A + B) / (X₀.g.side : ℝ)^2 * δ) := by
  let X := X₀.onPlane D
  let P := Periods.plane.ball X₀.M' Y
  have hsym' : X₀.sym.Nonempty := by
    rcases hsym with h | h <;> rw [h]
    · exact Finset.univ_nonempty
    · decide
  have hδ : 0 ≤ δ := by simpa using I.sum_mass Y ∅
  have h (x : Lattice) (hx : x ∈ X.sites {Y}) :
      Periods.plane.SmoothLe r X₀.u' Y (Periods.plane.bondsIn P)
        (fun V => ∑ k ∈ ballKeys X x P, moveKey X x k V)
        ((B / (X₀.g.side : ℝ)^4 + A / (X₀.g.side : ℝ)^4) * δ) := by
    have hparent : X₀.g.index x = Y := I.parent_eq hx
    have hregion (k : Key Lattice) (hv : ValidKey Periods.plane x k)
        (hl : (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ)) :
        X.regionOf x k.1 ⊆ P := by
      have hh := L.short_region x k hv hl
      change X.regionOf x k.1 ⊆ Periods.plane.ball X₀.M' (X₀.g.index x) at hh
      rwa [hparent] at hh
    have hshort := short_sum_bound I hD I.regular.scale_pos hsym' x Y hregion hB
      (fun k hk => by
        have hvalid := ((ballKeys_mem X I.lawful I.coarse).mp
          (Finset.mem_filter.mp hk).1).1
        rw [← hparent]
        exact hOrbit x k hvalid (Finset.mem_filter.mp hk).2)
    let S := (ballKeys X x P).filter fun k =>
      (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) < Periods.plane.load X₀.M k.1
    have hlong := Tools.smoothLe_sum S (fun k hk => by
      have ht := (ballKeys_mem X I.lawful I.coarse).mp (Finset.mem_filter.mp hk).1
      exact long_key_weight I L hx ht.1 (Finset.mem_filter.mp hk).2 ht.2)
    have hlong' : Periods.plane.SmoothLe r X₀.u' Y (Periods.plane.bondsIn P)
        (fun V => ∑ k ∈ S, moveKey X x k V) (A / (X₀.g.side : ℝ)^4 * δ) := by
      refine ⟨hlong.1, Tools.jetLe_mono hlong.2 ?_⟩
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (I.sum_mass x S) (by positivity [L.hA])
    have hsum (V : Config Lattice n) :
        (∑ k ∈ shortKeys X x Y, moveKey X x k V) + (∑ k ∈ S, moveKey X x k V) =
          ∑ k ∈ ballKeys X x P, moveKey X x k V := by
      change (∑ k ∈ (ballKeys X x P).filter (fun k =>
        (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ)),
        moveKey X x k V) + (∑ k ∈ S, moveKey X x k V) = _
      simpa only [S, not_le] using
        Finset.sum_filter_add_sum_filter_not (ballKeys X x P)
          (fun k => (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ))
          (fun k => moveKey X x k V)
    refine Tools.smoothLe_congr_test I.hu' ⟨fun V hV j Z =>
      (hshort.1 V hV j Z).add (hlong'.1 V hV j Z), ?_⟩ (fun V _ => hsum V)
    rw [add_mul]
    exact Tools.jetLe_add hshort.2 hlong'.2 hshort.1 hlong'.1
  have hj := Tools.smoothLe_sum (X.sites {Y}) h
  have hp := Tools.jetLe_congr_test I.hu' hj.2 (fun V hV =>
    (transfer_ball X I.regular I.lawful I.coarse I.singles Y V hV).symm)
  refine Tools.jetLe_mono hp ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := anchor_card X I.lawful Y
  have hℓ : (0 : ℝ) < X₀.g.side := by exact_mod_cast I.lawful.side_pos
  calc
    _ ≤ 441 * (X₀.g.side : ℝ)^2 *
        ((B / (X₀.g.side : ℝ)^4 + A / (X₀.g.side : ℝ)^4) * δ) :=
      mul_le_mul_of_nonneg_right hc (by positivity [L.hA])
    _ = _ := by field_simp; ring

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X : StepOn 𝕜 n G G'}

theorem torus_ball (I : InputBudget X r δ C m)
    (I₀ : InputBudget (X₀.onPlane D) r δ C m)
    (hdata : X.toStepData = X₀) {w N : ℝ} (hT : X.T'.Long w)
    (hw : 4 * (X₀.M' : ℝ) + 4 ≤ w)
    (ha : (⟨0, (X₀.onPlane D).smoothSingles, 0⟩ : BulkPart 𝕜 n).Agrees X.T' w
      X.smoothSingles 0)
    (Y : G') (hball : Periods.plane.JetLe r X₀.u' (X.T'.lift Y)
      (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X.T'.lift Y)))
      ((X₀.onPlane D).transfer (X.T'.lift Y) (Periods.plane.ball X₀.M' (X.T'.lift Y))
        (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X.T'.lift Y)))) N) :
    X.T'.JetLe r X.u' Y (X.T'.bondsIn (X.T'.ball X.M' Y))
      (X.transfer Y (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y))) N := by
  have hM : X.M' = X₀.M' := congrArg StepData.M' hdata
  have hu : X.u' = X₀.u' := congrArg StepData.u' hdata
  let P₀ := Periods.plane.ball X₀.M' (X.T'.lift Y)
  have hP : P₀.image X.T'.proj = X.T'.ball X₀.M' Y := by simp [P₀, Periods.ball, Periods.plane]
  have hsmall : IsSmallSet w P₀ := by
    refine ⟨X.T'.lift Y, fun x hx => ?_⟩
    have h : euclNorm (x - X.T'.lift Y) ≤ X₀.M' := by
      simpa [P₀, Periods.ball, Periods.plane, Tools.mem_plane_ball] using hx
    linarith
  have he := FoldGather.image_bonds (by linarith [Nat.cast_nonneg (α := ℝ) X₀.M'])
    hT hsmall
  rw [hP] at he
  have hj := X.T'.jetLe_pullback I₀.hu'.le hball
  change X.T'.JetLe r X₀.u' _ _ _ N at hj
  rw [X.T'.proj_lift, he, ← hM, ← hu] at hj
  apply Tools.jetLe_congr_test I.hu' hj
  intro V _
  have h := TermFamily.gather_ball_eq_of_agrees hT hw I.single_support I₀.single_support ha Y V
  simpa only [StepOn.transfer, StepData.onPlane, StepData.onTorus, hM] using h.symm

end SigmaModel.Contraction
