module

public import SigmaModel.Proofs.Exp.Integrands.CutoffBase
public import SigmaModel.Proofs.Exp.Integrands.Energy
import SigmaModel.Proofs.Exp.Integrands.EnergyConstant

/-!
# The local exponent with bounded chart logarithms for IntegrandBounded (L1435, L1450–L1456)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

theorem bm_rowFar (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.rowFar ⟨B,m,V,q⟩ h) :=
  (bm_beyond X m 5 _ (bm_rowRest X B m V h)).add
    (bm_beyond X m 8 _ (bm_rowStat X B m V h))

private theorem quadZ_const (f : X.T'.bondsIn B) (q : Config G n) :
    (X.quad B q V).Z f = (X.quad B (X.parent V) V).Z f :=
  energyZ_const X B V false (fun _ => none) f q

private theorem quadN_const (f : X.T'.bondsIn B) (i : Fin 2) (q : Config G n) :
    (X.quad B q V).N (Sum.inl (i,f)) =
      (X.quad B (X.parent V) V).N (Sum.inl (i,f)) :=
  energyN_const X B V false (fun _ => none) (Sum.inl (i,f)) q

private theorem bm_quadZ (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q => (X.quad B q V).Z f) := by
  have he : (fun q => (X.quad B q V).Z f) =
      (fun _ : Config G n => (X.quad B (X.parent V) V).Z f) :=
    funext (quadZ_const X B V f)
  rw [he]
  exact const _

private theorem bm_quadN (f : X.T'.bondsIn B) (i : Fin 2) :
    BoundedMeasurable (fun q => (X.quad B q V).N (Sum.inl (i,f))) := by
  have he : (fun q => (X.quad B q V).N (Sum.inl (i,f))) =
      (fun _ : Config G n => (X.quad B (X.parent V) V).N (Sum.inl (i,f))) :=
    funext (quadN_const X B V f i)
  rw [he]
  exact const _

theorem bm_bondFar (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q => X.bondFar ⟨B,m,V,q⟩ f) := by
  have hU : BoundedMeasurable (fun q => (X.quad B q V).U f) :=
    bm_U X B V false (fun _ => none) f
  have hN : BoundedMeasurable (fun q => ∑ i, (X.quad B q V).N (Sum.inl (i,f))) :=
    BoundedMeasurable.finsetSum Finset.univ fun i _ => bm_quadN X B V f i
  unfold StepOn.bondFar
  dsimp only
  exact bm_beyond X m 5 _ ((hU.add (bm_quadZ X B V f)).add hN)

open Classical in
/-- A bounded continuation of the chart logarithm that agrees on the second cutoff. -/
noncomputable def locClipped (q : Config G n) (o : G') : ℝ :=
  -X.b * (∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
        ∑ i, X.rowFar ⟨B,m,V,q⟩ (Sum.inl (i,e)) +
      ∑ Y ∈ B.filter (· = o), X.rowFar ⟨B,m,V,q⟩ (Sum.inr Y) +
      ∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o * X.bondFar ⟨B,m,V,q⟩ f +
      ∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o * X.plaquetteFar ⟨B,m,V,q⟩ Y) -
    ∑ x ∈ (X.free B m).filter fun x => X.T.blockOf X.g X.T' x = o,
      X.beyond m 14 (X.T.sitePlace x)
        (Real.log (max (1/2) (inner ℝ (X.parent V x : Amb n) (q x))))

private theorem bm_locFine (o : G') :
    BoundedMeasurable (fun q => ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
      ∑ i, X.rowFar ⟨B,m,V,q⟩ (Sum.inl (i,e))) :=
  BoundedMeasurable.finsetSum (X.edges B) fun e _ =>
    (const (endWeight X.g X.T X.T' e o)).mul
      (BoundedMeasurable.finsetSum Finset.univ fun i _ => bm_rowFar X B m V (Sum.inl (i,e)))

open Classical in
private theorem bm_locBlocks (o : G') :
    BoundedMeasurable (fun q => ∑ Y ∈ B.filter (· = o),
      X.rowFar ⟨B,m,V,q⟩ (Sum.inr Y)) :=
  BoundedMeasurable.finsetSum (B.filter (· = o)) fun Y _ => bm_rowFar X B m V (Sum.inr Y)

private theorem bm_locBonds (o : G') :
    BoundedMeasurable (fun q => ∑ f : X.T'.bondsIn B,
      coarseEndWeight X.T' f.1 o * X.bondFar ⟨B,m,V,q⟩ f) :=
  BoundedMeasurable.finsetSum Finset.univ fun f _ =>
    (const (coarseEndWeight X.T' f.1 o)).mul (bm_bondFar X B m V f)

open Classical in
private theorem bm_locLog (o : G') :
    BoundedMeasurable (fun q : Config G n =>
      ∑ x ∈ (X.free B m).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond m 14 (X.T.sitePlace x)
          (Real.log (max (1/2) (inner ℝ (X.parent V x : Amb n) (q x))))) := by
  have hlog : Continuous (fun v : ℝ => Real.log (max (1/2) v)) :=
    (continuous_const.max continuous_id).log fun v =>
      ne_of_gt ((by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _))
  have hf (x : G) : BoundedMeasurable (fun q : Config G n => X.beyond m 14 (X.T.sitePlace x)
      (Real.log (max (1/2) (inner ℝ (X.parent V x : Amb n) (q x))))) :=
    bm_beyond X m 14 _
      (((const (X.parent V x : Amb n)).inner (bounded_spin x)).comp_continuous hlog)
  exact BoundedMeasurable.finsetSum _ fun x _ => hf x

private theorem plaquetteFar_parent (q : Config G n) (Y : X.T'.plaquettesIn B) :
    X.plaquetteFar ⟨B,m,V,q⟩ Y = X.plaquetteFar ⟨B,m,V,X.parent V⟩ Y := by
  simp only [StepOn.plaquetteFar, StepOn.quad]
  rw [energyN_const X B V false (fun _ => none) (Sum.inr Y) q]

theorem bm_locClipped (o : G') : BoundedMeasurable (fun q => locClipped X B m V q o) := by
  classical
  let N := ∑ Y : X.T'.plaquettesIn B,
    cornerWeight X.T' Y.1 o * X.plaquetteFar ⟨B,m,V,X.parent V⟩ Y
  have h₁ := bm_locFine X B m V o
  have h₂ := bm_locBlocks X B m V o
  have h₃ := bm_locBonds X B m V o
  have h₄ : BoundedMeasurable (fun _ : Config G n => N) := const N
  simp only [locClipped, plaquetteFar_parent X B m V]
  exact ((const (-X.b)).mul (((h₁.add h₂).add h₃).add h₄)).sub (bm_locLog X B m V o)

open Classical in
private theorem mem_wide_self (o : G') (P : Finset G') :
    o ∈ wide X.g X.T' X.M 10 (insert o P) := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨o, Finset.mem_insert_self _ _, Finset.mem_image.mpr ?_⟩
  refine ⟨X.T'.lift o, ?_, X.T'.proj_lift o⟩
  unfold planeBall
  apply Finset.mem_filter.mpr
  constructor
  · rw [Finset.mem_Icc]
    exact ⟨fun i => by dsimp; omega, fun i => by dsimp; omega⟩
  · simp only [sub_self]
    have h : (0 : ℝ) ≤ 10 * X.M / X.g.side + 3 := by positivity
    simpa [euclNorm] using h

open Classical in
theorem locClipped_eq (hK : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1/4)
    (q : Config G n) (o : G') (P : Finset G')
    (hatt : X.att ⟨B,m,V,q⟩ (insert o P) ≠ 0) :
    locClipped X B m V q o = X.locExp ⟨B,m,V,q⟩ o := by
  classical
  unfold locClipped StepOn.locExp
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hblock⟩ := Finset.mem_filter.mp hx
  have hw : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 (insert o P) := by
    rw [hblock]
    exact mem_wide_self X o P
  have hturn := att_small X B m V hK hatt x hx hw
  have hsq : (3 * X.Kc * X.u) ^ 2 ≤ 1 := by
    have h₁ : 0 ≤ 3 * X.Kc * X.u := by linarith
    have h₂ : 3 * X.Kc * X.u ≤ 1 := by linarith
    simpa only [one_pow] using (sq_le_sq₀ h₁ (zero_le_one : (0 : ℝ) ≤ 1)).2 h₂
  have hi : (1/2 : ℝ) ≤ inner ℝ (X.parent V x : Amb n) (q x) := by
    rw [inner_parent X V q x]
    linarith
  rw [max_eq_right hi]

end SigmaModel.IntegrandBounded




