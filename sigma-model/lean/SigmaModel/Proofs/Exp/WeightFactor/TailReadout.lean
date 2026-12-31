module

public import SigmaModel.Proofs.Exp.WeightFactor.Tail
public import SigmaModel.Proofs.Exp.WeightFactor.FiniteSeries

/-! # Finite output readout of the kinetic tail (L7071–L7078).
The path-end inclusion follows Exp/Region/Tails.lean in this repository.
-/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

private theorem path_end (x y : Lattice) : y ∈ pathSites x y := by
  classical
  simp [pathSites,Finset.mem_Icc]

private theorem bondPath_base (e f : EdgeOf Lattice) : f.1 ∈ bondPathSites e f := by
  unfold bondPathSites
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (path_end e.1 f.1)))

private theorem bondPath_tip (e f : EdgeOf Lattice) : f.1 + unitStep f.2 ∈ bondPathSites e f := by
  unfold bondPathSites
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (path_end e.1 (f.1 + unitStep f.2))))

open Classical in
private theorem projected_bond_mem (T : Periods G') (e f : EdgeOf Lattice) :
    T.projEdge f ∈ T.bondsIn ((bondPathSites e f).image T.proj) := by
  simp only [Periods.bondsIn,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]
  refine ⟨Finset.mem_image.mpr ⟨_,bondPath_base e f,rfl⟩,?_⟩
  have ht : T.tip (T.projEdge f) = T.proj (f.1 + unitStep f.2) := by
    simp [Periods.tip,Periods.projEdge,Periods.step]
  rw [ht]
  exact Finset.mem_image.mpr ⟨_,bondPath_tip e f,rfl⟩

private theorem bondsIn_mono (T : Periods G') {P Q : Finset G'} (h : P ⊆ Q) :
    T.bondsIn P ⊆ T.bondsIn Q := by
  classical
  intro f hf
  simp only [Periods.bondsIn,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true] at hf ⊢
  exact ⟨h hf.1,h hf.2⟩

open Classical in
/-- The omitted displacement pair is read only at its two projected bonds. -/
noncomputable def tailKey (X : StepOn 𝕜 n G G') (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) : Option (EdgeOf G' × EdgeOf G') :=
  let e₀ : EdgeOf Lattice := (X.T'.lift e.1,e.2)
  if (bondPathSites e₀ f.1 ∪ bondPathSites e₀ f.2).image X.T'.proj = P ∧
      ¬ (placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.1) ≤ cutRange X.M ∧
        placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.2) ≤ cutRange X.M) then
    some (X.T'.projEdge f.1,X.T'.projEdge f.2)
  else none

open Classical in
theorem tailKey_mem (X : StepOn 𝕜 n G G') (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) (j : EdgeOf G' × EdgeOf G')
    (hj : tailKey X P e f = some j) : j ∈ X.T'.bondsIn P ×ˢ X.T'.bondsIn P := by
  unfold tailKey at hj
  dsimp only at hj
  split at hj
  · rename_i h
    have hj' := Option.some.inj hj
    rw [← hj',Finset.mem_product,← h.1]
    exact ⟨bondsIn_mono X.T' (Finset.image_subset_image (Finset.subset_union_left))
      (projected_bond_mem X.T' _ _), bondsIn_mono X.T'
        (Finset.image_subset_image (Finset.subset_union_right)) (projected_bond_mem X.T' _ _)⟩
  · contradiction

open Classical in
/-- Collect the root coefficients at the projected pair. -/
noncomputable def tailCoefficient (X : StepOn 𝕜 n G G') (P : Finset G') (e : EdgeOf G')
    (j : EdgeOf G' × EdgeOf G') : ℝ :=
  ∑' f : EdgeOf Lattice × EdgeOf Lattice, if tailKey X P e f = some j then
    X.O.root' (X.T'.lift e.1,e.2) f.1 * X.O.root' (X.T'.lift e.1,e.2) f.2 else 0

open Classical in
/-- The output tail row is a finite quadratic form in the coarse-bond differences. -/
theorem tailOut_readout (X : StepOn 𝕜 n G G') (s : StepState n G G') (P : Finset G')
    (e : EdgeOf G') (hf : Summable fun f => |X.O.root' (X.T'.lift e.1,e.2) f|) :
    (∑' f, X.tailOutSummand s P e f) =
      ∑ j ∈ X.T'.bondsIn P ×ˢ X.T'.bondsIn P,
        tailCoefficient X P e j * inner ℝ (X.T'.diff s.V j.1) (X.T'.diff s.V j.2) := by
  let a (f : EdgeOf Lattice × EdgeOf Lattice) :=
    X.O.root' (X.T'.lift e.1,e.2) f.1 * X.O.root' (X.T'.lift e.1,e.2) f.2
  let F (j : EdgeOf G' × EdgeOf G') :=
    inner ℝ (X.T'.diff s.V j.1) (X.T'.diff s.V j.2)
  have ha : Summable fun p => |a p| := by
    simpa only [a,abs_mul] using hf.mul_of_nonneg hf (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have he (f : EdgeOf Lattice × EdgeOf Lattice) :
      X.tailOutSummand s P e f = a f * (tailKey X P e f).elim 0 F := by
    unfold StepOn.tailOutSummand tailKey
    dsimp only
    split <;> simp [*,a,F]
  simp_rw [he]
  exact finite_series_readout _ a (tailKey X P e) F ha (tailKey_mem X P e)

open Classical in
theorem tailCoefficient_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (P : Finset G') (e : EdgeOf G') (j : EdgeOf G' × EdgeOf G')
    {B t : ℝ}
    (hf : Summable fun f => |X.O.root' (X.T'.lift e.1,e.2) f|)
    (hg : Summable fun f => |Y.O.root' (X.T'.lift e.1,e.2) f|)
    (hb : (∑' f, |X.O.root' (X.T'.lift e.1,e.2) f|) ≤ B)
    (hb' : (∑' f, |Y.O.root' (X.T'.lift e.1,e.2) f|) ≤ B)
    (hd : (∑' f, |X.O.root' (X.T'.lift e.1,e.2) f -
      Y.O.root' (X.T'.lift e.1,e.2) f|) ≤ t) :
    |tailCoefficient X P e j - tailCoefficient Y P e j| ≤ 2*B*t := by
  have hT : Y.T' = X.T' := by rw [h.same]
  have hkey : tailKey Y P e = tailKey X P e := by rw [h.same]; rfl
  have hd' := quadratic_series_difference hf hg hb hb' hd zero_le_one
    (fun f => if tailKey X P e f = some j then 1 else 0)
    (fun f => by split <;> norm_num)
  simpa only [tailCoefficient,hT,hkey,mul_ite,mul_one,mul_zero,one_mul] using hd'

end SigmaModel.WeightFactor
