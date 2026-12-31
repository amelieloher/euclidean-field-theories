module

public import SigmaModel.Proofs.Exp.WeightSplit.ReadGeometry

/-!
# Sample comparison for WeightSplit (L1485, L1505)

Fixed spins are restricted to the component and its Gaussian coordinates
are restricted to the buffered read set. The resulting sampled spins agree.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Restrict the fixed spins to the first part of a prescribed partition. -/
@[expose] noncomputable def fixedRead {E S T : Finset G} (he : E = S ∪ T) (η : Config E n) :
    Config S n := fun x => η ⟨x.val,he.symm ▸ Finset.mem_union_left T x.property⟩

private theorem mean_fixed_congr (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (q q' : Config G n)
    (h : ∀ x ∈ X.fixed B m, q x = q' x) (x : G) :
    X.mu ⟨B,m,V,q⟩ x = X.mu ⟨B,m,V,q'⟩ x := by
  have ha (r : RowOf G ⊕ G') : X.affine ⟨B,m,V,q⟩ r = X.affine ⟨B,m,V,q'⟩ r := by
    unfold StepOn.affine
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    simp only [StepOn.turnSq, StepOn.coord, h y hy]
  unfold StepOn.mu
  split
  · congr 1
    funext r
    exact ha r.val
  · rfl

private theorem fixedRead_same (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {B : Finset G'} {m : Finset (Mark G G')} {V : Config G' n}
    (he : X.fixed B m = X.fixed (supportUnion X.supp C) (StepOn.patternOf C) ∪
      X.fixed (supportUnion X.supp D) (StepOn.patternOf D))
    (η : Config (X.fixed B m) n) {x : G} (hx : x ∈ X.sites (supportUnion X.supp C)) :
    X.withFixed B m V η x =
      X.withFixed (supportUnion X.supp C) (StepOn.patternOf C) V (fixedRead he η) x := by
  by_cases hf : x ∈ X.fixed (supportUnion X.supp C) (StepOn.patternOf C)
  · have hB : x ∈ X.fixed B m := he.symm ▸ Finset.mem_union_left _ hf
    simp [StepOn.withFixed, hf, hB, fixedRead]
  · have hD : x ∉ X.fixed (supportUnion X.supp D) (StepOn.patternOf D) := by
      intro hn
      exact Finset.disjoint_left.mp (sites_disjoint X hg hc hdisj) hx
        (Finset.mem_filter.mp hn).1
    have hB : x ∉ X.fixed B m := by rw [he]; simp [hf,hD]
    simp [StepOn.withFixed, hf, hB]

/-- The sample on a local read site is unchanged by adding a disjoint component.
The Gaussian coordinates at that site are the only noise variables read by its chart. -/
theorem sample_restrict (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {B : Finset G'} {m : Finset (Mark G G')}
    (hB : B = supportUnion X.supp C ∪ supportUnion X.supp D)
    (hm : m = StepOn.patternOf (C ∪ D)) {V : Config G' n}
    (he : X.fixed B m = X.fixed (supportUnion X.supp C) (StepOn.patternOf C) ∪
      X.fixed (supportUnion X.supp D) (StepOn.patternOf D))
    (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ)
    (W : X.free (supportUnion X.supp C) (StepOn.patternOf C) × Fin n → ℝ)
    {U : Finset G'} (hbuffer : wide X.g X.T' X.M 1 U ⊆ supportUnion X.supp C)
    (hsubset : U ⊆ supportUnion X.supp C) {x : G} (hx : x ∈ X.sites U)
    (hcoords : ∀ (hU : x ∈ X.free B m)
      (hC : x ∈ X.free (supportUnion X.supp C) (StepOn.patternOf C)) i,
        Z (⟨x,hU⟩,i) = W (⟨x,hC⟩,i)) :
    X.sample B m V η Z x = X.sample (supportUnion X.supp C) (StepOn.patternOf C)
      V (fixedRead he η) W x := by
  subst B m
  let S := supportUnion X.supp C
  let B := S ∪ supportUnion X.supp D
  let m := StepOn.patternOf C
  let mU := StepOn.patternOf (C ∪ D)
  let qU := X.withFixed B mU V η
  let qC := X.withFixed S m V (fixedRead he η)
  have hxS := sites_mono X hsubset hx
  have hfree := free_union_iff X hg hc hM hdisj hxS
  have hμ : X.mu ⟨B,mU,V,qU⟩ x = X.mu ⟨S,m,V,qC⟩ x := by
    rw [mu_union_eq X hg hc ha hM hdisj hbuffer hx V qU]
    apply mean_fixed_congr X
    intro y hy
    exact fixedRead_same X hg hc hdisj he η (Finset.mem_filter.mp hy).1
  change X.sample B mU V η Z x = X.sample S m V (fixedRead he η) W x
  by_cases hU : x ∈ X.free B mU
  · have hC : x ∈ X.free S m := hfree.mp hU
    simp only [StepOn.sample, dite_eq_left hU, dite_eq_left hC]
    change chartSpin (X.parent V x)
        (X.mu ⟨B,mU,V,qU⟩ x + X.eps • tang (X.parent V x : Amb n)
          (WithLp.toLp 2 (fun i => Z (⟨x,hU⟩,i)))) =
      chartSpin (X.parent V x)
        (X.mu ⟨S,m,V,qC⟩ x + X.eps • tang (X.parent V x : Amb n)
          (WithLp.toLp 2 (fun i => W (⟨x,hC⟩,i))))
    rw [hμ, show (fun i => Z (⟨x,hU⟩,i)) = (fun i => W (⟨x,hC⟩,i)) from
      funext (hcoords hU hC)]
  · have hC : x ∉ X.free S m := fun h => hU (hfree.mpr h)
    simp only [StepOn.sample, dite_eq_right hU, dite_eq_right hC]
    exact fixedRead_same X hg hc hdisj he η hxS

end SigmaModel.ExpWeightSplit

