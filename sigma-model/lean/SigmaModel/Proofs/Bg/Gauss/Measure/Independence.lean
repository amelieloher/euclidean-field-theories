module

public import SigmaModel.Statements.Bg.Gauss.Independence

/-!
# DisjointProductIntegral

Product factorisation at L1483–1485 and L1501–1505. The restriction to a support
and the induction on factors adapt balaban-lean, `Balaban/Polymer/Mayer.lean`
(Apache-2.0, `LICENSE`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

private theorem indepFun_of_disjoint_supports
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {s t : Finset ι} {f g : (∀ i, X i) → 𝕜} (hst : Disjoint s t)
    (hf : Measurable f) (hg : Measurable g)
    (hfs : DependsOn f (s : Set ι)) (hgt : DependsOn g (t : Set ι)) :
    IndepFun f g (Measure.pi μ) := by
  classical
  let x₀ (i : ι) : X i := (nonempty_of_isProbabilityMeasure (μ i)).some
  let extend (u : Finset ι) (x : ∀ i : u, X i) (i : ι) : X i :=
    if h : i ∈ u then x ⟨i, h⟩ else x₀ i
  have hm (u : Finset ι) : Measurable (extend u) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i ∈ u
    · simpa [extend, h] using (measurable_pi_apply (X := fun i : u => X i) ⟨i, h⟩)
    · simp [extend, h]
  have factor (u : Finset ι) (p : (∀ i, X i) → 𝕜) (hp : DependsOn p (u : Set ι)) :
      p ∘ extend u ∘ (fun x (i : u) => x i) = p := by
    funext x
    exact hp (fun i hi => by simp [extend, Finset.mem_coe.mp hi])
  have hind : iIndepFun (fun i (x : ∀ i, X i) => x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (hind.indepFun_finset s t hst measurable_pi_apply).comp
    (hf.comp (hm s)) (hg.comp (hm t))
  rwa [Function.comp_assoc, factor s f hfs, Function.comp_assoc, factor t g hgt] at h

theorem DisjointProductIntegral.proof : DisjointProductIntegral.Stmt := by
  intro 𝕜 ι κ _ _ X _ μ _ s S F hd hs hf
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have incl {j : κ} (hj : j ∈ s) : j ∈ insert k s := Finset.mem_insert_of_mem hj
    obtain ⟨hi, he⟩ := ih (fun _ ha _ hb hab => hd (incl ha) (incl hb) hab)
      (fun _ hj => hs _ (incl hj)) (fun _ hj => hf _ (incl hj))
    have hprod : Measurable (fun x => ∏ j ∈ s, F j x) :=
      Finset.measurable_prod _ (fun _ hj => (hf _ (incl hj)).1)
    have hdep : DependsOn (fun x => ∏ j ∈ s, F j x) (s.biUnion S : Set ι) := by
      intro x y hxy
      exact Finset.prod_congr rfl fun j hj =>
        hs j (incl hj) (fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩))
    have hdis : Disjoint (S k) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => hd (Finset.mem_insert_self k s) (incl hj) (fun e => hk (e ▸ hj))
    have hfk := hf k (Finset.mem_insert_self k s)
    have hind := indepFun_of_disjoint_supports μ hdis hfk.1 hprod
      (hs k (Finset.mem_insert_self k s)) hdep
    simp only [Finset.prod_insert hk]
    exact ⟨hind.integrable_mul hfk.2 hi,
      (hind.integral_fun_mul_eq_mul_integral hfk.1.aestronglyMeasurable
        hprod.aestronglyMeasurable).trans (congrArg (fun z => (∫ x, F k x ∂Measure.pi μ) * z) he)⟩

end SigmaModel.Bg

