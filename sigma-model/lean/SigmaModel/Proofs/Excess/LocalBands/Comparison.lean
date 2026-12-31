module

public import SigmaModel.Proofs.Excess.LocalBands.Geometry
public import SigmaModel.Proofs.Excess.LocalBands.Variation
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal

/-! Common-square comparison for the localized band estimate, L7342–L7343. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CountLocalBands

noncomputable section

/-- Square marginal of a torus, indexed by the common plane square. -/
private def squareLaw {n R : ℕ} [NeZero R] (β : ℝ) (Q : Finset (Site 0 0)) :
    Measure (Config Q n) :=
  (torusLaw β R R n).map (fun q x => q (toTorus R x))

private theorem squareLaw_prob {n R : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site 0 0)) :
    IsProbabilityMeasure (squareLaw (n := n) (R := R) β Q) := by
  have := isProbabilityMeasure_torusLaw hn β R R
  unfold squareLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun (q : Config (Site R R) n) (x : Q) => q (toTorus R x))
      from Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable).2 inferInstance

/-- Read the square event estimate as a total variation bound for its finite marginal. -/
private theorem squareLaw_tv {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)) (o : Site 0 0) (b : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : SquareTVLe β R μ.1 o b δ) :
    Bg.tv (squareLaw (n := n) (R := R) β (square o b))
      (μ.1.map (fun q (x : square o b) => q x)) ≤ ENNReal.ofReal δ := by
  let f : Config (Site R R) n → Config (square o b) n := fun q x => q (toTorus R x)
  let g : Config (Site 0 0) n → Config (square o b) n := fun q x => q x
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have := squareLaw_prob (R := R) hn β (square o b)
  have : IsProbabilityMeasure μ.1 := μ.2
  have : IsProbabilityMeasure (μ.1.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let νR : ProbabilityMeasure (Config (square o b) n) :=
    ⟨squareLaw (R := R) β (square o b), inferInstance⟩
  let νP : ProbabilityMeasure (Config (square o b) n) := ⟨μ.1.map g, inferInstance⟩
  apply (Bg.TotalVariationReal.proof.{0, 0} _ νR νP δ hδ).1.mpr
  intro A hA
  change |((torusLaw β R R n).map f).real A - (μ.1.map g).real A| ≤ δ
  rw [Measure.real_def, Measure.real_def, Measure.map_apply hf hA, Measure.map_apply hg hA]
  exact h A hA

private def readLift {n R b : ℕ} [NeZero R] {o : Site R R} {S : Finset (Site R R)}
    (hb : b ≤ R) (hS : S ⊆ square o b) :
    Config (square (liftCorner o) b) n → Config S n :=
  fun q x => q ⟨squareLift o x, squareLift_mem hb (hS x.2)⟩

private def readImage {n R M : ℕ} (o : Site R R) (S : Finset (Site R R)) :
    Config (S.image (toTorus M ∘ squareLift o)) n → Config S n :=
  fun q x => q ⟨toTorus M (squareLift o x), Finset.mem_image_of_mem _ x.2⟩

private theorem readLift_original {n R b : ℕ} [NeZero R] {o : Site R R}
    {S : Finset (Site R R)} (hb : b ≤ R) (hS : S ⊆ square o b) :
    readLift (n := n) hb hS ∘
      (fun (q : Config (Site R R) n) (x : square (liftCorner o) b) => q (toTorus R x)) =
      fun q (x : S) => q x := by
  funext q x
  simp [readLift, project_squareLift]

private theorem readLift_smaller {n R M b : ℕ} [NeZero R] {o : Site R R}
    {S : Finset (Site R R)} (hb : b ≤ R) (hS : S ⊆ square o b) :
    readLift (n := n) hb hS ∘
      (fun (q : Config (Site M M) n) (x : square (liftCorner o) b) => q (toTorus M x)) =
      readImage o S ∘ (fun q (x : S.image (toTorus M ∘ squareLift o)) => q x) := rfl

/-- Transfer through the common square. Separate marginal projections of the smaller
torus can only decrease its joint-versus-product variation. -/
theorem compare_bands {n R M b : ℕ} [NeZero R] [NeZero M] (hn : 0 < n)
    (β : ℝ) (o : Site R R) (S T : Finset (Site R R)) (hb : b ≤ R)
    (hsub : S ∪ T ⊆ square o b)
    (μ : ProbabilityMeasure (Config (Site 0 0) n)) {δR δM : ℝ}
    (hδR : 0 ≤ δR) (hδM : 0 ≤ δM)
    (hR : SquareTVLe β R μ.1 (liftCorner o) b δR)
    (hM : SquareTVLe β M μ.1 (liftCorner o) b δM) :
    countBandTV (n := n) β S T ≤
      countBandTV (n := n) β (S.image (toTorus M ∘ squareLift o))
        (T.image (toTorus M ∘ squareLift o)) +
      3 * (ENNReal.ofReal δR + ENNReal.ofReal δM) := by
  classical
  let Q := square (liftCorner o) b
  let μR := squareLaw (n := n) (R := R) β Q
  let μM := squareLaw (n := n) (R := M) β Q
  have : IsProbabilityMeasure μR := squareLaw_prob hn β Q
  have : IsProbabilityMeasure μM := squareLaw_prob hn β Q
  have hS : S ⊆ square o b := Finset.Subset.trans Finset.subset_union_left hsub
  have hT : T ⊆ square o b := Finset.Subset.trans Finset.subset_union_right hsub
  let f := readLift (n := n) hb hS
  let g := readLift (n := n) hb hT
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hTV : Bg.tv μR μM ≤ ENNReal.ofReal δR + ENNReal.ofReal δM := by
    let μP := μ.1.map (fun q (x : Q) => q x)
    refine (Bg.TotalVariation.triangle μR μP μM).trans (add_le_add ?_ ?_)
    · exact squareLaw_tv hn β μ (liftCorner o) b hδR hR
    · rw [Bg.TotalVariation.symm μP μM]
      exact squareLaw_tv hn β μ (liftCorner o) b hδM hM
  have hchange := Bg.TotalVariation.joint_prod_change μR μM hf hg
  let rR : Config (Site R R) n → Config Q n := fun q x => q (toTorus R x)
  let rM : Config (Site M M) n → Config Q n := fun q x => q (toTorus M x)
  have hrR : Measurable rR := Measurable.of_eval fun _ => measurable_pi_apply _
  have hrM : Measurable rM := Measurable.of_eval fun _ => measurable_pi_apply _
  let p := readImage (n := n) (M := M) o S
  let q := readImage (n := n) (M := M) o T
  let fM : Config (Site M M) n → Config (S.image (toTorus M ∘ squareLift o)) n :=
    fun u x => u x
  let gM : Config (Site M M) n → Config (T.image (toTorus M ∘ squareLift o)) n :=
    fun u x => u x
  have hp : Measurable p := Measurable.of_eval fun _ => measurable_pi_apply _
  have hq : Measurable q := Measurable.of_eval fun _ => measurable_pi_apply _
  have hfM : Measurable fM := Measurable.of_eval fun _ => measurable_pi_apply _
  have hgM : Measurable gM := Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (torusLaw β M M n) := isProbabilityMeasure_torusLaw hn β M M
  have hpull := Bg.TotalVariation.joint_prod_map (torusLaw β M M n) hfM hgM hp hq
  have hRf : f ∘ rR = fun u (x : S) => u x := readLift_original hb hS
  have hRg : g ∘ rR = fun u (x : T) => u x := readLift_original hb hT
  have hMf : f ∘ rM = p ∘ fM := readLift_smaller hb hS
  have hMg : g ∘ rM = q ∘ gM := readLift_smaller hb hT
  have hRj : (fun u => (f u, g u)) ∘ rR = fun u =>
      ((fun x : S => u x), (fun x : T => u x)) := by
    funext u
    exact Prod.ext (congrFun hRf u) (congrFun hRg u)
  have hMj : (fun u => (f u, g u)) ∘ rM = fun u => (p (fM u), q (gM u)) := by
    funext u
    exact Prod.ext (congrFun hMf u) (congrFun hMg u)
  change Bg.tv ((Measure.map rR (torusLaw β R R n)).map (fun u => (f u, g u)))
    (((Measure.map rR (torusLaw β R R n)).map f).prod
      ((Measure.map rR (torusLaw β R R n)).map g)) ≤
    Bg.tv ((Measure.map rM (torusLaw β M M n)).map (fun u => (f u, g u)))
    (((Measure.map rM (torusLaw β M M n)).map f).prod
      ((Measure.map rM (torusLaw β M M n)).map g)) + 3 * Bg.tv μR μM at hchange
  rw [Measure.map_map (hf.prodMk hg) hrR, Measure.map_map hf hrR, Measure.map_map hg hrR,
    Measure.map_map (hf.prodMk hg) hrM, Measure.map_map hf hrM, Measure.map_map hg hrM,
    hRf, hRg, hRj, hMf, hMg, hMj] at hchange
  exact hchange.trans (add_le_add hpull (mul_le_mul_of_nonneg_left hTV (by positivity)))

end

end SigmaModel.CountLocalBands
