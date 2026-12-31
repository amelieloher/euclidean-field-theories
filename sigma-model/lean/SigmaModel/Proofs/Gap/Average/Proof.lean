module

public import SigmaModel.Statements.Gap.Actual
public import SigmaModel.Statements.Tilt.Local
public import SigmaModel.Statements.Cal.Support
public import SigmaModel.Statements.Cal.Reference
import SigmaModel.Proofs.Gap.Average.Lift
import SigmaModel.Proofs.Gap.Average.Window
import SigmaModel.Proofs.Gap.ConditionalDensity.Oscillation
import SigmaModel.Proofs.Gap.TiltLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `GapAverage`: local laws with prescribed exterior, P2:L5808–5837

The conditional law of a square `Q` of the actual vertex grid, and the unconditional law, are both
compared with the reference law on a square of the same side. By `GapSeam` the conditional
densities of the two squares differ by a factor at most `e^{Ch}`, for all exteriors, so each of
the two marginals on `Q` is the marginal of a change of the reference law with entropy at most
`Ch = o(h^2)`. The local law `TiltLocal` applies to both, and the triangle inequality gives the
claim. `CalSamplingIncrements` gives the measurability and the bounds of the two energies.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapAverage

open Gap Compact Cal Stiff

private theorem tv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → β} (hf : Measurable f) :
    Bg.tv (μ.map f) (ν.map f) ≤ Bg.tv μ ν := by
  refine iSup₂_le fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => (μ A - ν A) + (ν A - μ A))
    (f ⁻¹' A) (hf hA)

private theorem tv_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    Bg.tv μ ν = Bg.tv ν μ := by
  simp only [Bg.tv, add_comm]

private theorem tv_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α) :
    Bg.tv μ ρ ≤ Bg.tv μ ν + Bg.tv ν ρ := by
  refine iSup₂_le fun A hA => ?_
  have h1 : (μ A - ν A) + (ν A - μ A) ≤ Bg.tv μ ν :=
    le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => (μ A - ν A) + (ν A - μ A)) A hA
  have h2 : (ν A - ρ A) + (ρ A - ν A) ≤ Bg.tv ν ρ :=
    le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => (ν A - ρ A) + (ρ A - ν A)) A hA
  refine le_trans ?_ (add_le_add h1 h2)
  calc (μ A - ρ A) + (ρ A - μ A)
      ≤ ((μ A - ν A) + (ν A - ρ A)) + ((ρ A - ν A) + (ν A - μ A)) :=
        add_le_add tsub_le_tsub_add_tsub tsub_le_tsub_add_tsub
    _ = ((μ A - ν A) + (ν A - μ A)) + ((ν A - ρ A) + (ρ A - ν A)) := by ac_rfl

private theorem tv_ne_top {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩) (iSup₂_le fun A _ => ?_)
  exact add_le_add (tsub_le_self.trans (measure_mono (Set.subset_univ _)))
    (tsub_le_self.trans (measure_mono (Set.subset_univ _)))

/-- The centres whose ball lies in the square, in local labels. -/
private theorem centres_eq {w h u : ℕ} [NeZero w] (hw : 2 * h ≤ w) (o : Site w w)
    [DecidablePred (Inner h u)]
    [DecidablePred fun x : Site w w => neighbourhood {x} u ⊆ square o h] :
    (square o h).filter (fun x => neighbourhood {x} u ⊆ square o h) =
      (Finset.univ.filter (Inner h u)).image (place o) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨i, rfl⟩ := (mem_square_iff o x).mp hx
    exact ⟨i, (neighbourhood_subset_iff hw o i).mp hs, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(mem_square_iff o _).mpr ⟨i, rfl⟩, (neighbourhood_subset_iff hw o i).mpr hi⟩

/-- The marginal on a set of the square is read off the marginal in local labels, hence off the
marginal of a law on another period with the same values there. -/
private theorem marginal_eq {X : Type*} [MeasurableSpace X] {w w' h : ℕ} (o : Site w w)
    (o' : Site w' w') (T : Finset (Site w w)) (T' : Finset (Site w' w'))
    (idx : T → Fin h × Fin h) (hidx : ∀ x : T, place o (idx x) = x.val)
    (hidx' : ∀ x, place o' (idx x) ∈ T') (ρ : Measure (Site w w → X))
    (μ : Measure (Site w' w' → X))
    (hρ : ρ.map (squareRead (h := h) o) = μ.map (squareRead (h := h) o')) :
    marginal ρ T = (μ.map (Cal.restrictField T')).map
      fun b x => b ⟨place o' (idx x), hidx' x⟩ := by
  have hem : Measurable fun (a : Fin h × Fin h → X) (x : T) => a (idx x) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hkm : Measurable fun (b : T' → X) (x : T) => b ⟨place o' (idx x), hidx' x⟩ :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hrm : Measurable (Cal.restrictField (X := X) T') :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have e1 : (fun (p : Site w w → X) (x : T) => p x.val) =
      (fun a x => a (idx x)) ∘ squareRead (h := h) o := by
    funext p x
    exact congrArg p (hidx x).symm
  have e2 : (fun (a : Fin h × Fin h → X) (x : T) => a (idx x)) ∘ squareRead (h := h) o' =
      (fun b x => b ⟨place o' (idx x), hidx' x⟩) ∘ Cal.restrictField (X := X) T' := rfl
  unfold marginal
  rw [e1, ← Measure.map_map hem (measurable_squareRead o), hρ,
    Measure.map_map hem (measurable_squareRead o'), e2, Measure.map_map hkm hrm]

/-- The comparison at one centre: both marginals against the reference on the second period. -/
private theorem tv_centre {X : Type*} [MeasurableSpace X] {w w' h u : ℕ} [NeZero w]
    [NeZero w'] (hw : 2 * h ≤ w) (hw' : 2 * h ≤ w') (o : Site w w) (o' : Site w' w')
    (i : Fin h × Fin h) (hi : Inner h u i) (ρ₁ ρ₂ : Measure (Site w w → X))
    (μ₁ μ₂ ν : Measure (Site w' w' → X)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h1 : ρ₁.map (squareRead (h := h) o) = μ₁.map (squareRead (h := h) o'))
    (h2 : ρ₂.map (squareRead (h := h) o) = μ₂.map (squareRead (h := h) o')) :
    Bg.tv (marginal ρ₁ (neighbourhood {place o i} u))
        (marginal ρ₂ (neighbourhood {place o i} u)) ≤
      Bg.tv (μ₁.map (Cal.restrictField (neighbourhood {place o' i} u)))
          (ν.map (Cal.restrictField (neighbourhood {place o' i} u))) +
        Bg.tv (μ₂.map (Cal.restrictField (neighbourhood {place o' i} u)))
          (ν.map (Cal.restrictField (neighbourhood {place o' i} u))) ∧
    Bg.tv (marginal ρ₁ (neighbourhood {place o i} u))
        (marginal ρ₂ (neighbourhood {place o i} u)) ≠ ∞ := by
  choose idx hidx hidx' using fun x : neighbourhood {place o i} u =>
    exists_label hw hw' o o' i hi x.val x.property
  rw [marginal_eq o o' _ _ idx hidx hidx' ρ₁ μ₁ h1,
    marginal_eq o o' _ _ idx hidx hidx' ρ₂ μ₂ h2]
  have hrm : Measurable (Cal.restrictField (X := X) (neighbourhood {place o' i} u)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (μ₁.map (Cal.restrictField (neighbourhood {place o' i} u))) :=
    (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ₂.map (Cal.restrictField (neighbourhood {place o' i} u))) :=
    (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have hkm : Measurable fun (b : neighbourhood {place o' i} u → X)
      (x : neighbourhood {place o i} u) => b ⟨place o' (idx x), hidx' x⟩ :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hle := tv_map_le (μ₁.map (Cal.restrictField (neighbourhood {place o' i} u)))
    (μ₂.map (Cal.restrictField (neighbourhood {place o' i} u))) hkm
  refine ⟨hle.trans ?_, ne_top_of_le_ne_top (tv_ne_top _ _) hle⟩
  refine (tv_triangle _ (ν.map (Cal.restrictField (neighbourhood {place o' i} u))) _).trans
    (le_of_eq ?_)
  rw [tv_comm (ν.map (Cal.restrictField (neighbourhood {place o' i} u)))]

/-- Two changes of one law on a second period, with the two marginals on the square, and the local
law for both bound the local error. -/
private theorem localError_le {X : Type*} [MeasurableSpace X] (v v' : VertexLaw X) {h u : ℕ}
    (hw : 2 * h ≤ v.w) (hw' : 2 * h ≤ v'.w) (o : Site v.w v.w) (o' : Site v'.w v'.w)
    (q : v.Array) (μ₁ μ₂ : Measure v'.Array) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure v'.law]
    (h1 : (v.given (Finset.univ \ square o h) q).map (squareRead (h := h) o) =
      μ₁.map (squareRead (h := h) o'))
    (h2 : v.law.map (squareRead (h := h) o) = μ₂.map (squareRead (h := h) o'))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (l1 : Tilt.windowVariation μ₁ v'.law (square o' h) h u ≤ ENNReal.ofReal δ)
    (l2 : Tilt.windowVariation μ₂ v'.law (square o' h) h u ≤ ENNReal.ofReal δ) :
    v.localError o h u q ≤ 2 * δ := by
  classical
  have hh : h ≤ v.w := by omega
  have hh' : h ≤ v'.w := by omega
  obtain ⟨f, hf⟩ : ∃ f : Fin h × Fin h → ℝ≥0∞, f = fun i =>
      Bg.tv (marginal (v.given (Finset.univ \ square o h) q) (neighbourhood {place o i} u))
        (marginal v.law (neighbourhood {place o i} u)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Measure v'.Array → Fin h × Fin h → ℝ≥0∞, g = fun μ i =>
      Bg.tv (μ.map (Cal.restrictField (neighbourhood {place o' i} u)))
        (v'.law.map (Cal.restrictField (neighbourhood {place o' i} u))) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin h × Fin h), I = Finset.univ.filter (Inner h u) :=
    ⟨_, rfl⟩
  have hfg : ∀ i ∈ I, f i ≤ g μ₁ i + g μ₂ i ∧ f i ≠ ∞ := by
    intro i hi
    rw [hI] at hi
    rw [hf, hg]
    exact tv_centre hw hw' o o' i (Finset.mem_filter.mp hi).2 _ _ μ₁ μ₂ v'.law h1 h2
  have window : ∀ μ : Measure v'.Array,
      Tilt.windowVariation μ v'.law (square o' h) h u = (∑ i ∈ I, g μ i) / (h : ℝ≥0∞)^2 := by
    intro μ
    rw [Tilt.windowVariation, Tilt.interiorCentres, centres_eq hw' o',
      Finset.sum_image (injective_place hh' o').injOn, hI, hg]
  have local_eq : v.localError o h u q = (1 / (h : ℝ)^2) * ∑ i ∈ I, (f i).toReal := by
    rw [VertexLaw.localError, centres_eq hw o, Finset.sum_image (injective_place hh o).injOn,
      hI, hf]
  have hsum : (∑ i ∈ I, f i) / (h : ℝ≥0∞)^2 ≤ ENNReal.ofReal (2 * δ) := by
    rw [two_mul, ENNReal.ofReal_add hδ hδ]
    refine le_trans ?_ (add_le_add ((window μ₁).symm.le.trans l1) ((window μ₂).symm.le.trans l2))
    rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
    exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i hi => (hfg i hi).1) _
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hsum
  rw [ENNReal.toReal_div, ENNReal.toReal_sum fun i hi => (hfg i hi).2, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at hreal
  rw [local_eq, one_div_mul_eq_div]
  exact hreal

/-- One-site increments bound the energy on a torus with two sites. -/
private theorem energy_bounded {X : Type*} [MeasurableSpace X] [Nonempty X] {w : ℕ} [NeZero w]
    (hw : 2 ≤ w) (A : (Site w w → X) → ℝ) (d : Site w w → Site w w → ℝ) {C c : ℝ}
    (h : ∀ (q : Site w w → X) (z z' : Site w w) (a b : X), z ≠ z' →
      |A (Function.update q z a) - A q| + Real.exp (c * d z z') *
        |A (Function.update (Function.update q z a) z' b) - A (Function.update q z' b) -
          A (Function.update q z a) + A q| ≤ C) :
    ∃ B : ℝ, ∀ q, |A q| ≤ B := by
  have : Fact (1 < w) := ⟨hw⟩
  have one : ∀ q z a, |A (Function.update q z a) - A q| ≤ C := by
    intro q z a
    obtain ⟨z', hz⟩ := exists_ne z
    exact (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans
      (h q z z' a a hz.symm)
  obtain ⟨q₀⟩ : Nonempty (Site w w → X) := inferInstance
  refine ⟨|A q₀| + C * (Finset.univ : Finset (Site w w)).card, fun q => ?_⟩
  have h1 := GapConditionalDensity.abs_sub_le_card A C one Finset.univ q q₀ (by simp)
  have h2 := abs_sub_abs_le_abs_sub (A q) (A q₀)
  linarith

/-- The reference vertex grid is at least four times as long as the actual one. -/
private theorem four_mul_side_le (s : Schedule) (hm : 0 < s.mesh) :
    4 * (s.sideAt false s.J / s.mesh) ≤ s.sideAt true s.J / s.mesh := by
  have h : s.sideAt true s.J = s.mesh * ((4 * (s.sideAt false s.J + 1) + s.mesh - 1) / s.mesh) := by
    simp [Schedule.sideAt, referenceSide, referenceTerminal]
  rw [h, Nat.mul_div_cancel_left _ hm, Nat.le_div_iff_mul_le hm, mul_assoc]
  have := Nat.div_mul_le_self (s.sideAt false s.J) s.mesh
  omega

end SigmaModel.GapAverage

namespace SigmaModel

open Gap Compact Cal Stiff GapAverage

/-- `l.gap.average`, P2:L5808–5837. -/
theorem GapAverage.proof_of (localLaw : TiltLocal.Stmt) (supp : CalOutputSupport.Stmt)
    (seam : GapSeam.Stmt) (incr : CalSamplingIncrements.Stmt) : GapAverage.Stmt := by
  refine Cal.forLargeRules_mono ?_ (tiltLocal_plain localLaw supp)
  intro r hr ⟨H₁, hH₁, loc⟩
  obtain ⟨H₂, -, seam⟩ := seam r hr
  obtain ⟨H₃, -, incr⟩ := incr r hr
  refine ⟨max H₁ (max H₂ H₃), hH₁.trans (le_max_left _ _), fun H hH u ε hε => ?_⟩
  obtain ⟨C, β₁, hC, hβ₁, seam⟩ := seam H (((le_max_left _ _).trans (le_max_right _ _)).trans hH)
  obtain ⟨Ci, ci, -, -, incr⟩ :=
    incr H (((le_max_right _ _).trans (le_max_right _ _)).trans hH) 0
  obtain ⟨h₁, β₂, e, -, -, he, loc⟩ := loc H ((le_max_left _ _).trans hH) u (ε/2) (half_pos hε)
  refine ⟨max h₁ ⌈C/e⌉₊, max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro s hs D hsH hsβ E E' hE hE' hS hmat _ hm v h hh h1 h2 o z
  have : Nonempty (Cal.Vertex s.n) := nonempty_of_isProbabilityMeasure v.base
  have hsize : 4 * v.w ≤ s.sideAt true (Fin.last s.J) / s.mesh := by
    change 4 * (s.sideAt false s.J / s.mesh) ≤ s.sideAt true s.J / s.mesh
    exact four_mul_side_le s hs.2.2.2.1
  have : NeZero (s.sideAt true (Fin.last s.J) / s.mesh) :=
    ⟨by have := v.w_pos.out; omega⟩
  have hdepth : Cal.depth (Fin.last s.J) = 0 := by simp [Cal.depth]
  have iE := incr s hs D hsH false E hE (Fin.last s.J) hdepth
  have iE' := incr s hs D hsH true E' hE' (Fin.last s.J) hdepth
  set v' := referenceVertex E' r iE'.1 with hv'
  have hw : 2 * h ≤ v'.w := by
    change 2 * h ≤ s.sideAt true (Fin.last s.J) / s.mesh
    omega
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q : v.Array, |v.energy q| ≤ B :=
    energy_bounded (show 2 ≤ v.w by omega) v.energy (fun a b => (siteDist a b : ℝ)) iE.2
  obtain ⟨B', hB'⟩ : ∃ B : ℝ, ∀ q : v'.Array, |v'.energy q| ≤ B :=
    energy_bounded (show 2 ≤ v'.w by omega) v'.energy (fun a b => (siteDist a b : ℝ)) iE'.2
  have := isProbabilityMeasure_law v hB
  have := isProbabilityMeasure_law v' hB'
  have := isProbabilityMeasure_given v hB (Finset.univ \ square o h) z
  let o' : Site v'.w v'.w := 0
  have hcomp := seam s hs D hsH ((le_max_left _ _).trans hsβ) E E' hE hE' hS hmat hm iE'.1
    o o' h h1 h2 hw
  have dom : ∀ q y, squareLaw v h o q ≤
      ENNReal.ofReal (Real.exp (C * h)) • squareLaw v' h o' y :=
    squareLaw_le v v' o o' rfl (by omega) (by omega) hB hB' hcomp
  -- both marginals on the square are dominated by that of the reference
  set c := ENNReal.ofReal (Real.exp (C * h)) with hc
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have domRef : ∀ q, squareLaw v h o q ≤ c • v'.law.map (squareRead (h := h) o') := by
    intro q
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul, law_map_squareRead_apply v' o' (by omega) hB' hA,
      ← lintegral_const_mul' _ _ hctop]
    calc squareLaw v h o q A = ∫⁻ _, squareLaw v h o q A ∂v'.law := by simp
      _ ≤ ∫⁻ y, c * squareLaw v' h o' y A ∂v'.law := lintegral_mono fun y => dom q y A
  have domLaw : v.law.map (squareRead (h := h) o) ≤ c • v'.law.map (squareRead (h := h) o') := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [law_map_squareRead_apply v o (by omega) hB hA]
    calc ∫⁻ q, squareLaw v h o q A ∂v.law
        ≤ ∫⁻ _, (c • v'.law.map (squareRead (h := h) o')) A ∂v.law :=
          lintegral_mono fun q => domRef q A
      _ = (c • v'.law.map (squareRead (h := h) o')) A := by simp
  have domGiven : (v.given (Finset.univ \ square o h) z).map (squareRead (h := h) o) ≤
      c • v'.law.map (squareRead (h := h) o') := by
    rw [given_map_squareRead v o (by omega)]
    exact domRef z
  -- the entropy is of order h, below the threshold of the local law
  have hent : C * h ≤ e * (h : ℝ)^2 := by
    have h3 : C / e ≤ (h : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hh))
    rw [div_le_iff₀ he] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) h)
    linarith
  have law : Tilt.LocalAt v'.law u h₁ e (ε/2) :=
    loc s hs D hsH ((le_max_right _ _).trans hsβ) E' hE'
  unfold Tilt.LocalAt at law
  have lift : ∀ π : Measure (Fin h × Fin h → Cal.Vertex s.n), IsProbabilityMeasure π →
      π ≤ c • v'.law.map (squareRead (h := h) o') →
      ∃ μ : Measure v'.Array, IsProbabilityMeasure μ ∧ π = μ.map (squareRead (h := h) o') ∧
        Tilt.windowVariation μ v'.law (square o' h) h u ≤ ENNReal.ofReal (ε/2) := by
    intro π _ hπ
    obtain ⟨μ, hμ, hmap, hkl⟩ :=
      exists_lift v'.law (squareRead (h := h) o') (measurable_squareRead o') π hπ
    have := hμ
    exact ⟨μ, hμ, hmap.symm,
      law o' h ((le_max_left _ _).trans hh) hw μ (hkl.trans (ENNReal.ofReal_le_ofReal hent))⟩
  obtain ⟨μ₁, _, m1, l1⟩ := lift _
    ((Measure.isProbabilityMeasure_map_iff (measurable_squareRead o).aemeasurable).mpr
      inferInstance) domGiven
  obtain ⟨μ₂, _, m2, l2⟩ := lift _
    ((Measure.isProbabilityMeasure_map_iff (measurable_squareRead o).aemeasurable).mpr
      inferInstance) domLaw
  have := localError_le v v' h2 hw o o' z μ₁ μ₂ m1 m2 (half_pos hε).le l1 l2
  linarith

end SigmaModel
