module

public import SigmaModel.Statements.Gap.Density
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! All-point conditional density averages for GapRatioUpgrade, P2:L6040–6045. -/

public section

open MeasureTheory

namespace SigmaModel.GapRatioUpgrade

open Gap

noncomputable section

@[expose] def fill {I X : Type*} [DecidableEq I] (S : Finset I) (q : I → X) (z : S → X) : I → X :=
  fun x => if h : x ∈ S then z ⟨x,h⟩ else q x

theorem measurable_fill {I X : Type*} [DecidableEq I] [MeasurableSpace X]
    (S : Finset I) (q : I → X) : Measurable (fill S q) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ S
  · simpa [fill, hx] using (measurable_pi_apply (X := fun _ : S => X) ⟨x,hx⟩)
  · simp [fill, hx]

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X}

theorem mass_congr {S : v.Sites} {q q' : v.Array} (h : ∀ x ∈ S, q x = q' x) :
    v.mass S q = v.mass S q' := by
  unfold VertexLaw.mass
  apply integral_congr_ae
  filter_upwards with z
  have he : probPatch S q z = probPatch S q' z := by
    funext x
    by_cases hx : x ∈ S
    · simp [probPatch, hx, h x hx]
    · simp [probPatch, hx]
  rw [he]

theorem density_congr {S : v.Sites} {q q' : v.Array} (h : ∀ x ∈ S, q x = q' x) :
    v.density S q = v.density S q' := by
  unfold VertexLaw.density
  rw [mass_congr h, mass_congr (S := ∅) (q := q) (q' := q') (by simp)]

theorem conditional_congr {S P : v.Sites} {q q' : v.Array}
    (h : ∀ x ∈ S ∪ P, q x = q' x) : v.conditionalDensity S P q = v.conditionalDensity S P q' := by
  unfold VertexLaw.conditionalDensity
  rw [mass_congr h, mass_congr (fun x hx => h x (Finset.mem_union_right _ hx))]

structure DensityFacts (v : VertexLaw X) (C : ℝ) : Prop where
  mass_pos : ∀ S q, 0 < v.mass S q
  law_prob : IsProbabilityMeasure v.law
  measurable_conditional : ∀ S P, Disjoint S P → Measurable (v.conditionalDensity S P)
  log_bound : ∀ S P, Disjoint S P → ∀ q, |Real.log (v.conditionalDensity S P q)| ≤ C*S.card
  marginal_given : ∀ S P, Disjoint S P → ∀ q,
    IsProbabilityMeasure (v.given P q) ∧
      marginal (v.given P q) S = (Measure.pi fun _ : S => v.base).withDensity
        (fun z => ENNReal.ofReal (v.conditionalDensity S P (fill S q z)))

theorem densityFacts (H : GapConditionalDensity.Stmt) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hv : v.increments C c) : DensityFacts v C := by
  obtain ⟨hm, hp, hd⟩ := H X v C c hC hc hv
  exact ⟨fun S => (hm S).2, hp, fun S P h => (hd S P h).1,
    fun S P h q => ((hd S P h).2 q).2.1 q,
    fun S P h q => ⟨((hd S P h).2 q).1, ((hd S P h).2 q).2.2.2⟩⟩

variable {C : ℝ}

theorem DensityFacts.cond_pos (h : DensityFacts v C)
    (S P : v.Sites) (q : v.Array) :
    0 < v.conditionalDensity S P q := div_pos (h.mass_pos _ _) (h.mass_pos _ _)

theorem conditional_empty (S : v.Sites) (q : v.Array) :
    v.conditionalDensity S ∅ q = v.density S q := by
  simp [VertexLaw.conditionalDensity, VertexLaw.density]

theorem DensityFacts.density_pos (h : DensityFacts v C)
    (S : v.Sites) (q : v.Array) :
    0 < v.density S q := div_pos (h.mass_pos _ _) (h.mass_pos _ _)

theorem given_empty (q : v.Array) : v.given ∅ q = v.law := by
  have hp : probPatch (∅ : v.Sites) q = id := by funext z x; simp [probPatch]
  simp [VertexLaw.given, VertexLaw.law, probPrescribedLaw, hp]

theorem DensityFacts.cond_bound (h : DensityFacts v C)
    (S P : v.Sites) (hSP : Disjoint S P) (q : v.Array) :
    v.conditionalDensity S P q ≤ Real.exp (C*S.card) :=
  (Real.log_le_iff_le_exp (h.cond_pos _ _ _)).mp
    ((le_abs_self _).trans (h.log_bound S P hSP q))

theorem DensityFacts.exp_ratio (h : DensityFacts v C)
    (S T : v.Sites) (q : v.Array) :
    Real.exp (v.logRatio S T q) = v.conditionalDensity S T q / v.density S q := by
  unfold VertexLaw.logRatio
  rw [Real.exp_log (div_pos (h.density_pos _ _) (mul_pos (h.density_pos _ _) (h.density_pos _ _)))]
  unfold VertexLaw.density VertexLaw.conditionalDensity
  field_simp [(h.mass_pos _ _).ne']

theorem ratio_symm (S T : v.Sites) (q : v.Array) :
    v.logRatio S T q = v.logRatio T S q := by
  simp [VertexLaw.logRatio, Finset.union_comm, mul_comm]

theorem DensityFacts.abs_ratio_le (h : DensityFacts v C)
    (S T : v.Sites) (hST : Disjoint S T) (q : v.Array) :
    |v.logRatio S T q| ≤ 2*C*S.card := by
  have he := h.exp_ratio S T q
  rw [← Real.log_exp (v.logRatio S T q), he,
    Real.log_div (h.cond_pos _ _ _).ne' (h.density_pos _ _).ne', ← conditional_empty]
  linarith [(abs_sub _ _).trans (add_le_add (h.log_bound S T hST q)
    (h.log_bound S ∅ (by simp) q))]

theorem DensityFacts.integral_conditional (h : DensityFacts v C)
    (S P : v.Sites) (hSP : Disjoint S P) (q : v.Array) :
    (∫ z : S → X, v.conditionalDensity S P (fill S q z) ∂Measure.pi (fun _ => v.base)) = 1 := by
  obtain ⟨hp, he⟩ := h.marginal_given S P hSP q
  have hm : Measurable (fun (a : v.Array) (x : S) => a x) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hu : marginal (v.given P q) S Set.univ = 1 := by
    rw [marginal, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (h.cond_pos _ _ _).le)
    ((h.measurable_conditional S P hSP).comp (measurable_fill S q)).aestronglyMeasurable,
    hu, ENNReal.toReal_one]

theorem DensityFacts.integral_marginal (h : DensityFacts v C)
    (S P : v.Sites) (hSP : Disjoint S P) (q : v.Array)
    {f : (S → X) → ℝ} :
    ∫ z, f z ∂marginal (v.given P q) S =
      ∫ z, v.conditionalDensity S P (fill S q z) * f z ∂Measure.pi (fun _ => v.base) := by
  have hm : Measurable (fun z => ENNReal.ofReal (v.conditionalDensity S P (fill S q z))) :=
    ((h.measurable_conditional _ _ hSP).comp (measurable_fill S q)).ennreal_ofReal
  rw [(h.marginal_given S P hSP q).2, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (h.cond_pos _ _ _).le, smul_eq_mul]

theorem log_ratio_bounds {x y e : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x/y)| ≤ e ↔ Real.exp (-e)*y ≤ x ∧ x ≤ Real.exp e*y := by
  rw [abs_le, Real.le_log_iff_exp_le (div_pos hx hy),
    Real.log_le_iff_le_exp (div_pos hx hy), le_div_iff₀ hy, div_le_iff₀ hy]

theorem DensityFacts.conditional_chain (h : DensityFacts v C)
    (S P U : v.Sites) (q : v.Array) :
    v.conditionalDensity S (P ∪ U) q * v.conditionalDensity U P q =
      v.conditionalDensity S P q * v.conditionalDensity U (S ∪ P) q := by
  unfold VertexLaw.conditionalDensity
  rw [show S ∪ (P ∪ U) = U ∪ (S ∪ P) by ac_rfl, Finset.union_comm U P]
  field_simp [(h.mass_pos _ _).ne']

theorem DensityFacts.conditional_average (h : DensityFacts v C)
    (S P U : v.Sites) (hUP : Disjoint U P) (hUSP : Disjoint U (S ∪ P)) (q : v.Array) :
    (∫ z, v.conditionalDensity S (P ∪ U) (fill U q z) ∂marginal (v.given P q) U) =
      v.conditionalDensity S P q := by
  rw [h.integral_marginal U P hUP q]
  have he (z : U → X) :
      v.conditionalDensity U P (fill U q z) * v.conditionalDensity S (P ∪ U) (fill U q z) =
        v.conditionalDensity S P q * v.conditionalDensity U (S ∪ P) (fill U q z) := by
    rw [mul_comm, h.conditional_chain, conditional_congr (q' := q) (S := S) (P := P)]
    intro x hx
    have hn := Finset.disjoint_left.mp hUSP.symm hx
    simp [fill, hn]
  simp_rw [he, integral_const_mul, h.integral_conditional U (S ∪ P) hUSP q, mul_one]

theorem DensityFacts.average_log_bound (h : DensityFacts v C)
    (S P U : v.Sites) (hU : Disjoint U (S ∪ P)) (hS : Disjoint S (P ∪ U))
    (q : v.Array) {a e : ℝ} (ha : 0 < a)
    (he : ∀ z, |Real.log (v.conditionalDensity S (P ∪ U) (fill U q z) / a)| ≤ e) :
    |Real.log (v.conditionalDensity S P q / a)| ≤ e := by
  have hUP := hU.mono_right (Finset.subset_union_right : P ⊆ S ∪ P)
  have hp := (h.marginal_given U P hUP q).1
  have hm : Measurable (fun (z : v.Array) (x : U) => z x) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure (marginal (v.given P q) U) := by
    constructor
    rw [marginal, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hi : Integrable (fun z => v.conditionalDensity S (P ∪ U) (fill U q z))
      (marginal (v.given P q) U) :=
    Integrable.of_bound
      ((h.measurable_conditional _ _ hS).comp (measurable_fill U q)).aestronglyMeasurable
      (Real.exp (C*S.card)) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (h.cond_pos _ _ _)]
        exact h.cond_bound _ _ hS _)
  have hb z := (log_ratio_bounds (h.cond_pos _ _ _) ha).mp (he z)
  rw [log_ratio_bounds (h.cond_pos _ _ _) ha, ← h.conditional_average S P U hUP hU q]
  constructor
  · simpa using integral_mono (integrable_const (Real.exp (-e)*a)) hi (fun z => (hb z).1)
  · simpa using integral_mono hi (integrable_const (Real.exp e*a)) (fun z => (hb z).2)

private theorem complement_complement {s : v.Sites} :
    Finset.univ \ (Finset.univ \ s) = s := by ext x; simp

private theorem disjoint_complement {s : v.Sites} : Disjoint (Finset.univ \ s) s :=
  Finset.disjoint_sdiff.symm

/-- Changing distant prescriptions after a fixed separator costs at most twice
the oscillation for fully prescribed data. The comparison uses all-point averages. -/
theorem DensityFacts.drop_prescriptions (h : DensityFacts v C)
    (direct : GapDirectInfluence.Stmt) {c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hv : v.increments C c) (S P U E : v.Sites)
    (hPU : Disjoint P U) (hS : Disjoint S (P ∪ U)) (hE : E ⊆ U) (q : v.Array) :
    |Real.log (v.conditionalDensity S (P ∪ E) q / v.conditionalDensity S P q)| ≤
      2 * interaction C c (Finset.univ \ (P ∪ U)) U := by
  let A := Finset.univ \ (P ∪ U)
  have hAU : Disjoint A U := disjoint_complement.mono_right Finset.subset_union_right
  have hSA : S ⊆ A := fun x hx => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, Finset.disjoint_left.mp hS hx⟩
  have full (V : v.Sites) (hV : V ⊆ U) (z : V → X) :
      |Real.log (v.conditionalDensity S (P ∪ U) (fill V q z) /
        v.conditionalDensity S (P ∪ U) q)| ≤ interaction C c A U := by
    have he : Finset.univ \ A = P ∪ U := complement_complement
    rw [← he]
    exact direct X v C c hC hc hv A U S hAU hSA _ q
      (fun x hx => by
        have hn : x ∉ V := fun hx' => hx (hV hx')
        simp [fill, hn])
  have hb : Disjoint U (S ∪ P) :=
    Finset.disjoint_union_right.mpr ⟨
      (hS.mono_right Finset.subset_union_right).symm, hPU.symm⟩
  have hbase := h.average_log_bound S P U hb hS q (h.cond_pos _ _ _) (full U le_rfl)
  have he : (P ∪ E) ∪ (U \ E) = P ∪ U := by
    rw [Finset.union_assoc, Finset.union_comm E, Finset.sdiff_union_of_subset hE]
  have hrest : Disjoint (U \ E) (S ∪ (P ∪ E)) := by
    rw [← Finset.union_assoc]
    exact Finset.disjoint_union_right.mpr
      ⟨hb.mono_left Finset.sdiff_subset, Finset.disjoint_sdiff.symm⟩
  have hnew := h.average_log_bound S (P ∪ E) (U \ E) hrest (he.symm ▸ hS) q
    (h.cond_pos S (P ∪ U) q) (fun z => by rw [he]; exact full _ Finset.sdiff_subset z)
  rw [Real.log_div (h.cond_pos _ _ _).ne' (h.cond_pos _ _ _).ne'] at hbase hnew ⊢
  calc
    _ = |(Real.log (v.conditionalDensity S (P ∪ E) q) -
          Real.log (v.conditionalDensity S (P ∪ U) q)) -
          (Real.log (v.conditionalDensity S P q) -
          Real.log (v.conditionalDensity S (P ∪ U) q))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end

end SigmaModel.GapRatioUpgrade
