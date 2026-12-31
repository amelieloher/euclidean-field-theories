module

public import SigmaModel.Proofs.Gap.RatioPolynomial.Masses
public import SigmaModel.Defs.Gap.Annulus

/-!
# The Bayes step

Target: `GapRatioPolynomial`, P2:L6034–6038. A set `Z` separates `S` from `T`. If events on
`Z` that are rare for the unconditioned law stay rare after prescribing `S ∪ T`, then the
density ratio of `S` and `T` is bounded.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRatioPolynomial

open Gap

variable {X : Type} [MeasurableSpace X]

/-- All-point bound on the density ratio from rarity control on a separating set. -/
theorem exp_logRatio_le (hcd : GapConditionalDensity.Stmt) (hdi : GapDirectInfluence.Stmt)
    (v : VertexLaw X) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hinc : v.increments C c)
    {A S T Z : v.Sites} (hSA : S ⊆ A) (hZA : Disjoint Z A) (hTA : Disjoint T A)
    (hTZ : Disjoint T Z) (q : v.Array) {K σ : ℝ}
    (hK : interaction C c A (Finset.univ \ (A ∪ Z)) ≤ K) {p : ℝ≥0∞} (hp : p ≤ 1/4)
    (hrare : rareBound (v.given (S ∪ T) q) v.law Z σ p) :
    Real.exp (v.logRatio S T q) ≤ 2 * Real.exp (2 * K + 2 * σ) := by
  obtain ⟨hmass, hlaw, hdens⟩ := hcd X v C c hC hc hinc
  have hpos : ∀ (U : v.Sites) (y : v.Array), 0 < v.mass U y := fun U y => (hmass U).2 y
  have hST : Disjoint S T := Finset.disjoint_of_subset_left hSA hTA.symm
  have hSZ : Disjoint S Z := Finset.disjoint_of_subset_left hSA hZA.symm
  -- densities of the coordinates in `Z`
  set ext : (Z → X) → v.Array := fun z x => if h : x ∈ Z then z ⟨x, h⟩ else q x with hext
  have hextm : Measurable ext := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases hx : x ∈ Z
    · simpa only [hext, hx, dite_true] using measurable_pi_apply (⟨x, hx⟩ : Z)
    · simp only [hext, hx, dite_false, measurable_const]
  set lam : Measure (Z → X) := Measure.pi fun _ : Z => v.base with hlam
  set dens : v.Sites → (Z → X) → ℝ :=
    fun P z => v.conditionalDensity Z P (ext z) with hdensdef
  have hdm : ∀ P : v.Sites, Disjoint Z P → Measurable fun z => ENNReal.ofReal (dens P z) :=
    fun P hP => (((hdens Z P hP).1).comp hextm).ennreal_ofReal
  have hmarg : ∀ P : v.Sites, Disjoint Z P →
      marginal (v.given P q) Z = lam.withDensity fun z => ENNReal.ofReal (dens P z) :=
    fun P hP => ((hdens Z P hP).2 q).2.2.2
  have hprob : ∀ P : v.Sites, Disjoint Z P → IsProbabilityMeasure (v.given P q) :=
    fun P hP => ((hdens Z P hP).2 q).1
  have hZS : Disjoint Z S := hSZ.symm
  have hZT : Disjoint Z T := hTZ.symm
  have hZST : Disjoint Z (S ∪ T) := Finset.disjoint_union_right.mpr ⟨hZS, hZT⟩
  have hZ0 : Disjoint Z (∅ : v.Sites) := Finset.disjoint_empty_right _
  have hρ : marginal v.law Z = lam.withDensity fun z => ENNReal.ofReal (dens ∅ z) := by
    rw [← given_empty v q]
    exact hmarg ∅ hZ0
  have hmprob : ∀ P : v.Sites, Disjoint Z P →
      IsProbabilityMeasure (marginal (v.given P q) Z) := by
    intro P hP
    have := hprob P hP
    unfold marginal
    infer_instance
  have hρprob : IsProbabilityMeasure (marginal v.law Z) := by
    rw [← given_empty v q]
    exact hmprob ∅ hZ0
  have hπprob := hmprob (S ∪ T) hZST
  -- the events where one of the one-sided densities is large
  set E : v.Sites → Set (Z → X) :=
    fun P => {z | ENNReal.ofReal (Real.exp σ) * ENNReal.ofReal (dens ∅ z) <
      ENNReal.ofReal (dens P z)} with hE
  have hEm : ∀ P : v.Sites, Disjoint Z P → MeasurableSet (E P) := fun P hP =>
    measurableSet_lt ((hdm ∅ hZ0).const_mul _) (hdm P hP)
  have hEρ : ∀ P : v.Sites, Disjoint Z P →
      marginal v.law Z (E P) ≤ ENNReal.ofReal (Real.exp (-σ)) := by
    intro P hP
    have hinv : ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (Real.exp σ) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    have hpt : ∀ z ∈ E P, ENNReal.ofReal (dens ∅ z) ≤
        ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (dens P z) := by
      intro z hz
      calc ENNReal.ofReal (dens ∅ z)
          = ENNReal.ofReal (Real.exp (-σ)) *
              (ENNReal.ofReal (Real.exp σ) * ENNReal.ofReal (dens ∅ z)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ _ := by
            gcongr
            exact le_of_lt hz
    have h1 : (lam.withDensity fun z => ENNReal.ofReal (dens P z)) (E P) ≤ 1 := by
      have := hmprob P hP
      rw [← hmarg P hP]
      exact prob_le_one
    rw [hρ, withDensity_apply _ (hEm P hP)]
    refine (setLIntegral_mono ((hdm P hP).const_mul _) hpt).trans ?_
    rw [lintegral_const_mul _ (hdm P hP), ← withDensity_apply _ (hEm P hP)]
    exact (mul_le_mul_right h1 _).trans (mul_one _).le
  set G : Set (Z → X) := (E S ∪ E T)ᶜ with hG
  have hGm : MeasurableSet G := ((hEm S hZS).union (hEm T hZT)).compl
  have hGπ : (1/2 : ℝ≥0∞) ≤ marginal (v.given (S ∪ T) q) Z G := by
    have hbad : marginal (v.given (S ∪ T) q) Z (E S ∪ E T) ≤ 1/2 := by
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add ((hrare _ (hEm S hZS) (hEρ S hZS)).trans hp)
        ((hrare _ (hEm T hZT) (hEρ T hZT)).trans hp)).trans (le_of_eq ?_)
      rw [ENNReal.div_add_div_same, one_add_one_eq_two,
        ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    rw [hG, prob_compl_eq_one_sub ((hEm S hZS).union (hEm T hZT))]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    refine (add_le_add le_rfl hbad).trans (le_of_eq ?_)
    rw [ENNReal.add_halves]
  -- the pointwise comparison on the good set
  set J : ℝ := v.density (S ∪ T) q / (v.density S q * v.density T q) with hJ
  have hdpos : ∀ U : v.Sites, 0 < v.density U q := fun U => div_pos (hpos _ _) (hpos _ _)
  have hJ0 : 0 < J := div_pos (hdpos _) (mul_pos (hdpos _) (hdpos _))
  set M : ℝ := Real.exp (2 * K + 2 * σ) with hM
  have hpt : ∀ z ∈ G, ENNReal.ofReal J * ENNReal.ofReal (dens (S ∪ T) z) ≤
      ENNReal.ofReal M * ENNReal.ofReal (dens ∅ z) := by
    intro z hz
    rw [← ENNReal.ofReal_mul hJ0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := ext z with hy
    have hcdpos : ∀ P U : v.Sites, 0 < v.conditionalDensity U P y :=
      fun P U => div_pos (hpos _ _) (hpos _ _)
    have hsmall : ∀ P : v.Sites, z ∉ E P → dens P z ≤ Real.exp σ * dens ∅ z := by
      intro P hzP
      have h : ENNReal.ofReal (dens P z) ≤
          ENNReal.ofReal (Real.exp σ) * ENNReal.ofReal (dens ∅ z) := le_of_not_gt hzP
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.exp_pos _).le (hcdpos ∅ Z).le)).mp h
    have hS' := hsmall S fun h => hz (Or.inl h)
    have hT' := hsmall T fun h => hz (Or.inr h)
    have hyq : ∀ U : v.Sites, Disjoint U Z → v.mass U q = v.mass U y := by
      intro U hU
      refine mass_congr v U fun i hi => ?_
      have hiZ : i ∉ Z := Finset.disjoint_left.mp hU hi
      simp [hy, hext, hiZ]
    have h0 : v.mass ∅ q = v.mass ∅ y := hyq ∅ (Finset.disjoint_empty_left _)
    have hJy : J = v.mass (S ∪ T) y * v.mass ∅ y / (v.mass S y * v.mass T y) := by
      have h0' := (hpos ∅ y).ne'
      rw [hJ]
      simp only [VertexLaw.density]
      rw [hyq S hSZ, hyq T hTZ, hyq (S ∪ T) (Finset.disjoint_union_left.mpr ⟨hSZ, hTZ⟩), h0]
      field_simp
    have hex := mass_exchange v hpos hdi hC hc hinc hSA hZA hTA y hK
    rw [Finset.union_left_comm S Z T, Finset.union_comm S Z] at hex
    have hd0 : dens ∅ z = v.mass Z y / v.mass ∅ y := by
      simp only [hdensdef, VertexLaw.conditionalDensity, Finset.union_empty, ← hy]
    have hdS : dens S z = v.mass (Z ∪ S) y / v.mass S y := rfl
    have hdT : dens T z = v.mass (Z ∪ T) y / v.mass T y := rfl
    have hdST : dens (S ∪ T) z = v.mass (Z ∪ (S ∪ T)) y / v.mass (S ∪ T) y := rfl
    have hgS : 0 < dens S z := hcdpos S Z
    have hgT : 0 < dens T z := hcdpos T Z
    have hg0 : 0 < dens ∅ z := hcdpos ∅ Z
    have hmZ := hpos Z y
    have hm0 := hpos ∅ y
    have hmS := hpos S y
    have hmT := hpos T y
    have hmST := hpos (S ∪ T) y
    have hstep : J * dens (S ∪ T) z ≤
        Real.exp (2 * K) * (dens S z * dens T z) * (v.mass ∅ y / v.mass Z y) := by
      have e1 : J * dens (S ∪ T) z =
          v.mass (Z ∪ (S ∪ T)) y * v.mass Z y *
            (v.mass ∅ y / (v.mass S y * v.mass T y * v.mass Z y)) := by
        rw [hJy, hdST]
        field_simp
      have e2 : Real.exp (2 * K) * (dens S z * dens T z) * (v.mass ∅ y / v.mass Z y) =
          Real.exp (2 * K) * (v.mass (Z ∪ S) y * v.mass (Z ∪ T) y) *
            (v.mass ∅ y / (v.mass S y * v.mass T y * v.mass Z y)) := by
        rw [hdS, hdT]
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hex
        (div_nonneg hm0.le (mul_nonneg (mul_nonneg hmS.le hmT.le) hmZ.le))
    refine hstep.trans ?_
    have hprod : dens S z * dens T z ≤ (Real.exp σ * dens ∅ z) * (Real.exp σ * dens ∅ z) :=
      mul_le_mul hS' hT' hgT.le (mul_nonneg (Real.exp_pos _).le hg0.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
      (div_nonneg hm0.le hmZ.le)).trans (le_of_eq ?_)
    have hMeq : M = Real.exp (2 * K) * (Real.exp σ * Real.exp σ) := by
      rw [hM, two_mul σ, Real.exp_add, Real.exp_add]
    have hd1 : dens ∅ z * (v.mass ∅ y / v.mass Z y) = 1 := by
      rw [hd0]
      field_simp
    calc Real.exp (2 * K) * (Real.exp σ * dens ∅ z * (Real.exp σ * dens ∅ z)) *
          (v.mass ∅ y / v.mass Z y)
        = Real.exp (2 * K) * (Real.exp σ * Real.exp σ) * dens ∅ z *
            (dens ∅ z * (v.mass ∅ y / v.mass Z y)) := by ring
      _ = M * dens ∅ z := by rw [hd1, mul_one, hMeq]
  -- integrate over the good set
  have hint : ENNReal.ofReal J * marginal (v.given (S ∪ T) q) Z G ≤ ENNReal.ofReal M := by
    rw [hmarg _ hZST, withDensity_apply _ hGm, ← lintegral_const_mul _ (hdm _ hZST)]
    refine (setLIntegral_mono ((hdm ∅ hZ0).const_mul _) hpt).trans ?_
    rw [lintegral_const_mul _ (hdm ∅ hZ0), ← withDensity_apply _ hGm, ← hρ]
    exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le
  have hJM : ENNReal.ofReal J ≤ ENNReal.ofReal (2 * M) := by
    have h := (mul_le_mul_right hGπ (ENNReal.ofReal J)).trans hint
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal J = 2 * (ENNReal.ofReal J * (1/2)) := by
          rw [mul_left_comm, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
            mul_one]
      _ ≤ 2 * ENNReal.ofReal M := by gcongr
  have hfinal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg zero_le_two (Real.exp_pos _).le)).mp hJM
  unfold VertexLaw.logRatio
  rw [← hJ, Real.exp_log hJ0]
  exact hfinal

end SigmaModel.GapRatioPolynomial
