module

public import SigmaModel.Proofs.Tilt.RectangleMoments.RectangleLaws
public import SigmaModel.Proofs.Tilt.RectangleMoments.ChangeOfMeasure
public import SigmaModel.Proofs.Tilt.RectangleMoments.Power
public import SigmaModel.Proofs.Tilt.RectangleMoments.MomentBounds

/-! Localized measures and localized powers for TiltRectangleMoments, P2:L5330–5351. -/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Compact Stiff Cal Tilt Gap

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
  {E : Reference D true} {k : Fin (s.J + 1)} [NeZero (s.sideAt true k / s.mesh)]
  {j : ℕ} {hj : j ≤ s.J} {A : Finset (Site 0 0)} {u : A × Fin s.n → ℝ}
  {h b : ℕ} {o : s.LevelSite true (Fin.last s.J)}

structure LocalData (E : Reference D true) (r : Rules) (k : Fin (s.J + 1))
    [NeZero (s.sideAt true k / s.mesh)] (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ) (o : s.LevelSite true (Fin.last s.J))
    (h b : ℕ) where
  valid : E.Valid r
  energy_measurable : Measurable (energy (K := s.mesh) E.samplers (E.W r.t k) r.a₂ r.cut)
  bounded_energy : GapAnnulus.Bounded (vertexData r E k energy_measurable)
  test_measurable : ∀ x, Measurable (vertexTest E k j hj A u x)
  bound : ℝ
  bound_one : 1 ≤ bound
  test_bound : ∀ x q, |vertexTest E k j hj A u x q| ≤ bound
  local_error : ℝ
  test_local : ∀ i : Tile h b, ∀ x ∈ trimmed o i 2, ∀ q,
    |vertexTest E k j hj A u x q -
        localTest E r k (vertexRectangle hs k o i) (vertexTest E k j hj A u x) q| ≤
      local_error

namespace LocalData

variable (L : LocalData E r k j hj A u o h b)

noncomputable abbrev law := vertexData r E k L.energy_measurable

noncomputable abbrev region (_L : LocalData E r k j hj A u o h b) (i : Tile h b) :=
  vertexRectangle hs k o i

noncomputable abbrev exterior (L : LocalData E r k j hj A u o h b) :=
  Finset.univ \ Finset.univ.biUnion L.region

@[expose] noncomputable def test (_L : LocalData E r k j hj A u o h b) (i : Tile h b)
    (x : s.LevelSite true (Fin.last s.J)) :=
  localTest E r k (vertexRectangle hs k o i) (vertexTest E k j hj A u x)

@[expose] noncomputable def fiber (L : LocalData E r k j hj A u o h b)
    (fixed : VArray s true k) (i : Tile h b) (w : VArray s true k) :=
  vertexGiven E r k (Finset.univ \ L.region i) (probPatch L.exterior w fixed)

theorem map_law : E.P.map (Run.ωApp k) = L.law.law :=
  (map_omegaApp r E L.valid k).trans (vertexData_law _ _ _ _).symm

theorem given_eq (S : L.law.Sites) (q : VArray s true k) :
    L.law.given S q = vertexGiven E r k S q := vertexData_given _ _ _ _ _ _

theorem test_factor (fixed : VArray s true k) (i : Tile h b)
    (x : s.LevelSite true (Fin.last s.J)) :
    ∃ f : (L.region i → Vertex s.n) → ℝ, Measurable f ∧
      L.test i x = f ∘ (L.region i).restrict ∧ ∀ z, |f z| ≤ L.bound := by
  obtain ⟨f, hf, hfac, hform⟩ := integral_given_factors L.bounded_energy (L.region i)
    fixed (L.test_measurable x)
  refine ⟨f, hf, funext fun w => ?_, fun z => ?_⟩
  · unfold test localTest
    rw [← L.given_eq]
    exact hfac w
  · rw [← hform]
    have := L.bounded_energy.isProbability_given (L.region i) (complete (L.region i) fixed z)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (μ := L.law.given (L.region i) (complete (L.region i) fixed z))
        (f := vertexTest E k j hj A u x) (C := L.bound)
        (Filter.Eventually.of_forall fun q => by simpa using L.test_bound x q)

theorem test_bound_local (q₀ : VArray s true k) (i : Tile h b)
    (x : s.LevelSite true (Fin.last s.J)) (z : VArray s true k) : |L.test i x z| ≤ L.bound := by
  obtain ⟨f, -, h, hf⟩ := L.test_factor q₀ i x
  rw [h]
  exact hf _

theorem measurable_test (q₀ : VArray s true k) (i : Tile h b)
    (x : s.LevelSite true (Fin.last s.J)) : Measurable (L.test i x) := by
  obtain ⟨f, hf, h, -⟩ := L.test_factor q₀ i x
  rw [h]
  exact hf.comp (measurable_read (v := L.law) (L.region i))

theorem measurable_fiber (fixed : VArray s true k) (i : Tile h b)
    (x : s.LevelSite true (Fin.last s.J)) (a : ℕ) :
    Measurable fun w => ∫ z, L.test i x z ^ a ∂L.fiber fixed i w := by
  let K := givenKernel L.bounded_energy L.exterior (Finset.univ \ L.region i) fixed
  have hm₀ : Measurable (fun v : L.exterior → Vertex s.n => ∫ z, L.test i x z ^ a ∂K v) :=
    (((L.measurable_test fixed i x).pow_const a).stronglyMeasurable.integral_kernel
      (κ := K)).measurable
  have hm : Measurable (fun v : VArray s true k => ∫ z, L.test i x z ^ a ∂K
      (L.exterior.restrict v)) :=
    hm₀.comp (measurable_read (v := L.law) L.exterior)
  have he (v : VArray s true k) : K (L.exterior.restrict v) = L.fiber fixed i v := by
    unfold K
    rw [givenKernel_apply, complete_restrict, L.given_eq, fiber]
  exact (funext (fun v => congrArg (fun μ => ∫ z, L.test i x z ^ a ∂μ) (he v))) ▸ hm

theorem power_error (q₀ : VArray s true k) (i : Tile h b) (a : ℕ)
    {x : s.LevelSite true (Fin.last s.J)} (hx : x ∈ trimmed o i 2)
    (μ : Measure (VArray s true k)) [IsProbabilityMeasure μ] :
    |(∫ z, L.test i x z ^ a ∂μ) - ∫ z, vertexTest E k j hj A u x z ^ a ∂μ| ≤
      a * L.bound ^ (a - 1) * L.local_error := by
  have hb : 0 ≤ L.bound := zero_le_one.trans L.bound_one
  have hpl (z : VArray s true k) : |L.test i x z ^ a| ≤ L.bound ^ a := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (L.test_bound_local q₀ i x z) _
  have hpr (z : VArray s true k) : |vertexTest E k j hj A u x z ^ a| ≤ L.bound ^ a := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (L.test_bound x z) _
  refine abs_integral_sub_le_const μ
    (Integrable.of_bound ((L.measurable_test q₀ i x).pow_const _).aestronglyMeasurable
      _ (.of_forall fun z => by simpa using hpl z))
    (Integrable.of_bound ((L.test_measurable x).pow_const _).aestronglyMeasurable
      _ (.of_forall fun z => by simpa using hpr z)) (fun z => ?_)
  have he : |L.test i x z - vertexTest E k j hj A u x z| ≤ L.local_error := by
    rw [abs_sub_comm, test]
    exact L.test_local i x hx z
  exact (abs_pow_sub_pow_le L.bound_one (L.test_bound_local q₀ i x z)
    (L.test_bound x z) a).trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- The localized laws for a single rectangle are entropy-bounded tilts of the run law. -/
theorem local_run (fixed : VArray s true k) (i : Tile h b) (w : VArray s true k)
    {c : ℝ} (hc : 0 ≤ c)
    (hdom : (L.fiber fixed i w).map (L.region i).restrict ≤
      ENNReal.ofReal (Real.exp c) • L.law.law.map (L.region i).restrict) :
    ∃ S : Measure (Run s true), IsProbabilityMeasure S ∧ S ≪ E.P ∧
      klDiv S E.P ≤ ENNReal.ofReal c ∧
      ∀ x a, (∫ z, L.test i x z ^ a ∂L.fiber fixed i w) =
        ∫ z, L.test i x (z.ωApp k) ^ a ∂S := by
  have : IsProbabilityMeasure E.P := L.valid.2.2.2.1.1
  have hm := measurable_read (v := L.law) (L.region i)
  let π := (L.fiber fixed i w).map (L.region i).restrict
  have hπ : IsProbabilityMeasure π := by
    apply (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    unfold fiber
    rw [← L.given_eq]
    exact L.bounded_energy.isProbability_given _ _
  have hdm := hdom
  rw [← L.map_law, Measure.map_map hm (measurable_omegaApp k)] at hdm
  obtain ⟨S, hS, he, hac, hkl⟩ := lift_entropy E.P _ (hm.comp (measurable_omegaApp k)) π hc hdm
  refine ⟨S, hS, hac, hkl, fun x a => ?_⟩
  obtain ⟨f, hf, hfac, -⟩ := L.test_factor fixed i x
  have hg : Measurable (fun z => f z ^ a) := hf.pow_const _
  have h₁ := integral_map (μ := L.fiber fixed i w) hm.aemeasurable hg.aestronglyMeasurable
  have h₂ := integral_map (μ := S) (hm.comp (measurable_omegaApp k)).aemeasurable
    hg.aestronglyMeasurable
  rw [he] at h₂
  rw [hfac]
  exact h₁.symm.trans h₂

theorem compare_fibers (fixed : VArray s true k)
    (ζ : Measure (VArray s true k)) [IsProbabilityMeasure ζ] {c e : ℝ} (hc : 0 ≤ c)
    (he : 0 ≤ e) (hKL : klDiv ζ L.law.law ≤ ENNReal.ofReal e) (a : ℕ)
    (hdom : ∀ w : VArray s true k,
      let read : VArray s true k → ∀ i, L.region i → Vertex s.n :=
        fun z i => (L.region i).restrict z
      (L.law.given L.exterior w).map read ≤ ENNReal.ofReal (Real.exp c) •
        Measure.pi (fun i => (L.fiber fixed i w).map (L.region i).restrict)) :
    ∃ d : Tile h b → ℝ, (∀ i, 0 ≤ d i) ∧ 2 * ∑ i, d i ^ 2 ≤ c + e ∧
      ∀ i x, |(∫ w, ∫ z, L.test i x z ^ a ∂L.fiber fixed i w ∂ζ) -
        ∫ z, L.test i x z ^ a ∂ζ| ≤ 2 * L.bound ^ a * d i := by
  have : Nonempty (Vertex s.n) := ⟨fixed 0⟩
  have hh := compare_rectangle_marginals (v := L.law) L.bounded_energy L.region fixed ζ hc he hKL
    (fun w => by simpa only [fiber, ← L.given_eq] using hdom w)
  obtain ⟨d, hd, hsum, htest⟩ := hh
  refine ⟨d, hd, hsum, fun i x => ?_⟩
  obtain ⟨f, hf, hfac, hbound⟩ := L.test_factor fixed i x
  have hbf (q : L.region i → Vertex s.n) : |f q ^ a| ≤ L.bound ^ a := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound q) _
  have hh := htest i (fun z => f z ^ a) (hf.pow_const a) _ (by
    exact pow_pos (zero_lt_one.trans_le L.bound_one) a) hbf
  rw [abs_sub_comm, hfac]
  simpa only [fiber, ← L.given_eq, Function.comp_apply] using hh

end LocalData
end SigmaModel.TiltRectangleMoments
