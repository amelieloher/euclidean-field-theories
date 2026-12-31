module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.TestsLimit.General
public import SigmaModel.Proofs.Cal.TestsLimit.Estimate

/-!
# The two halves of the comparison for one test, for `CalTestsLimit` (P2:L5176–5189)

The polynomial of the posteriors of the appended output is nearly a function of the output on a
window, so its means under two laws are close when the laws of the window are. Under `T₀` it is
close to the polynomial of the averages.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)} {t n : ℕ}

private theorem abs_coord_le (v : Amb s.n) (a : Fin s.n) : |v a| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v a

private theorem measurable_coord (a : Fin s.n) : Measurable fun v : Amb s.n => v a :=
  (PiLp.continuous_apply 2 _ a).measurable

/-- The means of the polynomial of the posteriors under two laws are close when the laws of the
window of the appended output are. -/
theorem abs_eval_posterior_sub_le (hE : E.Valid r) (μ ν : Measure (Run s true))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ E.P) (hν : ν ≪ E.P)
    (levels : Fin t → Fin (s.J+1)) (site : ∀ h, s.LevelSite true (levels h)) (hn : s.n = n)
    (f : MvPolynomial (Fin t × Fin n) ℝ) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : Fin t × Fin n → ℝ, (∀ q, |g q| ≤ B) →
      (∀ q, |g' q| ≤ B) → |MvPolynomial.eval g f| ≤ C * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ C * B ^ d * ∑ q, |g q - g' q|)
    {Ba η : ℝ} (hBa : 1 ≤ Ba) (hη : 0 ≤ η)
    (hYm : ∀ h, Measurable fun V => E.Y i (levels h) V (site h))
    (hYb : ∀ h, ∀ V ∈ outputSupport s true i r.a₂ r.cut, ‖E.Y i (levels h) V (site h)‖ ≤ Ba)
    (W : Finset (s.LevelSite true i))
    (hloc : ∀ h, ∀ V ∈ outputSupport s true i r.a₂ r.cut,
      ∀ V' ∈ outputSupport s true i r.a₂ r.cut, Set.EqOn V V' W →
      ‖E.Y i (levels h) V (site h) - E.Y i (levels h) V' (site h)‖ ≤ η) :
    |(∫ w, MvPolynomial.eval (fun q =>
          E.Y i (levels q.1) (w.M E.samplers i) (site q.1) (Fin.cast hn.symm q.2)) f ∂μ) -
      ∫ w, MvPolynomial.eval (fun q =>
          E.Y i (levels q.1) (w.M E.samplers i) (site q.1) (Fin.cast hn.symm q.2)) f ∂ν| ≤
      C * Ba ^ d * (Fintype.card (Fin t × Fin n) * η) + 2 * (C * Ba ^ d + 1) *
        (Bg.tv (μ.map fun w => restrictField W (w.M E.samplers i))
          (ν.map fun w => restrictField W (w.M E.samplers i))).toReal := by
  have _ := s.levelNeZero hs true i
  have hM := measurable_appendedOutput hE i
  set g : Level s true i → Fin t × Fin n → ℝ := fun V q =>
    E.Y i (levels q.1) V (site q.1) (Fin.cast hn.symm q.2) with hg
  set F : Level s true i → ℝ := fun V => MvPolynomial.eval (g V) f with hF
  have hFm : Measurable F :=
    (MvPolynomial.continuous_eval f).measurable.comp
      (Measurable.of_eval fun q => (measurable_coord _).comp (hYm q.1))
  have hres : Measurable (restrictField (X := Sph s.n) W) :=
    Measurable.of_eval fun x => measurable_pi_apply (X := fun _ => Sph s.n) x.val
  have hgb : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ q, |g V q| ≤ Ba := fun V hV q =>
    (abs_coord_le _ _).trans (hYb q.1 V hV)
  have : IsProbabilityMeasure (μ.map (Run.M E.samplers i)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map (Run.M E.samplers i)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have hsupp : ∀ ρ : Measure (Run s true), ρ ≪ E.P →
      ∀ᵐ V ∂ρ.map (Run.M E.samplers i), V ∈ outputSupport s true i r.a₂ r.cut := fun ρ hρ =>
    (ae_map_iff hM.aemeasurable (p := fun m => m ∈ outputSupport s true i r.a₂ r.cut)
      isClosed_closure.measurableSet).2 (hρ.ae_le (ae_output_mem hE i))
  have : Nonempty (Level s true i) := by
    have : NeZero s.n := ⟨by
      have h3 := hE.1.1
      intro h0
      have : IsEmpty (Level s true i) := by
        refine ⟨fun V => ?_⟩
        have x : s.LevelSite true i := (0, 0)
        have hx := mem_sphere_zero_iff_norm.mp (V x).2
        have : (V x).val = 0 := by
          ext a
          exact absurd a.2 (by omega)
        rw [this, norm_zero] at hx
        exact zero_ne_one hx
      have : (E.P.map (Run.M E.samplers i)) = 0 := Measure.eq_zero_of_isEmpty _
      have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
      have : IsProbabilityMeasure (E.P.map (Run.M E.samplers i)) :=
        (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
      exact IsProbabilityMeasure.ne_zero (E.P.map (Run.M E.samplers i)) ‹_›⟩
    exact ⟨fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h := abs_integral_sub_le_of_nearly_local (μ.map (Run.M E.samplers i))
    (ν.map (Run.M E.samplers i)) (restrictField W) hres F hFm
    (S := outputSupport s true i r.a₂ r.cut) isClosed_closure.measurableSet
    (hsupp μ hμ) (hsupp ν hν) (B := C * Ba ^ d + 1)
    (η := C * Ba ^ d * (Fintype.card (Fin t × Fin n) * η))
    (add_pos_of_nonneg_of_pos (mul_nonneg hC (pow_nonneg (zero_le_one.trans hBa) _)) one_pos)
    (mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans hBa) _))
      (mul_nonneg (Nat.cast_nonneg _) hη))
    (fun V hV => ((hpoly Ba hBa (g V) (g V) (hgb V hV) (hgb V hV)).1).trans
      (le_add_of_nonneg_right zero_le_one))
    (fun V hV V' hV' heq => by
      refine ((hpoly Ba hBa (g V) (g V') (hgb V hV) (hgb V' hV')).2).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (pow_nonneg (zero_le_one.trans hBa) _))
      refine (Finset.sum_le_card_nsmul Finset.univ _ η fun q _ => ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
      have hon : Set.EqOn V V' W := fun x hx => congrFun heq ⟨x, hx⟩
      refine le_trans ?_ (hloc q.1 V hV V' hV' hon)
      exact abs_coord_le (E.Y i (levels q.1) V (site q.1) - E.Y i (levels q.1) V' (site q.1))
        (Fin.cast hn.symm q.2))
  rw [integral_map hM.aemeasurable hFm.aestronglyMeasurable,
    integral_map hM.aemeasurable hFm.aestronglyMeasurable,
    Measure.map_map hres hM, Measure.map_map hres hM] at h
  exact h

/-- Bounds for the reference experiment restarted from a supported law of the terminal level. -/
theorem integral_fromEnd_le (hE : E.Valid r) {ν : Measure (Level s true (Fin.last s.J))}
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)))
    (g : Run s true → ℝ) (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) {G : ℝ} (hbd : ∀ z, g z ≤ G)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      ∫ z, g z ∂E.givenV (Fin.last s.J) V ≤ c) :
    ∫ z, g z ∂E.fromEnd ν ≤ c := by
  have := hν.1
  have hMk : E.Markov := hE.2.2.2.1
  have : IsMarkovKernel (E.givenV (Fin.last s.J)) := hMk.2.2.2.2.2.2.1 _
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true (Fin.last s.J) := mem_ae_iff.2 hν.2
  change ∫ z, g z ∂(E.givenV (Fin.last s.J) ∘ₘ ν) ≤ c
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.ennreal_ofReal.aemeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  have hle : ∀ᵐ V ∂ν, ∫⁻ z, ENNReal.ofReal (g z) ∂E.givenV (Fin.last s.J) V ≤
      ENNReal.ofReal c := by
    filter_upwards [hae] with V hV
    have hi : Integrable g (E.givenV (Fin.last s.J) V) :=
      Integrable.of_bound hg.aestronglyMeasurable G (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (hg0 z)]
        exact hbd z)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg0)]
    exact ENNReal.ofReal_le_ofReal (h V hV)
  refine (lintegral_mono_ae hle).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The moments of a block average under `T₀`. -/
theorem integral_X_pow_le (hE : E.Valid r) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) (j : Fin (s.J+1)) (x : s.LevelSite true j)
    (m : ℕ) (hm : m ≠ 0) {NW : ℝ} (hNW : 0 ≤ NW)
    (hmom : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (m : ℝ≥0) (fun z x => z.X hs j x) NW) :
    ∫ z, ‖z.X hs j x‖ ^ m ∂E.T0 T ≤ NW ^ m := by
  obtain ⟨-, -, -, hsupp⟩ := T0_facts hE T hT
  have hMk : E.Markov := hE.2.2.2.1
  have : IsMarkovKernel (E.givenV (Fin.last s.J)) := hMk.2.2.2.2.2.2.1 _
  refine integral_fromEnd_le hE hsupp (fun z => ‖z.X hs j x‖ ^ m)
    ((measurable_X j x).norm.pow_const _) (fun z => pow_nonneg (norm_nonneg _) _)
    (G := |s.β ^ spinNu s.n 1| ^ m)
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (norm_X_le _ _ _) _)
    (pow_nonneg hNW _) fun V hV => ?_
  have h := hmom V hV x
  refine integral_norm_pow_le (f := fun z : Run s true => z.X hs j x) hm ?_ ?_
  · simpa only [ENNReal.coe_natCast] using h.1
  · have h2 := h.2
    unfold euclidLp at h2
    simpa only [ENNReal.coe_natCast] using h2

/-- The mean square under `T₀` of the difference of the posterior of the appended output and the
block average. -/
theorem integral_Y_sub_X_sq_le (hE : E.Valid r) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P) (j : Fin (s.J+1)) (x : s.LevelSite true j)
    {Ba τ u : ℝ} (hYm : Measurable fun V => E.Y i j V x)
    (hYb : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ‖E.Y i j V x‖ ≤ Ba)
    (htail : fieldLpLe (E.T0 T) 2 (fun z x => z.X hs j x - E.meanX i j (z.v i) x) τ)
    (hu : ∫ z, ‖E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x‖^2 ∂E.T0 T ≤ u)
    (a : Fin s.n) :
    ∫ z, (E.Y i j (z.M E.samplers i) x a - z.X hs j x a)^2 ∂E.T0 T ≤ 2*u + 2*τ^2 := by
  have hM := measurable_appendedOutput hE i
  have hv := measurable_level (s := s) i
  obtain ⟨h0p, h0ac, -, -⟩ := T0_facts hE T hT
  have hMk : E.Markov := hE.2.2.2.1
  have : IsMarkovKernel (E.givenV i) := hMk.2.2.2.2.2.2.1 _
  set Yz : Run s true → Amb s.n := fun z => E.Y i j (z.M E.samplers i) x with hYz
  set mz : Run s true → Amb s.n := fun z => E.meanX i j (z.v i) x with hmz
  set Xz : Run s true → Amb s.n := fun z => z.X hs j x with hXz
  have hYzm : Measurable Yz := hYm.comp hM
  have hmzm : Measurable mz := (stronglyMeasurable_meanX j x).measurable.comp hv
  have hXzm : Measurable Xz := measurable_X j x
  have hmb : ∀ z, ‖mz z‖ ≤ |s.β ^ spinNu s.n 1| := fun z => norm_meanX_le _ _ _
  have hXb : ∀ z, ‖Xz z‖ ≤ |s.β ^ spinNu s.n 1| := fun z => norm_X_le _ _ _
  have hYmz : ∀ᵐ z ∂E.T0 T, ‖Yz z - mz z‖ ≤ Ba + |s.β ^ spinNu s.n 1| := by
    filter_upwards [h0ac.ae_le (ae_output_mem hE i)] with z hz
    exact (norm_sub_le _ _).trans (add_le_add (hYb _ hz) (hmb z))
  have h1 : Integrable (fun z => ‖Yz z - mz z‖^2) (E.T0 T) := by
    refine Integrable.of_bound ((hYzm.sub hmzm).norm.pow_const 2).aestronglyMeasurable
      ((Ba + |s.β ^ spinNu s.n 1|)^2) (hYmz.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h2 : Integrable (fun z => ‖Xz z - mz z‖^2) (E.T0 T) := by
    refine Integrable.of_bound ((hXzm.sub hmzm).norm.pow_const 2).aestronglyMeasurable
      ((|s.β ^ spinNu s.n 1| + |s.β ^ spinNu s.n 1|)^2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hXb z) (hmb z))) 2
  have h3 : ∫ z, ‖Xz z - mz z‖^2 ∂E.T0 T ≤ τ^2 := by
    have h := htail x
    have e : ((2 : ℝ≥0) : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) := by simp
    refine integral_norm_pow_le (f := fun z => Xz z - mz z) two_ne_zero ?_ ?_
    · rw [← e]
      exact h.1
    · have h' := h.2
      unfold euclidLp at h'
      rw [← e]
      exact h'
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    ((h1.const_mul 2).add (h2.const_mul 2)) (ae_of_all _ fun z => ?_)) ?_
  · have hco : |Yz z a - Xz z a| ≤ ‖Yz z - mz z‖ + ‖Xz z - mz z‖ := by
      refine (abs_coord_le (Yz z - Xz z) a).trans ?_
      rw [norm_sub_rev (Xz z)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hco 2
    rw [sq_abs] at hsq
    exact hsq.trans ((add_sq_le).trans_eq (mul_add _ _ _))
  · simp only [Pi.add_apply]
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu zero_le_two)
      (mul_le_mul_of_nonneg_left h3 zero_le_two)

end SigmaModel.CalTestsLimit
