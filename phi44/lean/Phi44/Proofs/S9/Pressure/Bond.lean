module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.GibbsMoments

/-! # Partition function comparisons for the cuts at paper line 2750 -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Pressure

/-- A probability tilt has a positive, finite normalising integral. -/
theorem density_of_probability {X : Type*} [Fintype X] (W : (X → ℝ) → ℝ)
    (hp : IsProbabilityMeasure (volume.tilted fun x => -W x)) : HasGibbsDensity W := by
  let := hp
  have hn : (volume.tilted fun x => -W x) Set.univ = 1 := measure_univ
  have hi : Integrable (fun x => Real.exp (-W x)) := by
    by_contra h
    simp only [tilted_of_not_integrable h, Measure.coe_zero, Pi.zero_apply] at hn
    exact zero_ne_one hn
  refine ⟨hi, ?_⟩
  have hl := integral_nonneg (μ := volume) (f := fun x => Real.exp (-W x)) fun x => (Real.exp_pos _).le
  by_contra! h
  have hz : (∫ x, Real.exp (-W x)) = 0 := le_antisymm h hl
  simp [Measure.tilted, hz] at hn

private theorem log_sub_le {X : Type*} [Fintype X] {W W' A : (X → ℝ) → ℝ} {K : ℝ}
    (hW : HasGibbsDensity W) (hW' : HasGibbsDensity W')
    (hw : Measurable W) (hw' : Measurable W') (hA : Measurable A)
    (hpoint : ∀ x, W x - W' x ≤ A x)
    (hm : ∫⁻ x, ENNReal.ofReal (Real.exp (A x)) ∂(volume.tilted fun x => -W x) ≤
      ENNReal.ofReal (Real.exp K)) :
    Real.log (∫ x, Real.exp (-W' x)) - Real.log (∫ x, Real.exp (-W x)) ≤ K := by
  let μ : Measure (X → ℝ) := volume.tilted fun x => -W x
  have he : Integrable (fun x => Real.exp (A x)) μ := by
    refine ⟨(Real.measurable_exp.comp hA).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos (A x)).le)]
    exact lt_of_le_of_lt hm ENNReal.ofReal_lt_top
  have hd : Integrable (fun x => Real.exp (W x - W' x)) μ := by
    apply he.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Real.measurable_exp.comp (hw.sub hw')).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hpoint x)
  have he' : (∫ x, Real.exp (A x) ∂μ) ≤ Real.exp K := by
    rw [← ofReal_integral_eq_lintegral_ofReal he
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (A x)).le)] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos K).le).mp hm
  have hr := (integral_mono hd he fun x => Real.exp_le_exp.mpr (hpoint x)).trans he'
  have hid := integral_exp_tilted (μ := (volume : Measure (X → ℝ)))
    (fun x => -W x) (fun x => W x - W' x)
  have hsum : (fun x => -W x) + (fun x => W x - W' x) = fun x => -W' x := by
    ext x
    simp only [Pi.add_apply]
    ring
  rw [hsum] at hid
  change (∫ x, Real.exp (W x - W' x) ∂(volume.tilted fun x => -W x)) ≤ _ at hr
  rw [hid] at hr
  rw [← Real.log_div hW'.2.ne' hW.2.ne', ← Real.log_exp K]
  exact Real.strictMonoOn_log.monotoneOn (div_pos hW'.2 hW.2) (Real.exp_pos K) hr

/-- An exponential bound at both endpoints controls the logarithms without interpolation. -/
theorem abs_log_sub_le {X : Type*} [Fintype X] {W W' A : (X → ℝ) → ℝ} {K : ℝ}
    (hW : HasGibbsDensity W) (hW' : HasGibbsDensity W')
    (hw : Measurable W) (hw' : Measurable W') (hA : Measurable A)
    (hpoint : ∀ x, |W x - W' x| ≤ A x)
    (hm : ∫⁻ x, ENNReal.ofReal (Real.exp (A x)) ∂(volume.tilted fun x => -W x) ≤
      ENNReal.ofReal (Real.exp K))
    (hm' : ∫⁻ x, ENNReal.ofReal (Real.exp (A x)) ∂(volume.tilted fun x => -W' x) ≤
      ENNReal.ofReal (Real.exp K)) :
    |Real.log (∫ x, Real.exp (-W x)) - Real.log (∫ x, Real.exp (-W' x))| ≤ K := by
  rw [abs_sub_le_iff]
  exact ⟨log_sub_le hW' hW hw' hw hA (fun x => by
    rw [← neg_sub]
    exact (neg_le_abs _).trans (hpoint x)) hm',
    log_sub_le hW hW' hw hw' hA (fun x => (le_abs_self _).trans (hpoint x)) hm⟩

/-- The on-site potential, including both halves of each adjacent bond (paper line 2700). -/
@[expose] def onsite (g mass h φ : ℝ) : ℝ := (4 + mass / 2) * φ ^ 2 + g / 4 * φ ^ 4 - h * φ

/-- Torus data which retain precisely the specified positive-direction bonds. -/
@[expose] def retain (N : ℕ) [NeZero N] (mass h : ℝ) (s : Finset (TorusSite N × Fin 4)) :
    SiteData (TorusSite N) :=
  ⟨fun _ => mass, fun _ => h, fun x k => if (x, k) ∈ s then 1 else 0⟩

/-- The quadratic contribution of the bonds stays present after a cut. -/
theorem retain_energy (N : ℕ) [NeZero N] (g mass h : ℝ)
    (s : Finset (TorusSite N × Fin 4)) (φ : TorusField N) :
    dataTorusEnergy N g (retain N mass h s) φ =
      (∑ x, onsite g mass h (φ x)) - ∑ b ∈ s, φ b.1 * φ (b.1 + unitSite b.2) := by
  classical
  have htranslate (k : Fin 4) :
      ∑ x : TorusSite N, φ (x + unitSite k) ^ 2 = ∑ x, φ x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => φ x ^ 2)
  have hquad :
      (∑ x : TorusSite N, ∑ k : Fin 4, (φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2) =
        ∑ x, 4 * φ x ^ 2 := by
    rw [Finset.sum_comm, ← Finset.mul_sum]
    have he (k : Fin 4) : (∑ x : TorusSite N, (φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2) =
        ∑ x, φ x ^ 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib, htranslate, add_self_div_two]
    simp [he, nsmul_eq_mul]
  have hcross :
      (∑ x : TorusSite N, ∑ k : Fin 4,
        (retain N mass h s).bond x k * φ x * φ (x + unitSite k)) =
        ∑ b ∈ s, φ b.1 * φ (b.1 + unitSite b.2) := by
    rw [← Fintype.sum_prod_type (fun b : TorusSite N × Fin 4 =>
      (retain N mass h s).bond b.1 b.2 * φ b.1 * φ (b.1 + unitSite b.2))]
    simp only [retain, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext b
    simp
  simp only [dataTorusEnergy, onsite, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hquad, hcross]
  simp only [retain]
  ring

/-- The log normaliser associated to the retained bonds. -/
@[expose] def cutLog (N : ℕ) [NeZero N] (g mass h : ℝ) (s : Finset (TorusSite N × Fin 4)) : ℝ :=
  Real.log (∫ φ, Real.exp (-dataTorusEnergy N g (retain N mass h s) φ))

private theorem retain_measurable (N : ℕ) [NeZero N] (g mass h : ℝ)
    (s : Finset (TorusSite N × Fin 4)) :
    Measurable (dataTorusEnergy N g (retain N mass h s)) := by
  unfold dataTorusEnergy
  fun_prop

private theorem abs_mul_le_sum_sq {X : Type*} [DecidableEq X] (φ : X → ℝ) (x y : X) :
    |φ x * φ y| ≤ ∑ z ∈ ({x, y} : Finset X), φ z ^ 2 := by
  by_cases he : x = y
  · subst y
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton,
      ← pow_two, abs_of_nonneg (sq_nonneg (φ x)), le_refl]
  · rw [Finset.sum_insert (by simpa using he), Finset.sum_singleton, abs_mul]
    nlinarith [sq_nonneg (|φ x| - |φ y|), sq_abs (φ x), sq_abs (φ y)]

/-- A common, nonnegative bound for one bond replacement on any torus. -/
theorem exists_cut_cost (h1 : GibbsMoments.Stmt) (g mass h : ℝ) (hg : 0 < g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N] (s t : Finset (TorusSite N × Fin 4)),
      |cutLog N g mass h (s ∪ t) - cutLog N g mass h s| ≤ K * t.card := by
  classical
  obtain ⟨C, _, hc, _, _⟩ := h1 g hg {(mass, h)} isCompact_singleton
  let K := 2 * max C 0
  have hk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hk, ?_⟩
  intro N _ s t
  have hd (u : Finset (TorusSite N × Fin 4)) : (retain N mass h u).IsIn {(mass, h)} := by
    refine ⟨fun _ => rfl, fun x k => ?_⟩
    simp only [retain]
    split <;> norm_num
  have hone (u : Finset (TorusSite N × Fin 4)) (b : TorusSite N × Fin 4) :
      |cutLog N g mass h (insert b u) - cutLog N g mass h u| ≤ K := by
    by_cases hb : b ∈ u
    · simpa [Finset.insert_eq_of_mem hb] using hk
    let V : Finset (TorusSite N) := {b.1, b.1 + unitSite b.2}
    let A : TorusField N → ℝ := fun φ => ∑ y ∈ V, φ y ^ 2
    have hA : Measurable A := by dsimp [A]; fun_prop
    have hcard : (V.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_insert_le (s := {b.1 + unitSite b.2}) (a := b.1)).trans (by simp)
    have hmoment (v : Finset (TorusSite N × Fin 4)) :=
      hc N (retain N mass h v) (hd v) V
    have hmoment' (v : Finset (TorusSite N × Fin 4)) :
        ∫⁻ φ, ENNReal.ofReal (Real.exp (A φ)) ∂dataTorusGibbs N g (retain N mass h v) ≤
          ENNReal.ofReal (Real.exp K) := by
      refine (hmoment v).2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      calc
        C * V.card ≤ max C 0 * V.card := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ K := by dsimp [K]; rw [mul_comm 2]; gcongr
    apply abs_log_sub_le (density_of_probability _ (hmoment (insert b u)).1)
      (density_of_probability _ (hmoment u).1) (retain_measurable ..) (retain_measurable ..) hA
      ?_ (hmoment' (insert b u)) (hmoment' u)
    intro φ
    rw [retain_energy, retain_energy, Finset.sum_insert hb]
    have he (a c d : ℝ) : a - (c + d) - (a - d) = -c := by ring
    rw [he, abs_neg]
    exact abs_mul_le_sum_sq φ _ _
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (abs_sub_le (cutLog N g mass h (insert b (s ∪ t)))
      (cutLog N g mass h (s ∪ t)) (cutLog N g mass h s)).trans
      (by simpa only [add_comm] using add_le_add (hone (s ∪ t) b) ih)

end Phi44.Proofs.Pressure
