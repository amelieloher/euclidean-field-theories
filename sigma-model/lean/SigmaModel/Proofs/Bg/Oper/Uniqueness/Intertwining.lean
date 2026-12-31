module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# SpectrumIntertwining and SpectrumUniqueness

Resolvent invariance extends to bounded real multipliers
(L4741, L6059, L6377, L7468, L7712). The diagonal gives uniqueness (L219–L226).



-/

public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace SigmaModel.Bg
open Spectrum

namespace OperUniqueness
private noncomputable def resolventVariable (r : ℝ≥0) : ℝ := (1 + (r : ℝ))⁻¹

private theorem resolventVariable_mem (r : ℝ≥0) : resolventVariable r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold resolventVariable; positivity,
    inv_le_one_of_one_le₀ (by have := r.2; simp)⟩

section
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} {P' : (ℝ≥0 → ℂ) → E' →L[ℂ] E'}
  {K : Submodule ℝ (WithLp 2 (E × E'))}

private def Good (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (P' : (ℝ≥0 → ℂ) → E' →L[ℂ] E')
    (K : Submodule ℝ (WithLp 2 (E × E'))) (m : ℝ≥0 → ℝ) : Prop :=
  (Measurable m ∧ ∃ C : ℝ, ∀ r, |m r| ≤ C) ∧ ∀ x y, WithLp.toLp 2 (x, y) ∈ K →
    WithLp.toLp 2 (P (fun r => (m r : ℂ)) x, P' (fun r => (m r : ℂ)) y) ∈ K

private theorem symb {m : ℝ≥0 → ℝ} (h : Measurable m ∧ ∃ C : ℝ, ∀ r, |m r| ≤ C) :
    IsSymbol (fun r => (m r : ℂ)) :=
  ⟨Complex.measurable_ofReal.comp h.1, h.2.imp fun C hC r => by simpa using hC r⟩

variable (hP : IsCalculus P) (hP' : IsCalculus P')
include hP hP'

private theorem Good.const (c : ℝ) : Good P P' K (fun _ => c) := by
  refine ⟨⟨measurable_const, |c|, fun _ => le_rfl⟩, fun x y h => ?_⟩
  have h1 : IsSymbol (fun _ => 1) := ⟨measurable_const, 1, fun _ => by simp⟩
  have e : P (fun _ => (c : ℂ)) = (c : ℂ) • 1 := by
    rw [← hP.one, ← hP.smul c _ h1]; simp
  have e' : P' (fun _ => (c : ℂ)) = (c : ℂ) • 1 := by
    rw [← hP'.one, ← hP'.smul c _ h1]; simp
  rw [e, e']
  have := K.smul_mem c h
  have e2 :
      WithLp.toLp 2 (((c : ℂ) • (1 : E →L[ℂ] E)) x, ((c : ℂ) • (1 : E' →L[ℂ] E')) y) =
        c • WithLp.toLp 2 (x, y) := by
    rw [← WithLp.toLp_smul]
    simp [Prod.smul_mk]
  rw [e2]
  exact this

private theorem Good.add {m n : ℝ≥0 → ℝ} (hm : Good P P' K m) (hn : Good P P' K n) :
    Good P P' K (fun r => m r + n r) := by
  obtain ⟨⟨h1, C, hC⟩, h2⟩ := hm
  obtain ⟨⟨h3, D, hD⟩, h4⟩ := hn
  refine ⟨⟨h1.add h3, C + D, fun r => (abs_add_le _ _).trans (add_le_add (hC r) (hD r))⟩,
    fun x y h => ?_⟩
  have e := hP.add _ _ (symb ⟨h1, C, hC⟩) (symb ⟨h3, D, hD⟩)
  have e' := hP'.add _ _ (symb ⟨h1, C, hC⟩) (symb ⟨h3, D, hD⟩)
  simp only [Complex.ofReal_add]
  rw [e, e']
  exact K.add_mem (h2 x y h) (h4 x y h)

private theorem Good.mul {m n : ℝ≥0 → ℝ} (hm : Good P P' K m) (hn : Good P P' K n) :
    Good P P' K (fun r => m r * n r) := by
  obtain ⟨⟨h1, C, hC⟩, h2⟩ := hm
  obtain ⟨⟨h3, D, hD⟩, h4⟩ := hn
  refine ⟨⟨h1.mul h3, C * D, fun r => ?_⟩, fun x y h => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hC r) (hD r) (abs_nonneg _) ((abs_nonneg _).trans (hC r))
  have e := hP.mul _ _ (symb ⟨h1, C, hC⟩) (symb ⟨h3, D, hD⟩)
  have e' := hP'.mul _ _ (symb ⟨h1, C, hC⟩) (symb ⟨h3, D, hD⟩)
  simp only [Complex.ofReal_mul]
  rw [e, e']
  exact h2 _ _ (h4 x y h)

private theorem Good.sum {ι : Type*} (s : Finset ι) (m : ι → ℝ≥0 → ℝ)
    (h : ∀ i ∈ s, Good P P' K (m i)) :
    Good P P' K (fun r => ∑ i ∈ s, m i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const hP hP' (K := K) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Good.add hP hP' (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem Good.lim (hK : IsClosed (K : Set (WithLp 2 (E × E'))))
    {m : ℕ → ℝ≥0 → ℝ} {a : ℝ≥0 → ℝ}
    (C : ℝ) (hm : ∀ j, Good P P' K (m j)) (hC : ∀ j r, |m j r| ≤ C)
    (ha : ∀ r, Tendsto (fun j => m j r) atTop (𝓝 (a r))) : Good P P' K a := by
  have hma : Measurable a := measurable_of_tendsto_metrizable (fun j => (hm j).1.1)
    (tendsto_pi_nhds.2 ha)
  have hCa : ∀ r, |a r| ≤ C := fun r => le_of_tendsto (ha r).abs (.of_forall fun j => hC j r)
  refine ⟨⟨hma, C, hCa⟩, fun x y h => ?_⟩
  have hc : ∀ r, Tendsto (fun j => ((m j r : ℝ) : ℂ)) atTop (𝓝 (a r)) := fun r =>
    (Complex.continuous_ofReal.tendsto _).comp (ha r)
  have t1 := hP.strong_limit _ _ C (fun j => symb (hm j).1) (symb ⟨hma, C, hCa⟩)
    (fun j r => by simpa using hC j r) hc x
  have t2 := hP'.strong_limit _ _ C (fun j => symb (hm j).1) (symb ⟨hma, C, hCa⟩)
    (fun j r => by simpa using hC j r) hc y
  exact hK.mem_of_tendsto
    (((WithLp.prod_continuous_toLp 2 E E').tendsto _).comp (t1.prodMk_nhds t2))
    (.of_forall fun j => (hm j).2 x y h)


omit [CompleteSpace E] [CompleteSpace E'] hP hP' in
private theorem good_resolvent
    (hR : ∀ x y, WithLp.toLp 2 (x, y) ∈ K →
      WithLp.toLp 2 (P (resolventSymbol 1) x, P' (resolventSymbol 1) y) ∈ K) :
    Good P P' K resolventVariable := by
  refine ⟨⟨by unfold resolventVariable; fun_prop, 1, fun r => ?_⟩, fun x y h => ?_⟩
  · rw [abs_of_nonneg (resolventVariable_mem r).1]
    exact (resolventVariable_mem r).2
  · have e : (fun r => (resolventVariable r : ℂ)) = resolventSymbol 1 := by
      funext r
      simp [resolventVariable, resolventSymbol]
    rw [e]
    exact hR x y h

private theorem good_polynomial (gX : Good P P' K resolventVariable) (p : Polynomial ℝ) :
    Good P P' K (fun r => p.eval (resolventVariable r)) := by
  have gpow : ∀ k : ℕ, Good P P' K (fun r => resolventVariable r ^ k) := by
    intro k
    induction k with
    | zero => simpa using Good.const hP hP' (K := K) 1
    | succ k ih => simpa only [pow_succ] using Good.mul hP hP' ih gX
  simp only [Polynomial.eval_eq_sum_range]
  exact Good.sum hP hP' _ _ fun i _ =>
    Good.mul hP hP' (Good.const hP hP' (p.coeff i)) (gpow i)

private theorem good_continuous (hK : IsClosed (K : Set (WithLp 2 (E × E'))))
    (gX : Good P P' K resolventVariable) (f : ℝ → ℝ) (hf : Continuous f) :
    Good P P' K (fun r => f (resolventVariable r)) := by
  have h1 : ∀ j : ℕ, ∃ p : Polynomial ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < 1 / (j + 1) :=
    fun j => exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn _ (by positivity)
  choose p hp using h1
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Set.Icc 0 1))
  refine Good.lim hP hP' hK (C + 1) (fun j => good_polynomial hP hP' gX (p j))
    (fun j r => ?_) (fun r => ?_)
  · have h2 := hp j _ (resolventVariable_mem r)
    have h3 := hC _ (resolventVariable_mem r)
    rw [Real.norm_eq_abs] at h3
    have h4 : (1 : ℝ) / (j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have h5 := abs_sub_abs_le_abs_sub ((p j).eval (resolventVariable r)) (f (resolventVariable r))
    linarith
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (hp j _ (resolventVariable_mem r)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat


private theorem good_Ici (hK : IsClosed (K : Set (WithLp 2 (E × E'))))
    (gX : Good P P' K resolventVariable) (a : ℝ≥0) :
    Good P P' K ((Set.Ici a).indicator fun _ => 1) := by
  let c : ℝ := resolventVariable a
  refine Good.lim hP hP' hK 1
    (fun j => good_continuous hP hP' hK gX
      (fun t => max 0 (min 1 (1 - (j : ℝ) * (t - c)))) (by fun_prop))
    (fun j r => ?_) (fun r => ?_)
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · by_cases hr : a ≤ r
    · have h1 : resolventVariable r ≤ c := by
        refine inv_anti₀ (by positivity) ?_
        have : (a : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      have : ∀ j : ℕ, max 0 (min 1 (1 - (j : ℝ) * (resolventVariable r - c))) = 1 := by
        intro j
        have : 0 ≤ (j : ℝ) * (c - resolventVariable r) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 h1)
        rw [min_eq_left (by nlinarith), max_eq_right zero_le_one]
      simp only [this]
      simp [Set.indicator, hr]
    · have h1 : c < resolventVariable r := by
        refine inv_strictAnti₀ (by positivity) ?_
        have : (r : ℝ) < a := by exact_mod_cast not_le.1 hr
        linarith
      have h2 : Tendsto (fun j : ℕ => (j : ℝ) * (resolventVariable r - c)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 h1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2.eventually_ge_atTop 1] with j hj
      simp only [Set.indicator, Set.mem_Ici, hr, ite_false]
      rw [max_eq_left]
      exact (min_le_right _ _).trans (by linarith)

private theorem good_measurableSet (hK : IsClosed (K : Set (WithLp 2 (E × E'))))
    (gX : Good P P' K resolventVariable) (S : Set ℝ≥0) (hS : MeasurableSet S) :
    Good P P' K (S.indicator fun _ => 1) := by
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Good P P' K (S.indicator fun _ => 1))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ≥0)) isPiSystem_Ici
    ?_ ?_ ?_ ?_ S hS
  · simpa using Good.const hP hP' (K := K) 0
  · rintro _ ⟨a, rfl⟩
    exact good_Ici hP hP' hK gX a
  · intro T hT ih
    have := Good.add hP hP' (Good.const hP hP' (K := K) 1)
      (Good.mul hP hP' (Good.const hP hP' (K := K) (-1)) ih)
    convert this using 1
    funext r
    by_cases hr : r ∈ T <;> simp [Set.indicator, hr]
  · intro T hd hT ih
    refine Good.lim hP hP' hK 1 (fun j => Good.sum hP hP' (Finset.range j) _ fun i _ => ih i)
      (fun j r => ?_) (fun r => ?_)
    · by_cases hr : ∃ i, r ∈ T i
      · obtain ⟨i, hi⟩ := hr
        have h0 : ∀ k, k ≠ i → r ∉ T k := fun k hk hk' =>
          (Set.disjoint_left.1 (hd hk)) hk' hi
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (by simp) _)]
        calc _ ≤ ∑ k ∈ Finset.range j, if k = i then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : k = i
              · subst hk; simp [hi]
              · simp [h0 k hk, hk]
          _ ≤ 1 := by simp only [Finset.sum_ite_eq']; split_ifs <;> norm_num
      · push Not at hr
        simp [hr]
    · by_cases hr : ∃ i, r ∈ T i
      · obtain ⟨i, hi⟩ := hr
        have h0 : ∀ k, k ≠ i → r ∉ T k := fun k hk hk' =>
          (Set.disjoint_left.1 (hd hk)) hk' hi
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop i] with j hj
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [h0 k hk]) (by simp [hj])]
        simp [Set.indicator, hi]
        exact ⟨i, hi⟩
      · push Not at hr
        simp [hr]

private theorem good_of_measurable (hK : IsClosed (K : Set (WithLp 2 (E × E'))))
    (gX : Good P P' K resolventVariable) (m : ℝ≥0 → ℝ) (hm : Measurable m)
    (hb : ∃ C : ℝ, ∀ r, |m r| ≤ C) : Good P P' K m := by
  classical
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  -- Round down on a mesh of width 1 / (j + 1).
  let q : ℕ → ℝ≥0 → ℤ := fun j r => ⌊((j : ℝ) + 1) * m r⌋
  have hq : ∀ j, Measurable (q j) := fun j =>
    (by fun_prop : Measurable fun r => ((j : ℝ) + 1) * m r).floor
  have hbd : ∀ j r, |(q j r : ℝ) / ((j : ℝ) + 1) - m r| ≤ 1 / ((j : ℝ) + 1) := by
    intro j r
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 := Int.floor_le (((j : ℝ) + 1) * m r)
    have h2 := Int.lt_floor_add_one (((j : ℝ) + 1) * m r)
    have e : (q j r : ℝ) / ((j : ℝ) + 1) - m r =
        ((q j r : ℝ) - ((j : ℝ) + 1) * m r) / ((j : ℝ) + 1) := by
      field_simp
    rw [e, abs_div, abs_of_pos hj]
    refine div_le_div_of_nonneg_right ?_ hj.le
    rw [abs_le]
    constructor <;> simp only [q] <;> linarith
  have gq : ∀ j, Good P P' K (fun r => (q j r : ℝ) / ((j : ℝ) + 1)) := by
    intro j
    let N : ℤ := ⌈((j : ℝ) + 1) * C⌉ + 1
    have hN : ∀ r, q j r ∈ Finset.Icc (-N) N := by
      intro r
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 := abs_le.1 (hC r)
      have h2 := Int.le_ceil (((j : ℝ) + 1) * C)
      have h3 := Int.floor_le (((j : ℝ) + 1) * m r)
      have h4 := Int.lt_floor_add_one (((j : ℝ) + 1) * m r)
      rw [Finset.mem_Icc]
      constructor
      · have : (-(N : ℝ)) ≤ (q j r : ℝ) := by
          simp only [N, q]; push_cast
          nlinarith [mul_le_mul_of_nonneg_left h1.1 hj.le]
        exact_mod_cast this
      · have : (q j r : ℝ) ≤ (N : ℝ) := by
          simp only [N, q]; push_cast
          nlinarith [mul_le_mul_of_nonneg_left h1.2 hj.le]
        exact_mod_cast this
    have := Good.sum hP hP' (K := K) (Finset.Icc (-N) N)
      (fun i r => ((i : ℝ) / ((j : ℝ) + 1)) * (q j ⁻¹' {i}).indicator (fun _ => 1) r)
      fun i _ => Good.mul hP hP' (Good.const hP hP' _)
        (good_measurableSet hP hP' hK gX _ (hq j (measurableSet_singleton i)))
    convert this using 1
    funext r
    rw [Finset.sum_eq_single (q j r)]
    · simp
    · intro i _ hi
      have : r ∉ q j ⁻¹' {i} := fun h => hi (by simpa using h.symm)
      simp [this]
    · intro h; exact absurd (hN r) h
  refine Good.lim hP hP' hK (C + 1) gq (fun j r => ?_) (fun r => ?_)
  · have h1 := hbd j r
    have h2 := abs_sub_abs_le_abs_sub ((q j r : ℝ) / ((j : ℝ) + 1)) (m r)
    have h4 : (1 : ℝ) / (j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith [hC r]
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => hbd j r) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat

end

end OperUniqueness

open OperUniqueness

universe u v

private theorem spectrumIntertwining : SpectrumIntertwining.Stmt.{u, v} := by
  intro E _ _ _ E' _ _ _ P P' hP hP' K hK hR m hm hb x y h
  exact (good_of_measurable hP hP' hK (good_resolvent hR) m hm hb).2 x y h

theorem SpectrumIntertwining.proof : SpectrumIntertwining.Stmt := spectrumIntertwining

/-- The uniqueness statement of the package follows, for any two calculi with one resolvent. -/
private theorem calculus_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]
    {P Q : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsCalculus P) (hQ : IsCalculus Q)
    (h : Q (resolventSymbol 1) = P (resolventSymbol 1)) (m : ℝ≥0 → ℂ) (hm : IsSymbol m) :
    Q m = P m := by
  let K : Submodule ℝ (WithLp 2 (E × E)) :=
    { carrier := {p | p.fst = p.snd}
      add_mem' := fun {a b} ha hb => by
        change a.fst + b.fst = a.snd + b.snd
        rw [show a.fst = a.snd from ha, show b.fst = b.snd from hb]
      zero_mem' := rfl
      smul_mem' := fun c a ha => by
        change c • a.fst = c • a.snd
        rw [show a.fst = a.snd from ha] }
  have hK : IsClosed (K : Set (WithLp 2 (E × E))) :=
    isClosed_eq (WithLp.fstL 2 ℂ E E).continuous (WithLp.sndL 2 ℂ E E).continuous
  have key : ∀ n : ℝ≥0 → ℝ, Measurable n → (∃ C : ℝ, ∀ r, |n r| ≤ C) →
      Q (fun r => (n r : ℂ)) = P (fun r => (n r : ℂ)) := by
    intro n hn hb
    ext x
    exact spectrumIntertwining E E Q P hQ hP K hK
      (fun x y (hxy : x = y) => show Q _ x = P _ y by rw [h, hxy]) n hn hb x x rfl
  obtain ⟨hm1, C, hC⟩ := hm
  have h1 := key (fun r => (m r).re) (Complex.measurable_re.comp hm1)
    ⟨C, fun r => (Complex.abs_re_le_norm _).trans (hC r)⟩
  have h2 := key (fun r => (m r).im) (Complex.measurable_im.comp hm1)
    ⟨C, fun r => (Complex.abs_im_le_norm _).trans (hC r)⟩
  have s1 : IsSymbol (fun r => ((m r).re : ℂ)) :=
    symb ⟨Complex.measurable_re.comp hm1, C, fun r => (Complex.abs_re_le_norm _).trans (hC r)⟩
  have s2 : IsSymbol (fun r => ((m r).im : ℂ)) :=
    symb ⟨Complex.measurable_im.comp hm1, C, fun r => (Complex.abs_im_le_norm _).trans (hC r)⟩
  have s3 : IsSymbol (fun r => Complex.I * ((m r).im : ℂ)) :=
    ⟨measurable_const.mul s2.1, C, fun r => by
      simpa using (Complex.abs_im_le_norm _).trans (hC r)⟩
  have e : m = fun r => ((m r).re : ℂ) + Complex.I * ((m r).im : ℂ) := by
    funext r; rw [mul_comm]; exact (Complex.re_add_im _).symm
  rw [e, hQ.add _ _ s1 s3, hP.add _ _ s1 s3, hQ.smul _ _ s2, hP.smul _ _ s2, h1, h2]

private theorem spectrumUniqueness : SpectrumUniqueness.Stmt.{u, v} := by
  intro E _ _ _ F _ _ _ G P hP Q hQ h m hm
  exact calculus_unique hP.calculus hQ h m hm

theorem SpectrumUniqueness.proof : SpectrumUniqueness.Stmt := spectrumUniqueness

end SigmaModel.Bg
