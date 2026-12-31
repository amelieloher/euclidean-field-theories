module

public import SigmaModel.Proofs.Hist.InverseExists.Kernel
public import SigmaModel.Proofs.Prob.Jump.Inverse
public import SigmaModel.Proofs.Prob.Jump.SeriesMeasurable

/-!
# HistoryInverseExists: the inverse at one field
P2:L2061–2087. An addition changes the generator by the identity of L2065–2069.
With the row bound of L2079 one step of the holding chain contracts the
insertion differences, measured by the number of blocks of the added history.
This gives the centred inverse by the discrete resolvent series, and uniqueness.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistoryInverseExists

open Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

/-- The weight of a history: the number of its blocks. -/
@[expose] def size (g : d.Word) : ℝ := g.sites.card

/-- The facts used at one field `r`. -/
structure AtPoint (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) : Prop where
  chart : r ∈ d.chart
  prob : IsProbabilityMeasure (d.π E r)
  ae : ∀ᵐ γ ∂d.π E r, d.active E r γ
  sites : ∀ g : d.Word, g.IsHistory d.cap → 1 ≤ size g
  row : ∀ γ g, d.admits E r γ g →
    ∫ h, |d.rate E r (Collection.insert γ g) h - d.rate E r γ h| * size h ∂ref d ≤
      size g / 2
  balance : ∀ f : d.Collection → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
    Integrable (gen d E r f) (d.π E r) ∧ ∫ γ, gen d E r f γ ∂d.π E r = 0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
lemma size_le (g : d.Word) : size g ≤ Fintype.card (Site R R) :=
  Nat.cast_le.mpr (Finset.card_le_univ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
lemma measurable_size : Measurable (fun g : d.Word => size g) := by
  refine measurable_of_Iio fun a => ?_
  exact measurableSet_shape (rules := d.rules) (budget := d.budget) fun s =>
    (((s.1.biUnion fun j => (d.rules j).patch).card : ℕ) : ℝ) < a

omit [DecidableEq X] [DecidableEq Y] in
/-- The addition of `g` changes one step of the chain by the identity of L2065–2069. -/
lemma contraction (S : Setting d E) (hA : AtPoint d E r) {f : d.Collection → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {C : ℝ} (hC : 0 ≤ C)
    (edge : ∀ γ h, d.admits E r γ h →
      |f (Collection.insert γ h) - f γ| ≤ C * size h)
    {x : d.Collection} {g : d.Word} (hg : d.admits E r x g) :
    |(f (Collection.insert x g) + step d * gen d E r f (Collection.insert x g)) -
        (f x + step d * gen d E r f x)| ≤ (1 - step d / 2) * C * size g := by
  have := S.finite
  have H := failures_nonempty hg.2.1
  set y := Collection.insert x g with hy
  set ε := step d with hε
  set j₀ := g.1.failures.min' H with hj₀
  have hε0 : 0 < ε := step_pos
  have hs : 0 ≤ size g := Nat.cast_nonneg _
  have hCs : 0 ≤ C * size g := mul_nonneg hC hs
  let Δ : d.Collection → ℝ := fun z => f (Collection.insert z g) - f z
  have hΔx : Δ x = f y - f x := rfl
  -- removals
  have hfree : j₀ ∉ members x := slot_notMem hg H
  have hrem : ∑ j ∈ members y, (f (Collection.erase y j) - f y) =
      (∑ j ∈ members x, (f (Collection.erase x j) - f x)) - Δ x -
        (members x).card * Δ x + ∑ j ∈ members x, Δ (Collection.erase x j) := by
    have h0 : Collection.erase y j₀ = x := erase_insert_self hg H
    rw [show members y = Insert.insert j₀ (members x) from members_insert H,
      Finset.sum_insert hfree, h0]
    have h1 : ∑ j ∈ members x, (f (Collection.erase y j) - f y) =
        ∑ j ∈ members x, ((f (Collection.erase x j) - f x) - Δ x +
          Δ (Collection.erase x j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(erase_insert hg hj).2, hΔx]
      simp only [Δ]
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hΔx]
    ring
  -- additions
  let lx : d.Word → ℝ := fun h => d.rate E r x h
  let ly : d.Word → ℝ := fun h => d.rate E r y h
  let δ : d.Collection → d.Word → ℝ := fun z h => f (Collection.insert z h) - f z
  have hM0 : ∀ z h, |δ z h| ≤ M + M := fun z h =>
    (abs_sub _ _).trans (add_le_add (hM _) (hM _))
  have hδm : ∀ z, Measurable (δ z) := fun z =>
    (hf.comp (measurable_insert_word z)).sub_const _
  have hIx : Integrable (fun h => lx h * δ x h) (ref d) :=
    integrable_rate_mul S r x (hδm x) (hM0 x)
  have hIy : Integrable (fun h => ly h * δ y h) (ref d) :=
    integrable_rate_mul S r y (hδm y) (hM0 y)
  have hIyx : Integrable (fun h => ly h * δ x h) (ref d) :=
    integrable_rate_mul S r y (hδm x) (hM0 x)
  have hl1 : ∀ z : d.Collection, Integrable (fun h => d.rate E r z h) (ref d) := fun z => by
    simpa using integrable_rate_mul S r z (φ := fun _ => 1) measurable_const (M := 1) (by simp)
  let e : d.Word → ℝ := fun h => ly h * (δ y h - δ x h)
  have he : ∀ h, e h = ly h * (Δ (Collection.insert x h) - Δ x) := by
    intro h
    by_cases had : d.admits E r y h
    · have hc := (admits_comm hg had).2.2
      simp only [e, δ, Δ]
      rw [hc]
      ring
    · simp only [e, ly, rate_of_not had, zero_mul]
  have hIe : Integrable e (ref d) := by
    refine (hIy.sub hIyx).congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [e, Pi.sub_apply]
    ring
  let q : d.Word → ℝ := fun h => (ly h - lx h) * δ x h
  have hIq : Integrable q (ref d) := by
    refine (hIyx.sub hIx).congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [q, Pi.sub_apply]
    ring
  have hadd : (∫ h, ly h * δ y h ∂ref d) =
      (∫ h, lx h * δ x h ∂ref d) + (∫ h, e h ∂ref d) + ∫ h, q h ∂ref d := by
    rw [← integral_add hIx hIe, ← integral_add (hIx.fun_add hIe) hIq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [e, q]
    ring
  -- bounds
  set Λ := ∫ h, ly h ∂ref d with hΛ
  have hedgeΔ : ∀ z, d.admits E r z g → |Δ z| ≤ C * size g := fun z hz => edge z g hz
  have he_bound : |(∫ h, e h ∂ref d) + Λ * Δ x| ≤ Λ * (C * size g) := by
    have h1 : (∫ h, e h ∂ref d) + Λ * Δ x = ∫ h, (e h + ly h * Δ x) ∂ref d := by
      rw [integral_add hIe ((hl1 y).mul_const _), integral_mul_const]
    rw [h1, ← Real.norm_eq_abs, hΛ, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hl1 y).mul_const _)
      (Filter.Eventually.of_forall fun h => ?_)
    have h2 : e h + ly h * Δ x = ly h * Δ (Collection.insert x h) := by
      rw [he]
      ring
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ly h from rate_nonneg _ _ _)]
    by_cases had : d.admits E r y h
    · exact mul_le_mul_of_nonneg_left (hedgeΔ _ (admits_comm hg had).2.1)
        (rate_nonneg _ _ _)
    · simp only [ly, rate_of_not had, zero_mul, le_refl]
  have hsize : ∀ h : d.Word, 0 ≤ size h := fun h => Nat.cast_nonneg _
  have hIrow : Integrable (fun h => |ly h - lx h| * size h) (ref d) := by
    refine Integrable.mul_bdd (c := Fintype.card (Site R R)) ((hl1 y).sub (hl1 x)).abs ?_
      (Filter.Eventually.of_forall fun h => ?_)
    · exact (measurable_size (d := d)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hsize h)]
      exact size_le h
  have hq_bound : |∫ h, q h ∂ref d| ≤ C * (size g / 2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hIrow.const_mul C)
      (Filter.Eventually.of_forall fun h => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      simp only [q, abs_mul]
      by_cases had : d.admits E r x h
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (edge x h had) (abs_nonneg _)
      · have hy0 : ¬d.admits E r y h := fun hh => had (admits_comm hg hh).1
        simp only [ly, lx, rate_of_not had, rate_of_not hy0, sub_self, abs_zero, zero_mul,
          mul_zero, le_refl]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hA.row x g hg) hC
  -- assembly
  have hN : ((members x).card : ℝ) + 1 ≤ Fintype.card J := by
    have h := Finset.card_le_univ (Insert.insert j₀ (members x))
    rw [Finset.card_insert_of_notMem hfree] at h
    exact_mod_cast h
  have hΛle : Λ ≤ (ref d).real Set.univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ref d) (C := 1) (f := ly)
      (Filter.Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ly h from rate_nonneg _ _ _)]
        exact S.rate_le _ _ _)
    rw [one_mul] at h
    exact (Real.le_norm_self _).trans h
  have hΛ0 : 0 ≤ Λ := integral_nonneg fun h => rate_nonneg _ _ _
  have hk : 0 ≤ 1 - ε * (1 + (members x).card + Λ) := by
    have h1 : ε * (1 + (members x).card + Λ) ≤
        ε * ((Fintype.card J : ℝ) + (ref d).real Set.univ) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    have h2 := step_mul (d := d)
    rw [← hε] at h2
    linarith
  have hsum : |∑ j ∈ members x, Δ (Collection.erase x j)| ≤
      (members x).card * (C * size g) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => hedgeΔ _ (erase_insert hg hj).1
  have key : (f y + ε * gen d E r f y) - (f x + ε * gen d E r f x) =
      (1 - ε * (1 + (members x).card + Λ)) * Δ x +
        ε * (∑ j ∈ members x, Δ (Collection.erase x j)) +
        ε * ((∫ h, e h ∂ref d) + Λ * Δ x) + ε * ∫ h, q h ∂ref d := by
    have hgy : gen d E r f y = (∑ j ∈ members y, (f (Collection.erase y j) - f y)) +
        ∫ h, ly h * δ y h ∂ref d := rfl
    have hgx : gen d E r f x = (∑ j ∈ members x, (f (Collection.erase x j) - f x)) +
        ∫ h, lx h * δ x h ∂ref d := rfl
    rw [hgy, hgx, hrem, hadd, show f y = f x + Δ x by rw [hΔx]; ring]
    ring
  rw [key]
  have t1 : |(1 - ε * (1 + (members x).card + Λ)) * Δ x| ≤
      (1 - ε * (1 + (members x).card + Λ)) * (C * size g) := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hedgeΔ x hg) hk
  have t2 : |ε * (∑ j ∈ members x, Δ (Collection.erase x j))| ≤
      ε * ((members x).card * (C * size g)) := by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left hsum hε0.le
  have t3 : |ε * ((∫ h, e h ∂ref d) + Λ * Δ x)| ≤ ε * (Λ * (C * size g)) := by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left he_bound hε0.le
  have t4 : |ε * ∫ h, q h ∂ref d| ≤ ε * (C * (size g / 2)) := by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left hq_bound hε0.le
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)).trans (le_of_eq ?_)
  ring

omit [DecidableEq X] [DecidableEq Y] in
/-- Removing the members one by one joins an active state to the empty one. -/
lemma path_bound {f : d.Collection → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (edge : ∀ γ h, d.admits E r γ h →
      |f (Collection.insert γ h) - f γ| ≤ C * size h)
    {γ : d.Collection} (hγ : d.active E r γ) :
    |f γ - f empty| ≤ C * (Fintype.card (Site R R) * Fintype.card J) := by
  have main : ∀ (k : ℕ) (γ : d.Collection), (members γ).card = k → d.active E r γ →
      |f γ - f empty| ≤ C * (Fintype.card (Site R R) * k) := by
    intro k
    induction k with
    | zero =>
      intro γ hk _
      have h0 : γ = empty := by
        funext j
        exact notMem_members.mp (by rw [Finset.card_eq_zero.mp hk]; simp)
      simp [h0]
    | succ k ih =>
      intro γ hk hγ
      obtain ⟨j, hj⟩ : (members γ).Nonempty := Finset.card_pos.mp (by omega)
      have hj' := mem_members.mp hj
      obtain ⟨g, hg⟩ := Sum.isRight_iff.mp hj'
      obtain ⟨had, hins⟩ := admits_erase hγ hg
      have hcard : (members (Collection.erase γ j)).card = k := by
        have h : members (Collection.erase γ j) = (members γ).erase j := by
          ext i
          rw [Finset.mem_erase, mem_members, mem_members]
          by_cases hi : i = j
          · subst hi
            simp [Collection.erase]
          · simp [Collection.erase, hi]
        rw [h, Finset.card_erase_of_mem hj, hk, Nat.add_sub_cancel]
      have h1 := edge _ _ had
      rw [hins] at h1
      have h2 := ih _ hcard had.1
      have h3 : C * size g ≤ C * Fintype.card (Site R R) :=
        mul_le_mul_of_nonneg_left (size_le g) hC
      refine (abs_sub_le _ (f (Collection.erase γ j)) _).trans
        ((add_le_add (h1.trans h3) h2).trans (le_of_eq ?_))
      push_cast
      ring
  refine (main _ γ rfl hγ).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)

omit [DecidableEq X] [DecidableEq Y] in
/-- A bounded centred function which the chain preserves vanishes. -/
lemma harmonic_zero (S : Setting d E) (hA : AtPoint d E r) {h : d.Collection → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (hfix : ∀ γ, d.active E r γ → ∫ x, h x ∂kernel S (r, γ) = h γ)
    (hmean : ∫ γ, h γ ∂d.π E r = 0) {γ : d.Collection} (hγ : d.active E r γ) :
    h γ = 0 := by
  have := hA.prob
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM γ)
  have hρ0 : 0 ≤ 1 - step d / 2 := by
    have := step_le_one (d := d)
    linarith
  have hρ1 : 1 - step d / 2 < 1 := by
    have := step_pos (d := d)
    linarith
  have dec : ∀ (k : ℕ) x g, d.admits E r x g →
      |h (Collection.insert x g) - h x| ≤ (1 - step d / 2) ^ k * (2 * M) * size g := by
    intro k
    induction k with
    | zero =>
      intro x g hg
      rw [pow_zero, one_mul]
      refine (abs_sub _ _).trans ?_
      have h1 := hA.sites g hg.2.1
      calc |h (Collection.insert x g)| + |h x| ≤ M + M := add_le_add (hM _) (hM _)
        _ = 2 * M * 1 := by ring
        _ ≤ 2 * M * size g := mul_le_mul_of_nonneg_left h1 (by linarith)
    | succ k ih =>
      intro x g hg
      have := contraction S hA hh hM (C := (1 - step d / 2) ^ k * (2 * M))
        (mul_nonneg (pow_nonneg hρ0 _) (by linarith)) ih hg
      rw [← integral_kernel S (active_of_admits hg) hh hM, ← integral_kernel S hg.1 hh hM,
        hfix _ (active_of_admits hg), hfix _ hg.1] at this
      refine this.trans (le_of_eq ?_)
      ring
  have flat : ∀ x g, d.admits E r x g → |h (Collection.insert x g) - h x| ≤ 0 * size g := by
    intro x g hg
    have hlim : Filter.Tendsto (fun k => (1 - step d / 2) ^ k * (2 * M) * size g)
        Filter.atTop (nhds (0 * (2 * M) * size g)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const _).mul_const _
    rw [zero_mul, zero_mul] at hlim
    rw [zero_mul]
    exact ge_of_tendsto' hlim fun k => dec k x g hg
  have const : ∀ γ, d.active E r γ → h γ = h empty := by
    intro γ hγ
    have h1 := path_bound le_rfl flat hγ
    rw [zero_mul] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have h2 : ∫ γ, h γ ∂d.π E r = h empty := by
    rw [integral_congr_ae (hA.ae.mono fun γ hγ => const γ hγ)]
    simp
  rw [const γ hγ, ← h2, hmean]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The law at `r` is stationary for the holding chain. -/
lemma stationary (S : Setting d E) (hA : AtPoint d E r) :
    (d.π E r).bind (fun γ => kernel S (r, γ)) = d.π E r := by
  have := hA.prob
  have := markov_kernel S
  have hm : Measurable (fun γ => kernel S (r, γ)) :=
    (kernel S).measurable.comp measurable_prodMk_left
  refine Measure.ext fun A hAm => ?_
  rw [Measure.bind_apply hAm hm.aemeasurable]
  have hfm : Measurable (A.indicator (fun _ : d.Collection => (1 : ℝ))) :=
    measurable_const.indicator hAm
  have hfb : ∀ x, |A.indicator (fun _ : d.Collection => (1 : ℝ)) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  have hbal := hA.balance _ hfm ⟨1, hfb⟩
  have h1 : ∀ᵐ γ ∂d.π E r, (kernel S (r, γ)).real A =
      A.indicator (fun _ => (1 : ℝ)) γ +
        step d * gen d E r (A.indicator fun _ => 1) γ := by
    refine hA.ae.mono fun γ hγ => ?_
    rw [← integral_kernel S hγ hfm hfb, integral_indicator_const _ hAm, smul_eq_mul, mul_one]
  have h2 : ∫ γ, (kernel S (r, γ)).real A ∂d.π E r = (d.π E r).real A := by
    rw [integral_congr_ae h1, integral_add
      ((integrable_const (1 : ℝ)).indicator hAm) (hbal.1.const_mul _),
      integral_const_mul, hbal.2, mul_zero, add_zero, integral_indicator_const _ hAm,
      smul_eq_mul, mul_one]
  have h3 : Measurable (fun γ => kernel S (r, γ) A) :=
    (Measure.measurable_coe hAm).comp hm
  rw [← ENNReal.toReal_eq_toReal_iff' _ (measure_ne_top _ _)]
  · rw [← integral_toReal h3.aemeasurable
      (Filter.Eventually.of_forall fun γ => measure_lt_top _ _)]
    exact h2
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (lintegral_mono fun γ => prob_le_one).trans ?_
    simp

/-- The resolvent series of a test which depends on the field and the collection. -/
@[expose] noncomputable def series (S : Setting d E) (f : State X Y n × d.Collection → ℝ)
    (z : State X Y n × d.Collection) : ℝ :=
  ∑' k, step d * probMarkovIterate (kernel S) f k z

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurable_series (S : Setting d E) {f : State X Y n × d.Collection → ℝ}
    (hf : Measurable f) : Measurable (series S f) := by
  have := markov_kernel S
  exact Measurable.tsum fun k =>
    (ProbJump.measurable_iterate (kernel S) f hf k).const_mul _

omit [DecidableEq X] [DecidableEq Y] in
/-- The centred inverse of a real test at one field. -/
lemma real_inverse (S : Setting d E) (hA : AtPoint d E r)
    {F : State X Y n × d.Collection → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ γ, |F (r, γ)| ≤ M) {m : State X Y n → ℝ}
    (hm : m r = ∫ γ, F (r, γ) ∂d.π E r) :
    let g := fun γ => series S (fun z => F z - m z.1) (r, γ)
    (∃ K, ∀ γ, |g γ| ≤ K) ∧ (∫ γ, g γ ∂d.π E r) = 0 ∧
      ∀ γ, d.active E r γ → -gen d E r g γ = F (r, γ) - m r := by
  intro g
  have := hA.prob
  have := markov_kernel S
  set P : Kernel d.Collection d.Collection :=
    (kernel S).comap (fun γ => (r, γ)) measurable_prodMk_left with hP
  have : IsMarkovKernel P := by
    rw [hP]
    infer_instance
  have hPapply : ∀ γ, P γ = kernel S (r, γ) := fun γ => by rw [hP, Kernel.comap_apply]
  let w : d.Collection → d.Collection → ℝ := fun x y => by
    classical
    exact if d.active E r x then
      ∑ j, (if (x j).isLeft then Sum.elim (fun _ => (0 : ℝ)) size (y j) else 0) else 1
  let adj : d.Collection → d.Collection → Prop := fun x y =>
    (∃ g, d.admits E r x g ∧ y = Collection.insert x g) ∨
      (¬d.active E r x ∧ y = empty)
  have wadd : ∀ x g, d.admits E r x g → w x (Collection.insert x g) = size g := by
    intro x g hg
    classical
    have H := failures_nonempty hg.2.1
    simp only [w, ite_eq_left hg.1]
    have hfree := slot_free hg.1.2.1 hg.2.1 hg.2.2.2.2 H
    rw [Finset.sum_eq_single (g.1.failures.min' H)]
    · rw [hfree, insert_eq H, Function.update_self]
      rfl
    · intro j _ hj
      rw [insert_eq H, Function.update_of_ne hj]
      rcases x j with u | k <;> simp
    · simp
  have wout : ∀ x y, ¬d.active E r x → w x y = 1 := fun x y hx => by
    simp only [w, ite_eq_right hx]
  have wpos : ∀ x y, adj x y → 0 < w x y := by
    rintro x y (⟨g, hg, rfl⟩ | ⟨hx, -⟩)
    · rw [wadd x g hg]
      exact zero_lt_one.trans_le (hA.sites g hg.2.1)
    · rw [wout x y hx]
      exact zero_lt_one
  have edges : ∀ (f : d.Collection → ℝ) (C : ℝ), (∀ x y, adj x y → |f x - f y| ≤ C * w x y) →
      ∀ x g, d.admits E r x g → |f (Collection.insert x g) - f x| ≤ C * size g := by
    intro f C hf x g hg
    rw [abs_sub_comm, ← wadd x g hg]
    exact hf _ _ (Or.inl ⟨g, hg, rfl⟩)
  set D : ℝ := 2 * (Fintype.card (Site R R) * Fintype.card J + 1) with hD
  have path : ∀ (f : d.Collection → ℝ) (C : ℝ), 0 ≤ C →
      (∀ x y, adj x y → |f x - f y| ≤ C * w x y) → ∀ x y, |f x - f y| ≤ C * D := by
    intro f C hC hf
    have base : ∀ x, |f x - f empty| ≤ C * (Fintype.card (Site R R) * Fintype.card J + 1) := by
      intro x
      rw [mul_add, mul_one]
      by_cases hx : d.active E r x
      · exact (path_bound hC (edges f C hf) hx).trans (le_add_of_nonneg_right hC)
      · have h1 := hf x empty (Or.inr ⟨hx, rfl⟩)
        rw [wout x empty hx, mul_one] at h1
        exact h1.trans (le_add_of_nonneg_left (mul_nonneg hC (by positivity)))
    intro x y
    refine (abs_sub_le _ (f empty) _).trans ?_
    rw [abs_sub_comm (f empty)]
    refine (add_le_add (base x) (base y)).trans (le_of_eq ?_)
    rw [hD]
    ring
  have contr : ∀ (f : d.Collection → ℝ) (C : ℝ), 0 ≤ C → Measurable f →
      (∃ K, ∀ x, |f x| ≤ K) → (∀ x y, adj x y → |f x - f y| ≤ C * w x y) →
      ∀ x y, adj x y →
        |(∫ z, f z ∂P x) - (∫ z, f z ∂P y)| ≤ (1 - step d / 2) * C * w x y := by
    rintro f C hC hfm ⟨K, hK⟩ hf x y hxy
    have hρ : 0 ≤ 1 - step d / 2 := by
      have := step_le_one (d := d)
      linarith
    rcases hxy with ⟨g, hg, rfl⟩ | ⟨hx, rfl⟩
    · rw [wadd x g hg, hPapply, hPapply, integral_kernel S hg.1 hfm hK,
        integral_kernel S (active_of_admits hg) hfm hK, abs_sub_comm]
      exact contraction S hA hfm hK hC (edges f C hf) hg
    · have h0 : P x = P empty := by
        rw [hPapply, hPapply, kernel_apply, kernel_apply, base_inactive hx,
          base_active (active_empty hA.chart)]
      rw [h0, sub_self, abs_zero]
      rw [wout x empty hx, mul_one]
      exact mul_nonneg hρ hC
  have hstat : (d.π E r).bind P = d.π E r := by
    have h : (P : d.Collection → Measure d.Collection) = fun γ => kernel S (r, γ) :=
      funext hPapply
    rw [h]
    exact stationary S hA
  let f : d.Collection → ℝ := fun γ => F (r, γ)
  have hfm : Measurable f := hF.comp measurable_prodMk_left
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM empty)
  obtain ⟨u, hum, hub, huser, humean, hueq, -⟩ :=
    ProbJumpInverse.proof d.Collection P (d.π E r) w adj (step d) D step_pos step_le_one
      (by positivity) hstat wpos path contr f (2 * M) (by linarith) hfm ⟨M, hM⟩ (by
        intro x y hxy
        have h1 : |f x - f y| ≤ 2 * M := by
          rw [two_mul]
          exact (abs_sub _ _).trans (add_le_add (hM x) (hM y))
        have h2 : 1 ≤ w x y := by
          rcases hxy with ⟨g, hg, rfl⟩ | ⟨hx, -⟩
          · rw [wadd x g hg]
            exact hA.sites g hg.2.1
          · rw [wout x y hx]
        exact h1.trans (le_mul_of_one_le_right (by linarith) h2))
  have hiter : ∀ (k : ℕ) (γ : d.Collection),
      probMarkovIterate (P.comap (Prod.snd : Unit × d.Collection → d.Collection)
          measurable_snd) (fun z => f z.2 - ∫ y, f y ∂d.π E r) k ((), γ) =
        probMarkovIterate (kernel S) (fun z => F z - m z.1) k (r, γ) := by
    intro k
    induction k with
    | zero =>
      intro γ
      change F (r, γ) - ∫ y, F (r, y) ∂d.π E r = F (r, γ) - m r
      rw [hm]
    | succ k ih =>
      intro γ
      simp only [probMarkovIterate]
      rw [Kernel.comap_apply, hPapply]
      exact integral_congr_ae (Filter.Eventually.of_forall ih)
  have hgu : g = u := by
    funext γ
    rw [(huser γ).2]
    exact tsum_congr fun k => by rw [hiter]
  rw [hgu]
  refine ⟨⟨_, hub⟩, humean, fun γ hγ => ?_⟩
  have h1 := hueq γ
  rw [hPapply, integral_kernel S hγ hum hub, ← hm] at h1
  have h2 : step d * (-gen d E r u γ) = step d * (F (r, γ) - m r) := by
    rw [← h1]
    ring
  exact mul_left_cancel₀ step_pos.ne' h2

end SigmaModel.HistoryInverseExists
