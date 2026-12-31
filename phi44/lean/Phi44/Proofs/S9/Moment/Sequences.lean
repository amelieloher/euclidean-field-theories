module

public import Phi44.Proofs.S9.Moment.Polynomial
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Moment.Bounds
import Phi44.Proofs.S9.Moment.Distance
import Phi44.Proofs.S9.Moment.Tempered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness for the two sequences of finite laws in Lemma 9.1. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs.Moment

/-- The probability measures of the growing finite lattice sets. -/
@[expose] noncomputable def latticeProb (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (lamk hk : ℕ → ℝ) (Uk : ℕ → Finset Site) (ηk : ℕ → Field) (n : ℕ) :
    ProbabilityMeasure Field :=
  ⟨specification g (lamk n) (hk n) (Uk n) (ηk n),
    dataSpecification_uniform g (lamk n) (hk n) (Uk n) (ηk n) ▸
      ((h g hg).1 (SiteData.uniform (lamk n) (hk n)) (Uk n) (ηk n)).1⟩

/-- Reduction of a lattice site modulo the torus side. -/
@[expose] def modSite (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

theorem measurable_periodize (N : ℕ) : Measurable (periodize N) :=
  Measurable.of_eval fun x => measurable_pi_apply (modSite N x)

theorem dataTorusGibbs_uniform (N : ℕ) [NeZero N] (g m h : ℝ) :
    dataTorusGibbs N g (SiteData.uniform m h) = torusGibbsField N m g h := by
  simp only [dataTorusGibbs, dataTorusEnergy_uniform, torusGibbsField]

/-- The probability measures of the periodic lattice fields. -/
@[expose] noncomputable def periodicProb (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    (lamk hk : ℕ → ℝ) (Nk : ℕ → ℕ) (n : ℕ) : ProbabilityMeasure Field := by
  let N := Nk n + 1
  let : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let μ := torusGibbsField N (lamk n) g (hk n)
  have hμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (torusGibbsField N (lamk n) g (hk n))
    rw [← dataTorusGibbs_uniform]
    exact ((h g hg).2.1 N _).1
  exact ⟨torusLaw N μ, (Measure.isProbabilityMeasure_map_iff (measurable_periodize N).aemeasurable).2 hμ⟩

theorem modSite_injOn_eventually (Nk : ℕ → ℕ) (hN : Tendsto Nk atTop atTop) (V : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (modSite (Nk n + 1)) (V : Set Site) := by
  let d := ∑ x ∈ V, ∑ k : Fin 4, (x k).natAbs
  have hd (x : Site) (hx : x ∈ V) (k : Fin 4) : (x k).natAbs ≤ d :=
    (Finset.single_le_sum (f := fun i : Fin 4 => (x i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun y : Site => ∑ i : Fin 4, (y i).natAbs)
        (fun _ _ => Nat.zero_le _) hx)
  filter_upwards [tendsto_atTop.1 hN (2 * d)] with n hn
  intro x hx y hy hxy
  funext k
  have he : (x k : ZMod (Nk n + 1)) = (y k : ZMod (Nk n + 1)) := congrFun hxy k
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hn' : (x k - y k).natAbs < Nk n + 1 := by
    have hh := Int.natAbs_add_le (x k) (-(y k))
    rw [Int.natAbs_neg, ← sub_eq_add_neg] at hh
    exact (hh.trans (Nat.add_le_add (hd x hx k) (hd y hy k))).trans_lt (by omega)
  have hdiv' : Nk n + 1 ∣ (x k - y k).natAbs := by
    have hh := Int.natAbs_dvd_natAbs.mpr hdiv
    rw [show y k - x k = -(x k - y k) by ring, Int.natAbs_neg] at hh
    exact_mod_cast hh
  have hz : (x k - y k).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdiv' hn'
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

private theorem parameter_bound {l a : ℝ} {lk ak : ℕ → ℝ}
    (hl : Tendsto lk atTop (𝓝 l)) (ha : Tendsto ak atTop (𝓝 a)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n, |lk n| ≤ L - 2 ∧ |ak n| ≤ L := by
  obtain ⟨L, hL⟩ := hl.abs.bddAbove_range
  obtain ⟨A, hA⟩ := ha.abs.bddAbove_range
  refine ⟨max (max L A) 0 + 2, by positivity, fun n => ?_⟩
  have h₁ := (hL (Set.mem_range_self n)).trans ((le_max_left L A).trans (le_max_left (max L A) (0 : ℝ)))
  have h₂ := (hA (Set.mem_range_self n)).trans ((le_max_right L A).trans (le_max_left (max L A) (0 : ℝ)))
  constructor <;> linarith

private theorem sequence_exp {P : ℕ → ProbabilityMeasure Field} (C : ℝ)
    (h : ∀ V : Finset Site, ∃ B : ℕ → ℝ,
      Tendsto B atTop (𝓝 (C * V.card)) ∧ ∀ᶠ n in atTop,
        ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(P n : Measure Field) ≤
          ENNReal.ofReal (Real.exp (B n))) :
    ∃ (s : ℕ → ℕ) (γ : ProbabilityMeasure Field), StrictMono s ∧ Tendsto (P ∘ s) atTop (𝓝 γ) ∧
      IsTempered γ ∧ ConvergesLocallyWithMoments (fun n => (P (s n) : Measure Field)) γ := by
  have hevent (V : Finset Site) : ∀ᶠ n in atTop,
      ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(P n : Measure Field) ≤
        ENNReal.ofReal (Real.exp (C * V.card + 1)) := by
    obtain ⟨B, hB, hh⟩ := h V
    filter_upwards [hh, (tendsto_order.1 hB).2 _ (lt_add_one _)] with n hn hbn
    exact hn.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hbn.le))
  have hsng (x : Site) : ∀ᶠ n in atTop,
      ∫⁻ φ, ENNReal.ofReal (squareWeight {x} φ) ∂(P n : Measure Field) ≤
        ENNReal.ofReal (Real.exp (C + 1)) := by
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hevent {x}
  obtain ⟨s, γ, hs, hlim⟩ := probability_subsequence P (C + 1) hsng
  have hγ (V : Finset Site) :
      ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂(γ : Measure Field) ≤
        ENNReal.ofReal (Real.exp (C * V.card)) := by
    obtain ⟨B, hB, hh⟩ := h V
    exact limit_exp_bound hlim V (B ∘ s) (hB.comp hs.tendsto_atTop) (hs.tendsto_atTop.eventually hh)
  refine ⟨s, γ, hs, hlim, tempered_of_exponential γ C hγ, local_moments_of_exp_bounds hlim ?_⟩
  exact fun V => ⟨C * V.card + 1, (hγ V).trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))), hs.tendsto_atTop.eventually (hevent V)⟩

theorem lattice_subsequence (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    {lam a : ℝ} {lamk hk ρk : ℕ → ℝ} {Uk : ℕ → Finset Site} {ηk : ℕ → Field}
    (hU : ∀ x, ∀ᶠ n in atTop, x ∈ Uk n) (hη : ∀ n, ExteriorBoundedBy (Uk n) (ηk n) (ρk n))
    (hρ : Tendsto (fun n => ρk n ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (Uk n) 0) atTop (𝓝 0))
    (hl : Tendsto lamk atTop (𝓝 lam)) (ha : Tendsto hk atTop (𝓝 a)) :
    ∃ (s : ℕ → ℕ) (γ : ProbabilityMeasure Field),
      StrictMono s ∧ Tendsto (latticeProb h hg lamk hk Uk ηk ∘ s) atTop (𝓝 γ) ∧ IsTempered γ ∧
      ConvergesLocallyWithMoments
        (fun n => specification g (lamk (s n)) (hk (s n)) (Uk (s n)) (ηk (s n))) γ := by
  obtain ⟨L, hL, hparam⟩ := parameter_bound hl ha
  have hdecay (x : Site) :
      Tendsto (fun n => ρk n ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (Uk n) x) atTop (𝓝 0) := by
    have hupper (n : ℕ) := mul_le_mul_of_nonneg_left (boundary_decay_le (Uk n) 0 x) (sq_nonneg (ρk n))
    have ht := hρ.const_mul ((2 : ℝ) ^ l1Dist 0 x)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => by positivity) (fun n => ?_)
    convert hupper n using 1
    ring
  apply sequence_exp (2 * recurrenceConstant g L)
  intro V
  have hV : ∀ᶠ n in atTop, V ⊆ Uk n :=
    (eventually_all_finset V).mpr (fun x _ => hU x)
  let B (n : ℕ) := 2 * recurrenceConstant g L * V.card +
    ρk n ^ 2 * ∑ y ∈ V, (2⁻¹ : ℝ) ^ distToExterior (Uk n) y
  have hBt : Tendsto B atTop (𝓝 (2 * recurrenceConstant g L * V.card)) := by
    simp only [B, Finset.mul_sum]
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_finsetSum V fun y _ => hdecay y).const_add (2 * recurrenceConstant g L * V.card)
  refine ⟨B, hBt, ?_⟩
  filter_upwards [hV] with n hn
  change ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂specification g (lamk n) (hk n) (Uk n) (ηk n) ≤ _
  rw [← dataSpecification_uniform]
  exact (lattice_bound h hg hL (SiteData.uniform (lamk n) (hk n)) (fun _ => hparam n)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (Uk n) V hn (ρk n) (ηk n) (hη n)).2

theorem torus_subsequence (h : DataGibbsIsProbability.Stmt) {g : ℝ} (hg : 0 < g)
    {lam a : ℝ} {lamk hk : ℕ → ℝ} {Nk : ℕ → ℕ} (hN : Tendsto Nk atTop atTop)
    (hl : Tendsto lamk atTop (𝓝 lam)) (ha : Tendsto hk atTop (𝓝 a)) :
    ∃ (s : ℕ → ℕ) (γ : ProbabilityMeasure Field),
      StrictMono s ∧ Tendsto (periodicProb h hg lamk hk Nk ∘ s) atTop (𝓝 γ) ∧ IsTempered γ ∧
      ConvergesLocallyWithMoments
        (fun n => torusLaw (Nk (s n) + 1) (torusGibbsField (Nk (s n) + 1) (lamk (s n)) g (hk (s n)))) γ := by
  obtain ⟨L, hL, hparam⟩ := parameter_bound hl ha
  apply sequence_exp (2 * recurrenceConstant g L)
  intro V
  refine ⟨fun _ => 2 * recurrenceConstant g L * V.card, tendsto_const_nhds, ?_⟩
  filter_upwards [modSite_injOn_eventually Nk hN V] with n hn
  let N := Nk n + 1
  let : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let W := V.image (modSite N)
  have hw : W.card = V.card := Finset.card_image_of_injOn hn
  have hm : Measurable (fun φ => ENNReal.ofReal (squareWeight V φ)) :=
    (squareWeight_continuous V).measurable.ennreal_ofReal
  change ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂torusLaw N (torusGibbsField N _ _ _) ≤ _
  rw [← dataTorusGibbs_uniform, torusLaw, lintegral_map hm (measurable_periodize N)]
  have he (φ : TorusField N) : squareWeight V (periodize N φ) =
      Real.exp (∑ y ∈ W, φ y ^ 2) := by
    unfold squareWeight W
    rw [Finset.sum_image fun x hx y hy hxy => hn hx hy hxy]
    rfl
  simp_rw [he]
  rw [← hw]
  exact (torus_bound h hg hL N (SiteData.uniform (lamk n) (hk n)) (fun _ => hparam n)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) W).2

end Phi44.Proofs.Moment
