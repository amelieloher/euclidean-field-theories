module

public import Phi44.Statements.Foundations.Fnd.GPPS.Magnetisation
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.S9.ExtremalMeasures
import Phi44.Proofs.Foundations.GPPS.Perc.Comparison
import Phi44.Proofs.Foundations.GPPS.Perc.Near
import Phi44.Proofs.Foundations.GPPS.Perc.Spins
import Phi44.Proofs.Foundations.GPPS.Limit.Box
import Phi44.Proofs.Foundations.GPPS.Cluster.Boxes
import Phi44.Proofs.Foundations.GPPS.Cluster.Moments

/-! # GPPS Lemma 6.6: mixed-current percolation bounds the free correlation -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open Phi44.GPPS Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSPerc

private theorem product_lower_at_limit (h1 : GPPSCurrentExpansion.Stmt)
    (h2 : GPPSTangledSwitching.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) (hm : current_events_measurable)
    {κ : ℝ≥0} {M s : ℕ}
    (hκ : ∀ a b : ℕ, Even a → Even b → a + b ≤ M + 2 → ∀ p : LocalTangling a b,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ a b p)
    {x y : Site} (hne : x ≠ y) {d : ℝ≥0∞}
    (hE : ∀ᶠ r in atTop, d / 2 < mixedLaw g lam ρ r (boundedConnection (box s) M x y))
    {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) :
    (insertionFactor g lam κ * (d / 2)).toReal ≤
      (∫ φ, φ x * φ y ∂γ) * (∫ φ, φ x * φ y ∂ν) := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((two_point_moments hγ x y).2.mul (two_point_moments hν.2 x y).2)
  have hnbr (z : Site) : ∀ᶠ r in atTop, latticeNeighbours z ⊆ box r :=
    (eventually_all_finset _).mpr fun w (_ : w ∈ latticeNeighbours z) => eventually_mem_box w
  filter_upwards [hE, eventually_ge_atTop s, eventually_mem_box x, eventually_mem_box y, hnbr x, hnbr y]
    with r hr hsr hx hy hNx hNy
  have hc := finite_comparison h1 h2 hg hρ hm hκ (box_mono hsr) hx hy hne hNx hNy
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  let A := pairMoment x y
  have hExp := (h1 g hg lam).2.2.1
  have hP := hExp Site U true K A
  have hF := hExp Site U false K A
  have htop : (currentMass g lam U true K A / currentMass g lam U true K 0) *
      (currentMass g lam U false K A / currentMass g lam U false K 0) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hP.2.2.2.2.1.ne hP.2.2.1.ne')
      (ENNReal.div_ne_top hF.2.2.2.2.1.ne hF.2.2.1.ne')
  have hmass := (mul_le_mul_right hr.le (insertionFactor g lam κ)).trans hc
  have hreal := ENNReal.toReal_mono htop hmass
  simpa only [U, K, A, ENNReal.toReal_mul, plus_current_ratio h1 (lam := lam) hg hx hy,
    free_current_ratio h1 (lam := lam) hg (plusBoundary r) hx hy] using hreal

private theorem free_two_point_nonneg (h1 : GPPSCurrentExpansion.Stmt) {g lam : ℝ}
    (hg : 0 < g) {ν : Measure Field} (hν : IsFreeState g lam ν) (x y : Site) :
    0 ≤ ∫ φ, φ x * φ y ∂ν := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (two_point_moments hν.2 x y).2
  filter_upwards [eventually_mem_box x, eventually_mem_box y] with r hx hy
  rw [← free_current_ratio h1 hg 0 hx hy]
  exact ENNReal.toReal_nonneg

private theorem lower_of_connections
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GPPSTangledSwitching.Stmt)
    (h3 : GPPSPositivityOfTanglings.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure ClusterPair} (hP : IsMixedCurrentLimit g lam ρ P)
    (hm : current_events_measurable) (hMix : IsTangledMixing P)
    {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hInv : IsTranslationInvariant γ) (hν : IsFreeState g lam ν) {d : ℝ≥0∞}
    (hd : 0 < d) (hdtop : d < ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, x ≠ y → d < P (connection x y) → c ≤ ∫ φ, φ x * φ y ∂ν := by
  obtain ⟨M, hM⟩ := boundedConnection_finite_lower hP hm hMix hd
  obtain ⟨κ, hκpos, hκ⟩ := h3 g hg lam (M + 2)
  obtain ⟨hprob, hmom, _⟩ := h1 g hg lam
  let : IsProbabilityMeasure (singleLaw g lam) := hprob
  let B : ℝ := max 1 (∫ φ, φ 0 * φ 0 ∂γ)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let a := insertionFactor g lam κ * (d / 2)
  have hκ₀ : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hκpos.ne'
  have hm₂ := even_moment_pos hmom 1
  have hfactor : insertionFactor g lam κ ≠ 0 := by
    unfold insertionFactor
    exact mul_ne_zero (pow_ne_zero _ hκ₀) (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hm₂).ne')
  have hhalf : 0 < d / 2 := ENNReal.div_pos hd.ne' (by norm_num)
  have ha : 0 < a.toReal := by
    apply ENNReal.toReal_pos (ENNReal.mul_pos hfactor hhalf.ne').ne'
    have hfin : insertionFactor g lam κ ≠ ⊤ := by
      unfold insertionFactor
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    exact ENNReal.mul_ne_top hfin (ENNReal.div_ne_top hdtop.ne (by norm_num))
  refine ⟨a.toReal / B, div_pos ha hB, fun x y hne hxy => (div_le_iff₀ hB).mpr ?_⟩
  obtain ⟨s, hs⟩ := hM x y hxy
  have hlow := product_lower_at_limit h1 h2 hg hρ hm (hκ ρ hρ) hne hs hγ hν
  rw [mul_comm]
  exact hlow.trans (mul_le_mul_of_nonneg_right ((two_point_upper hγ hInv x y).trans
    (le_max_right _ _)) (free_two_point_nonneg h1 hg hν x y))

private theorem uniform_of_cofinite {f : Site → ℝ} (hpos : ∀ y, 0 < f y)
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ y in cofinite, c ≤ f y) :
    ∃ b : ℝ, 0 < b ∧ ∀ y, b ≤ f y := by
  classical
  have hS : {y | ¬ c ≤ f y}.Finite := by
    simpa only [Filter.eventually_cofinite] using h
  let S := hS.toFinset
  have hsmall : ∃ b : ℝ, 0 < b ∧ b ≤ c ∧ ∀ y ∈ S, b ≤ f y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨c, hc, le_rfl, by simp⟩
    | @insert y S _ ih =>
      obtain ⟨b, hb, hbc, hS⟩ := ih
      refine ⟨min b (f y), lt_min hb (hpos y), (min_le_left _ _).trans hbc, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hS z hz)
  obtain ⟨b, hb, hbc, hsmall'⟩ := hsmall
  refine ⟨b, hb, fun y => ?_⟩
  by_cases hy : c ≤ f y
  · exact hbc.trans hy
  · exact hsmall' y (hS.mem_toFinset.mpr hy)

/-- GPPS Lemma 6.6, equations (6.5)–(6.6). -/
public theorem gppsPercolationBoundsFreeCorrelation_of
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GPPSTangledSwitching.Stmt)
    (h3 : GPPSPositivityOfTanglings.Stmt) (h4 : GPPSMixedCurrentLimit.Stmt)
    (h5 : GPPSUniqueInfiniteCluster.Stmt) (h6 : GibbsMoments.Stmt)
    (h7 : ExtremalMeasures.Stmt) : GPPSPercolationBoundsFreeCorrelation.Stmt := by
  have _ := h6
  intro g hg lam ρ hρ P hP ν hν x hx
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨_, hPlus, hm, hLimit⟩ := h4 g hg lam
  obtain ⟨hMix, hSupport, _⟩ := (hLimit ρ hρ).2 P hP
  obtain ⟨γ, hγ, _⟩ := (h7 g hg lam).2.1
  have hInv := ((h7 g hg lam).2.2.2.1 γ hγ).1
  have hLower := fun d => lower_of_connections h1 h2 h3 hg hρ hP hm hMix (hPlus γ hγ) hInv hν (d := d)
  obtain ⟨d, hd, hFar⟩ := distant_connection_lower hm hMix (h5 g hg lam ρ hρ P hP) x hx
  have hdtop : d < ⊤ := by
    obtain ⟨y, hy⟩ := hFar.exists
    exact hy.trans_le le_top
  obtain ⟨c, hc, hfar⟩ := hLower d hd hdtop
  obtain ⟨hp, hmom, _⟩ := h1 g hg lam
  let : IsProbabilityMeasure (singleLaw g lam) := hp
  have hdiag : singleMoment g lam 2 ≤ ∫ φ, φ x * φ x ∂ν := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (two_point_moments hν.2 x x).2
    exact (eventually_mem_box x).mono fun _ hr => free_diagonal_lower h1 hg hr
  have hpos (y : Site) : 0 < ∫ φ, φ x * φ y ∂ν := by
    by_cases hxy : x = y
    · subst y
      exact (even_moment_pos hmom 1).trans_le hdiag
    · have hSupport' : ∀ᵐ q ∂P, HasLatticeSupport q := hSupport.mono fun _ h => h.1
      obtain ⟨e, he, hey⟩ := exists_between (connection_pos h1 h3 hg hρ hP hm hSupport' x y)
      obtain ⟨b, hb, hl⟩ := hLower e he (hey.trans_le le_top)
      exact hb.trans_le (hl x y hxy hey)
  refine uniform_of_cofinite hpos (lt_min hc (even_moment_pos hmom 1)) ?_
  filter_upwards [hFar] with y hy
  by_cases he : x = y
  · subst y
    exact (min_le_right _ _).trans hdiag
  · exact (min_le_left _ _).trans (hfar x y he hy)

end Phi44.Proofs
