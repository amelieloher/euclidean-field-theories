module

public import Phi44.Proofs.Foundations.GPPS.Limit.CurrentMarginal
public import Phi44.Proofs.Foundations.GPPS.Limit.CylinderAtoms
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # The finite-coordinate Markov truncation of the mixed laws -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem endpoint_degree (x y : Site) (hxy : x ≠ y) (z : Site) :
    degree (Finsupp.single s(some x, some y) 1) (some z) =
      if z = x ∨ z = y then 1 else 0 := by
  classical
  simp [degree, Finsupp.sum_single_index, Sym2.mem_iff, Sym2.mk_isDiag_iff, hxy]

private theorem endpoint_monomial (U : Finset Site) {x y : Site}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (φ : Field) :
    monomial U (fun z => degree (Finsupp.single s(some x, some y) 1) (some z))
      (restrictTo U φ) = φ x * φ y := by
  classical
  let i : U := ⟨x, hx⟩
  let j : U := ⟨y, hy⟩
  have hij : i ≠ j := fun h => hxy (congrArg Subtype.val h)
  have he (z : U) : degree (Finsupp.single s(some x, some y) 1) (some z.val) =
      if z ∈ ({i, j} : Finset U) then 1 else 0 := by
    rw [endpoint_degree x y hxy]
    simp [i, j, Subtype.ext_iff]
  unfold monomial
  simp_rw [he]
  rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset U))
      (fun z _ hz => by rw [ite_eq_right hz, pow_zero])]
  rw [Finset.prod_pair hij]
  simp [i, j, restrictTo]

private theorem two_point_convergence {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x y : Site) :
    Tendsto (fun r => ∫ φ, φ x * φ y ∂μ r) atTop (𝓝 (∫ φ, φ x * φ y ∂ν)) := by
  classical
  let V : Finset Site := {x, y}
  let i : V := ⟨x, by simp [V]⟩
  let j : V := ⟨y, by simp [V]⟩
  let T (a : V → ℝ) := a i * a j
  have hp : PolyBounded T := by
    refine ⟨1, 2, fun a => ?_⟩
    rw [one_mul]
    have hb (z : V) : |a z| ≤ 1 + ∑ u, |a u| := by
      have hh := Finset.single_le_sum (f := fun u : V => |a u|)
        (fun u _ => abs_nonneg (a u)) (Finset.mem_univ z)
      linarith only [hh]
    simpa only [T, abs_mul, pow_two] using
      mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  exact (h V T ((continuous_apply i).mul (continuous_apply j)) hp).2.2

private theorem count_ae_zero_of_unused {P : Measure (TangledPair Site)} (e : Edge (Option Site))
    (h : P {q | q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0} = 0) (c : Bool) :
    ∀ᵐ q ∂P, edgeCount q c e = 0 := by
  have hv : ∀ᵐ q ∂P, ¬ (q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0) :=
    ae_iff.mpr (by simpa only [not_not] using h)
  filter_upwards [hv] with q hq
  cases c
  · exact not_not.mp fun hn => hq (Or.inl hn)
  · exact not_not.mp fun hn => hq (Or.inr hn)

/-- For each fixed edge and colour the finite first moments are eventually
bounded. The bound is obtained from the local two-spin moment limit. -/
public theorem mixed_law_edge_moment_bounded (he : GPPSCurrentExpansion.Stmt)
    (hm : GibbsMoments.Stmt) (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (c : Bool) (e : Edge (Option Site)) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ r in atTop,
      (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂mixedLaw g lam ρ r) ≤ B := by
  classical
  by_cases hl : ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k))
  · obtain ⟨x, k, rfl⟩ := hl
    let y := x + unitVec k
    have hxy : x ≠ y := by
      intro h
      have hk := congrFun h k
      simp [y, Pi.add_apply, unitVec] at hk
    let e := s(some x, some y)
    have hd : ¬ e.IsDiag := by simpa [e, Sym2.mk_isDiag_iff] using hxy
    let η (r : ℕ) : Field := if c then 0 else plusBoundary r
    let L (r : ℕ) := specification g lam 0 (box r) (η r)
    obtain ⟨γ, hγ, _⟩ := (hext g hg lam).2.1
    have hLc : ∃ ν, ConvergesLocallyWithMoments L ν := by
      cases c
      · exact ⟨γ, plus_box_convergence he hm hext hfkg hg lam hγ⟩
      · exact ⟨freeState g lam, (hfree g hg lam).2.2⟩
    obtain ⟨ν, hν⟩ := hLc
    let V : Finset Site := {x, y}
    let J := (latticeInteriorCoupling V e : ℝ≥0∞)
    let A (z : Site) := degree (Finsupp.single e 1) (some z)
    let d := ∫ φ, φ x * φ y ∂ν
    have hb : ∀ᶠ r in atTop, (∫ φ, φ x * φ y ∂L r) < d + 1 := by
      exact (tendsto_order.1 (two_point_convergence hν x y)).2 _ (lt_add_one d)
    refine ⟨J * ENNReal.ofReal (d + 1), ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [eventually_mem_box x, eventually_mem_box y, hb] with r hx hy hr
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    have hVU : V ⊆ U := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact Finset.mem_singleton.mp hz ▸ hy
    have hK : (cutCoupling K U (!c) e : ℝ≥0∞) = J := by
      change ((cutCoupling K U (!c) s(some x, some y) : NNReal) : ℝ≥0∞) = _
      rw [ordinary_cut_coupling hx hy]
      dsimp only [K]
      rw [ordinary_lattice_coupling]
      exact congrArg (fun z : NNReal => (z : ℝ≥0∞))
        (interior_coupling_local hVU (⟨x, by simp [V]⟩ : V) (⟨y, by simp [V]⟩ : V))
    have hη : ∀ z ∉ U, 0 ≤ η r z := by
      cases c <;> simp [η, plusBoundary, Real.rpow_nonneg]
    have hmapped := ((he g hg lam).2.2.2.1 U (η r) hη).2
    have hspin : spinLaw g lam U (!c) K = (L r).map (restrictTo U) := by
      change spinLaw g lam U (!c) K = (specification g lam 0 U (η r)).map (restrictTo U)
      rw [hmapped]
      cases c
      · rfl
      · exact free_spinLaw U (plusBoundary r) g lam
    obtain ⟨_, hint, h0, htop, hmTop, hformula⟩ := (he g hg lam).2.2.1 Site U (!c) K A
    have ht : currentMass g lam U (!c) K A / currentMass g lam U (!c) K 0 ≠ ⊤ :=
      ENNReal.div_ne_top hmTop.ne h0.ne'
    have hrestrict : Measurable (restrictTo U) := Measurable.of_eval fun z => measurable_pi_apply z.val
    rw [hspin] at hint hformula
    rw [integral_map hrestrict.aemeasurable hint.aestronglyMeasurable] at hformula
    simp_rw [show ∀ φ : Field, monomial U A (restrictTo U φ) = φ x * φ y
      from endpoint_monomial U hx hy hxy] at hformula
    change (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂mixedLaw g lam ρ r) ≤ _
    rw [mixed_law_edge_moment he hg lam hρ r c e hd, hK, ← ENNReal.ofReal_toReal ht, ← hformula]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hr.le) _
  · refine ⟨0, ENNReal.zero_lt_top, ?_⟩
    filter_upwards [eventually_zero_off_lattice e hl] with r hr
    have hz := count_ae_zero_of_unused e (mixed_law_used_edge_zero (g := g) (lam := lam) (ρ := ρ) e hr) c
    have hg' : (fun q => (edgeCount q c e : ℝ≥0∞)) =ᵐ[mixedLaw g lam ρ r] (fun _ => 0) :=
      hz.mono fun q hq => by simp [hq]
    rw [lintegral_congr_ae hg', lintegral_zero]

/-- Markov truncation on any finite set of current coordinates. -/
public theorem mixed_law_finite_edge_truncation (he : GPPSCurrentExpansion.Stmt)
    (hm : GibbsMoments.Stmt) (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : Finset (Edge (Option Site))) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ r in atTop,
      mixedLaw g lam ρ r {q | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e} < ε := by
  classical
  let I := F × Bool
  let f (i : I) (q : TangledPair Site) : ℝ≥0∞ := (edgeCount q i.2 i.1.val : ℕ)
  let T (q : TangledPair Site) := ∑ i : I, f i q
  have hf (i : I) : Measurable (f i) :=
    (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp (measurable_edgeCount i.2 i.1.val)
  have hT : Measurable T := Finset.measurable_sum _ fun i _ => hf i
  choose B hB hbound using fun i : I => mixed_law_edge_moment_bounded he hm hext hfkg hfree hg lam hρ i.2 i.1.val
  let C := ∑ i : I, B i
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hB i
  have hTbound : ∀ᶠ r in atTop, (∫⁻ q, T q ∂mixedLaw g lam ρ r) ≤ C := by
    filter_upwards [eventually_all.mpr hbound] with r hr
    rw [show (∫⁻ q, T q ∂mixedLaw g lam ρ r) =
      ∑ i : I, ∫⁻ q, f i q ∂mixedLaw g lam ρ r from lintegral_finsetSum _ fun i _ => hf i]
    exact Finset.sum_le_sum fun i _ => hr i
  have hdecay : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC.ne)
  obtain ⟨N, hN, hNε⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and ((tendsto_order.1 hdecay).2 ε hε)).exists
  have hn0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hNinv := ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top N)
  refine ⟨N, ?_⟩
  filter_upwards [hTbound] with r hr
  let P := mixedLaw g lam ρ r
  let E := {q : TangledPair Site | ∃ e ∈ F, ∃ c : Bool, N ≤ edgeCount q c e}
  have hE : E ⊆ {q | (N : ℝ≥0∞) ≤ T q} := by
    rintro q ⟨e, heF, c, hc⟩
    let i : I := (⟨e, heF⟩, c)
    have hfi : (N : ℝ≥0∞) ≤ f i q := by
      change (N : ℝ≥0∞) ≤ (edgeCount q c e : ℝ≥0∞)
      exact_mod_cast hc
    exact hfi.trans (Finset.single_le_sum (f := fun j : I => f j q) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hM : (N : ℝ≥0∞) * P E ≤ C :=
    ((mul_le_mul_right (measure_mono hE) _).trans
      (mul_meas_ge_le_lintegral hT (N : ℝ≥0∞))).trans hr
  calc
    P E = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * P E) := by rw [← mul_assoc, hNinv, one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * C := mul_le_mul_right hM _
    _ < ε := hNε

private theorem count_fiber_cylinder (c : Bool) (e : Edge (Option Site)) (k : ℕ) :
    IsCurrentCylinder {q | edgeCount q c e = k} := by
  refine ⟨{e}, ∅, fun p q h _ => ?_⟩
  have he := h e (Finset.mem_singleton_self e)
  cases c
  · change p.1.1 e = k ↔ q.1.1 e = k
    rw [he.1]
  · change p.1.2 e = k ↔ q.1.2 e = k
    rw [he.2]

private theorem lintegral_edgeCount_eq_tsum (Q : Measure (TangledPair Site))
    (c : Bool) (e : Edge (Option Site)) :
    (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂Q) =
      ∑' k : ℕ, (k : ℝ≥0∞) * Q {q | edgeCount q c e = k} := by
  have hcast := measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)
  rw [← lintegral_map hcast (measurable_edgeCount c e), lintegral_countable']
  exact tsum_congr fun k => by
    rw [Measure.map_apply (measurable_edgeCount c e) (measurableSet_singleton k)]
    rfl

/-- Finite-volume first moment bounds pass to any cylinder limit, by finite
sums of the nonnegative one-coordinate masses. -/
public theorem mixed_limit_edge_moment_lt_top {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (c : Bool) (e : Edge (Option Site)) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∀ᶠ r in atTop, (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂mixedLaw g lam ρ r) ≤ B) :
    (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂P) < ⊤ := by
  rw [lintegral_edgeCount_eq_tsum, ENNReal.tsum_eq_iSup_sum]
  refine (iSup_le fun F => ?_).trans_lt hB
  have hl (k : ℕ) :
      Tendsto (fun r => (k : ℝ≥0∞) * mixedLaw g lam ρ r {q | edgeCount q c e = k}) atTop
        (𝓝 ((k : ℝ≥0∞) * P {q | edgeCount q c e = k})) :=
    ENNReal.Tendsto.const_mul
      (hP.2.2 _ (measurable_edgeCount c e (measurableSet_singleton k)) (count_fiber_cylinder c e k))
      (Or.inr (ENNReal.natCast_ne_top k))
  apply le_of_tendsto (tendsto_finsetSum F fun k _ => hl k)
  filter_upwards [h] with r hr
  rw [lintegral_edgeCount_eq_tsum] at hr
  exact (ENNReal.sum_le_tsum F).trans hr

/-- Each lattice block has finite expected total degree in the mixed limit. -/
public theorem mixed_limit_degree_lt_top (he : GPPSCurrentExpansion.Stmt)
    (hm : GibbsMoments.Stmt) (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) (x : Site) :
    (∫⁻ q, (latticeDegree q x : ℝ≥0∞) ∂P) < ⊤ := by
  have hf (c : Bool) (e : Edge (Option Site)) : Measurable fun q => (edgeCount q c e : ℝ≥0∞) :=
    (measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (measurable_edgeCount c e)
  have hi (c : Bool) (e : Edge (Option Site)) :
      (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂P) < ⊤ := by
    obtain ⟨B, hB, h⟩ := mixed_law_edge_moment_bounded he hm hext hfkg hfree hg lam hρ c e
    exact mixed_limit_edge_moment_lt_top hP c e hB h
  let e (k : Fin 4) := s(some x, some (x + unitVec k))
  let f (k : Fin 4) := s(some x, some (x - unitVec k))
  let T (k : Fin 4) (q : TangledPair Site) :=
    (edgeCount q false (e k) : ℝ≥0∞) + (edgeCount q true (e k) : ℝ≥0∞) +
      (edgeCount q false (f k) : ℝ≥0∞) + (edgeCount q true (f k) : ℝ≥0∞)
  have hT (k : Fin 4) : Measurable (T k) :=
    (((hf false (e k)).add (hf true (e k))).add (hf false (f k))).add (hf true (f k))
  have hq (q : TangledPair Site) : (latticeDegree q x : ℝ≥0∞) = ∑ k, T k q := by
    simp [latticeDegree, T, e, f, edgeCount]
  simp_rw [hq]
  rw [lintegral_finsetSum _ (fun k _ => hT k)]
  refine ENNReal.sum_lt_top.mpr fun k _ => ?_
  dsimp only [T]
  rw [lintegral_add_right _ (hf true (f k)), lintegral_add_right _ (hf false (f k)),
    lintegral_add_right _ (hf true (e k))]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨
    ENNReal.add_lt_top.mpr ⟨hi false (e k), hi true (e k)⟩, hi false (f k)⟩, hi true (f k)⟩

end Phi44.Proofs.GPPSLimit
