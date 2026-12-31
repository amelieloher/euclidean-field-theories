module

public import Phi44Eps.Proofs.S15.Langevin.InitialLaw
public import Phi44Eps.Proofs.S15.Langevin.Model
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.S15.Langevin.Comparison
import Phi44Eps.Proofs.S15.Langevin.NoiseLaw
import Phi44Eps.Proofs.S15.Langevin.PathSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The laws of the dynamics on the tori converge

`tendsto_laws`: Steps 2 and 3 of the proof of Proposition 15.6 (`paper/phi44eps.tex`, lines 5698–5712). The paper couples the initial fields by the theorem of Skorokhod. Here the dynamics on
every torus and the solution on `ℤ³` are compared with the solutions for the data in a finite set `S`. By `exists_cut_bound` the errors are small uniformly in the torus if `S` is large. For
a fixed `S` and a fixed path of the noise the solution is a continuous function of the initial field in `S`, so its law converges with the laws of finitely many spins.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

variable {ε : ℝ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W : Site → ℝ≥0 → Ω₀ → ℝ}

/-- The solution for the data in `S`, as a function on the product space. -/
private theorem exists_cutMap (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ} (hg : 0 ≤ g) (m : ℝ) (hW : IsSiteNoise W P₀) (S : Finset Site) :
    ∃ Z : Field × Ω₀ → C(ℝ≥0, Field), (∀ ω, Continuous fun ψ => Z (ψ, ω)) ∧ (∀ ω (ψ ψ' : Field), (∀ x ∈ S, ψ x = ψ' x) → Z (ψ, ω) = Z (ψ', ω)) ∧
      ∀ (ν : Measure Field) [IsProbabilityMeasure ν], AEMeasurable Z (ν.prod P₀) ∧ ∀ᵐ z ∂ν.prod P₀, Solves ε m g (cutData S (z.1, noisePath W z.2)) (Z z) := by
  classical
  have hex : ∀ ω, ∃ Y : Field → C(ℝ≥0, Field), Continuous Y ∧ (∀ ψ ψ' : Field, (∀ x ∈ S, ψ x = ψ' x) → Y ψ = Y ψ') ∧
      ((∀ x, noisePath W ω x 0 = 0 ∧ Continuous (noisePath W ω x)) → ∀ ψ, Solves ε m g (cutData S (ψ, noisePath W ω)) (Y ψ)) := fun ω => by
    by_cases h : ∀ x, noisePath W ω x 0 = 0 ∧ Continuous (noisePath W ω x)
    · obtain ⟨Y, h1, h2, h3⟩ := exists_cutFlow hε hg m S (fun x => (h x).1) fun x => (h x).2
      exact ⟨Y, h1, h3, fun _ => h2⟩
    · exact ⟨fun _ => 0, continuous_const, fun _ _ _ => rfl, fun h' => (h h').elim⟩
  choose Y hY1 hY2 hY3 using hex
  refine ⟨fun z => Y z.2 z.1, hY1, hY2, fun ν _ => ?_⟩
  have hs : ∀ᵐ z ∂ν.prod P₀, Solves ε m g (cutData S (z.1, noisePath W z.2)) (Y z.2 z.1) := by
    have h := Measure.quasiMeasurePreserving_snd (μ := ν) |>.ae (ae_noise_regular hW)
    filter_upwards [h] with z hz using hY3 z.2 hz z.1
  have hd : AEMeasurable (fun z : Field × Ω₀ => cutData S (z.1, noisePath W z.2)) (ν.prod P₀) :=
    (measurable_cutData S).comp_aemeasurable (aemeasurable_data ν (aemeasurable_noisePath hW))
  obtain ⟨Z, hZ, hZs⟩ := exists_randomPath hε hg m hd (by filter_upwards [hs] with z hz using ⟨hz.initial, hz.driver⟩)
  refine ⟨hZ.congr ?_, hs⟩
  filter_upwards [hs, hZs] with z h1 h2
  exact ContinuousMap.ext fun t => congrFun (h2.unique hε hg h1) t

/-- The means of a function of two random paths which are close with a large probability. -/
private theorem abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z Z' : Ω → C(ℝ≥0, Field)} (hZ : AEMeasurable Z P)
    (hZ' : AEMeasurable Z' P) {F : C(ℝ≥0, Field) → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ u, |F u| ≤ B) {η d : ℝ} (hη : 0 < η) {T : ℝ≥0} {s : Finset Site}
    (hmod : ∀ u v : C(ℝ≥0, Field), (∀ t ≤ T, ∀ x ∈ s, |u t x - v t x| < d) → |F u - F v| < η) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ x ∈ s, P {ω | ∃ t ≤ T, d ≤ |Z ω t x - Z' ω t x|} ≤ ENNReal.ofReal b) : |(∫ ω, F (Z ω) ∂P) - ∫ ω, F (Z' ω) ∂P| ≤ η + 2 * B * b := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hi : ∀ {Z : Ω → C(ℝ≥0, Field)}, AEMeasurable Z P → Integrable (fun ω => F (Z ω)) P := fun hZ =>
    (integrable_const B).mono' (hF.measurable.comp_aemeasurable hZ).aestronglyMeasurable (.of_forall fun ω => hB _)
  set A : Set Ω := toMeasurable P (⋃ x ∈ s, {ω | ∃ t ≤ T, d ≤ |Z ω t x - Z' ω t x|}) with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAP : P.real A ≤ b := by
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    rw [hA, measure_toMeasurable]
    exact (measure_biUnion_finset_le s _).trans h
  have hle : ∀ ω, |F (Z ω) - F (Z' ω)| ≤ η + A.indicator (fun _ => 2 * B) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h1 := (abs_sub (F (Z ω)) (F (Z' ω))).trans (add_le_add (hB _) (hB _))
      linarith only [h1, hη]
    · rw [indicator_of_notMem hω, add_zero]
      refine (hmod _ _ fun t ht x hx => ?_).le
      by_contra! hd
      exact hω (subset_toMeasurable _ _ (mem_biUnion hx ⟨t, ht, hd⟩))
  have hind : Integrable (A.indicator fun _ => 2 * B) P := (integrable_const _).indicator hAm
  rw [← integral_sub (hi hZ) (hi hZ')]
  calc |∫ ω, (F (Z ω) - F (Z' ω)) ∂P| ≤ ∫ ω, |F (Z ω) - F (Z' ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (η + A.indicator (fun _ => 2 * B) ω) ∂P := integral_mono ((hi hZ).sub (hi hZ')).abs ((integrable_const _).add hind) hle
    _ = η + P.real A * (2 * B) := by
        rw [integral_add (integrable_const _) hind, integral_indicator_const _ hAm, integral_const, probReal_univ, one_smul, smul_eq_mul]
    _ ≤ _ := by
        rw [mul_comm (P.real A)]
        gcongr

/-- For the data in a fixed finite set the means converge. -/
private theorem tendsto_cutMap {g : ℝ≥0∞} {lams : ℕ → ℝ} {ns : ℕ → ℕ+} {μ : Measure Field} [IsProbabilityMeasure μ] (hns : Tendsto ns atTop atTop)
    (hloc : ConvergesLocally (fun j => torusFieldLaw (ns j) ε g (lams j) ⊤ 0) atTop μ)
    (hP : ∀ j, IsProbabilityMeasure ((torusLaw (ns j) ε g (lams j) 0 0).map (periodicField (ns j)))) {S : Finset Site} {Z : Field × Ω₀ → C(ℝ≥0, Field)}
    (hc : ∀ ω, Continuous fun ψ => Z (ψ, ω)) (hS : ∀ ω (ψ ψ' : Field), (∀ x ∈ S, ψ x = ψ' x) → Z (ψ, ω) = Z (ψ', ω))
    (hZ : ∀ (ν : Measure Field) [IsProbabilityMeasure ν], AEMeasurable Z (ν.prod P₀)) {F : C(ℝ≥0, Field) → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ u, |F u| ≤ B) :
    Tendsto (fun j => ∫ z, F (Z z) ∂((torusLaw (ns j) ε g (lams j) 0 0).map (periodicField (ns j))).prod P₀) atTop (𝓝 (∫ z, F (Z z) ∂μ.prod P₀)) := by
  have hi : ∀ (ν : Measure Field) [IsProbabilityMeasure ν], Integrable (fun z => F (Z z)) (ν.prod P₀) := fun ν _ =>
    (integrable_const B).mono' (hF.measurable.comp_aemeasurable (hZ ν)).aestronglyMeasurable (.of_forall fun z => hB _)
  rw [integral_prod_symm _ (hi μ)]
  refine (tendsto_integral_of_dominated_convergence (fun _ => B) (fun j => (hi _).integral_prod_right.aestronglyMeasurable) (integrable_const B)
    (fun j => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)).congr fun j => (integral_prod_symm _ (hi _)).symm
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun ψ => hB _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  · exact tendsto_cylinder hns hloc S (hF.comp (hc ω)) (fun ψ => hB _) fun ψ ψ' h => congrArg F (hS ω ψ ψ' h)

/-- The weight of the complement of a large finite set is small. -/
private theorem exists_small_tail (hε : 0 ≤ ε) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ S : Finset Site, (∑' y, if y ∈ S then 0 else ENNReal.ofReal (dynamicsWeight ε y)) ≤ δ := by
  classical
  have h := ENNReal.tendsto_tsum_compl_atTop_zero (DynWeight.summable_dynamicsWeight hε).tsum_ofReal_lt_top.ne
  obtain ⟨S, hS⟩ := (h.eventually_le_const hδ).exists
  refine ⟨S, le_trans (le_of_eq ?_) hS⟩
  refine ((tsum_subtype {y : Site | y ∉ S} fun y => ENNReal.ofReal (dynamicsWeight ε y)).trans (tsum_congr fun y => ?_)).symm
  by_cases hy : y ∈ S <;> simp [indicator, hy]

/-- **The laws of the dynamics on the tori converge** to that of the solution on `ℤ³` with the limits of the masses and of the initial laws. -/
theorem tendsto_laws (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lams : ℕ → ℝ} {ns : ℕ → ℕ+} {lam : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ]
    (hlam : Tendsto lams atTop (𝓝 lam)) (hns : Tendsto ns atTop atTop) (hloc : ConvergesLocally (fun j => torusFieldLaw (ns j) ε g (lams j) ⊤ 0) atTop μ) (hW : IsSiteNoise W P₀)
    {M : ℝ≥0} (hμ : ∀ x, ∫⁻ ψ, ‖ψ x‖ₑ ∂μ ≤ M) {Qs : ℕ → ProbabilityMeasure C(ℝ≥0, Field)} (hQs : ∀ j, IsTorusDynamicsLaw ε g (lams j) (ns j) (Qs j))
    (hinit : ∀ j, (Qs j : Measure C(ℝ≥0, Field)).map (fun u => u 0) = (torusLaw (ns j) ε g (lams j) 0 0).map (periodicField (ns j)))
    (hQM : ∀ j t x, ∫⁻ u, ‖u t x‖ₑ ∂(Qs j : Measure C(ℝ≥0, Field)) ≤ M) {Z : Field × Ω₀ → C(ℝ≥0, Field)} (hZ : AEMeasurable Z (μ.prod P₀))
    (hZs : ∀ᵐ z ∂μ.prod P₀, Solves ε lam g.toReal (z.1, noisePath W z.2) (Z z)) {Q : ProbabilityMeasure C(ℝ≥0, Field)}
    (hQ : (Q : Measure C(ℝ≥0, Field)) = (μ.prod P₀).map Z) : Tendsto Qs atTop (𝓝 Q) := by
  have hg : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have he0 : Measurable fun u : C(ℝ≥0, Field) => u 0 := ContinuousMap.measurable_eval 0
  set ν : ℕ → Measure Field := fun j => (torusLaw (ns j) ε g (lams j) 0 0).map (periodicField (ns j))
  have hν : ∀ j, ν j = (Qs j : Measure C(ℝ≥0, Field)).map fun u => u 0 := fun j => (hinit j).symm
  have hνP : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    rw [hν j]
    exact (Measure.isProbabilityMeasure_map_iff he0.aemeasurable).2 inferInstance
  have hνM : ∀ j x, ∫⁻ ψ, ‖ψ x‖ₑ ∂ν j ≤ M := fun j x => by
    rw [hν j, lintegral_map (measurable_pi_apply x).enorm he0]
    exact hQM j 0 x
  -- the dynamics on the tori on the product space
  have hTor : ∀ j, ∃ Y : Field × Ω₀ → C(ℝ≥0, Field), AEMeasurable Y ((ν j).prod P₀) ∧
      ∀ᵐ z ∂(ν j).prod P₀, Solves ε (lams j) g.toReal (z.1, noisePath (periodicNoise (ns j) W) z.2) (Y z) := fun j => by
    refine exists_randomPath hε hg (lams j) (aemeasurable_data (ν j) (aemeasurable_periodicNoise (ns j) hW)) ?_
    have h1 := Measure.quasiMeasurePreserving_fst (ν := P₀) |>.ae (ae_isWeightedField hε (hνM j))
    have h2 := Measure.quasiMeasurePreserving_snd (μ := ν j) |>.ae (ae_isWeightedDriver_periodicNoise hε.1 (ns j) hW)
    filter_upwards [h1, h2] with z h3 h4 using ⟨h3, h4⟩
  choose Y hY hYs using hTor
  have hYQ : ∀ j, (Qs j : Measure C(ℝ≥0, Field)) = ((ν j).prod P₀).map (Y j) := fun j => eq_map_of_torus hε (ns j) (lams j) hW (hQs j) (hY j) (hYs j)
  have hYM : ∀ j t x, ∫⁻ z, ‖Y j z t x‖ₑ ∂(ν j).prod P₀ ≤ M := fun j t x => by
    have hm : Measurable fun u : C(ℝ≥0, Field) => ‖u t x‖ₑ := ((measurable_pi_apply x).comp (ContinuousMap.measurable_eval t)).enorm
    rw [← lintegral_map' hm.aemeasurable (hY j), ← hYQ j]
    exact hQM j t x
  refine tendsto_of_uniform fun F hFu ⟨B, hB⟩ => ?_
  have hF := hFu.continuous
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e1 : ∀ j, ∫ u, F u ∂(Qs j : Measure C(ℝ≥0, Field)) = ∫ z, F (Y j z) ∂(ν j).prod P₀ := fun j => by
    rw [hYQ j, integral_map (hY j) hF.measurable.aestronglyMeasurable]
  have e2 : ∫ u, F u ∂(Q : Measure C(ℝ≥0, Field)) = ∫ z, F (Z z) ∂μ.prod P₀ := by rw [hQ, integral_map hZ hF.measurable.aestronglyMeasurable]
  simp only [e1, e2]
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨T, s, d, hd, hmod⟩ := exists_modulus hFu (show 0 < e / 8 by positivity)
  obtain ⟨C, hC⟩ := exists_cut_bound hε hg lam M T
  -- the choice of the finite set
  have hpos := fun x => DynWeight.dynamicsWeight_pos ε x
  set A : ℝ≥0∞ := ∑ x ∈ s, (C : ℝ≥0∞) / ENNReal.ofReal (dynamicsWeight ε x * d) with hA
  have hAt : A ≠ ⊤ := (ENNReal.sum_lt_top.2 fun x _ => ENNReal.div_lt_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.2 (mul_pos (hpos x) hd)).ne').ne
  set b : ℝ := e / (16 * (B + 1)) with hb
  have hb0 : 0 < b := by positivity
  have hbB : 2 * B * b ≤ e / 8 := by
    rw [hb, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [he, hB0]
  set δ : ℝ := b / (2 * (A.toReal + 1)) with hδ
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hδ0 : 0 < δ := by positivity
  have hAδ : A * (ENNReal.ofReal δ + ENNReal.ofReal δ) ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_mul hA0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : δ + δ = b / (A.toReal + 1) := by
      rw [hδ]
      field_simp
      ring
    rw [h1, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hb0, hA0]
  obtain ⟨S, hS⟩ := exists_small_tail hε.1 (ENNReal.ofReal_pos.2 hδ0)
  obtain ⟨Y', hc, hdep, hY'⟩ := exists_cutMap hε hg lam hW S
  have hsum : ∀ {p : Site → ℝ≥0∞} {r : ℝ≥0∞}, r ≤ ENNReal.ofReal δ →
      (∀ x, p x ≤ C * ((∑' y, if y ∈ S then 0 else ENNReal.ofReal (dynamicsWeight ε y)) + r) / ENNReal.ofReal (dynamicsWeight ε x * d)) → ∑ x ∈ s, p x ≤ ENNReal.ofReal b := by
    intro p r hr hp
    refine le_trans ?_ hAδ
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => (hp x).trans ?_
    rw [ENNReal.mul_div_right_comm]
    gcongr
  -- the solution on `ℤ³`
  have h1 : |(∫ z, F (Z z) ∂μ.prod P₀) - ∫ z, F (Y' z) ∂μ.prod P₀| ≤ e / 8 + 2 * B * b := by
    refine abs_integral_sub_le hZ (hY' μ).1 hF hB (by positivity) hmod hb0.le (hsum (r := ENNReal.ofReal |lam - lam|) (by simp) fun x => ?_)
    exact hC S Ω₀ P₀ μ W lam Z Y' hW.brownian hZ hZs (hY' μ).2 hμ (.inl rfl) x d hd
  -- the dynamics on the tori
  have h2 : ∀ᶠ j in atTop, |(∫ z, F (Y j z) ∂(ν j).prod P₀) - ∫ z, F (Y' z) ∂(ν j).prod P₀| ≤ e / 8 + 2 * B * b := by
    have hlam' : ∀ᶠ j in atTop, |lam - lams j| < δ := by
      filter_upwards [Metric.tendsto_nhds.1 hlam δ hδ0] with j hj
      rwa [abs_sub_comm, ← Real.dist_eq]
    filter_upwards [hlam', eventually_inTorusCube hns S] with j hj hcube
    refine abs_integral_sub_le (hY j) (hY' (ν j)).1 hF hB (by positivity) hmod hb0.le (hsum (r := ENNReal.ofReal |lam - lams j|) (ENNReal.ofReal_le_ofReal hj.le) fun x => ?_)
    refine hC S Ω₀ P₀ (ν j) (periodicNoise (ns j) W) (lams j) (Y j) Y' (fun x => hW.brownian _) (hY j) (hYs j) ?_ (hνM j) (.inr (hYM j)) x d hd
    filter_upwards [(hY' (ν j)).2] with z hz
    have hcut : cutData S (z.1, noisePath (periodicNoise (ns j) W) z.2) = cutData S (z.1, noisePath W z.2) := by
      refine Prod.ext rfl (funext fun x => funext fun t => ?_)
      by_cases hx : x ∈ S
      · have h3 : torusRep (torusProj (ns j) x) = x := hcube x hx
        simp only [cutData, noisePath, periodicNoise, hx, ite_true, h3]
      · simp only [cutData, hx, ite_false]
    rwa [hcut]
  have h3 := Metric.tendsto_nhds.1 (tendsto_cutMap (Z := Y') hns hloc hνP hc hdep (fun ν _ => (hY' ν).1) hF hB) (e / 4) (by positivity)
  filter_upwards [h2, h3] with j h4 h5
  rw [Real.dist_eq] at h5 ⊢
  rw [abs_le] at h1 h4
  rw [abs_lt] at h5 ⊢
  constructor <;> linarith only [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2, hbB, he]

end Phi44Eps.Proofs.TorusLimit
