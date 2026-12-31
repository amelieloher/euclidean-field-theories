module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Measurable
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Path
import Phi44Eps.Proofs.S15.Langevin.Flow
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The solution as a random path

For random data `p = (φ₀, w)` whose samples are in the weighted classes, the solution of the equation on `ℤ³` is a random element of `C([0,∞), ℝ^{ℤ³})` (`exists_randomPath`), and its
law depends only on the law of the data (`map_eq_of_data`). This replaces the theorem of Yamada and Watanabe in Step 3 of the proof of Proposition 15.6
(`paper/phi44eps.tex`, line 5711). If the data are cut off to a finite set of sites, then the path is a continuous function of the initial field (`exists_cutFlow`).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

variable {ε m g : ℝ}

/-- The path `u` starts at `p.1` and solves the equation with the noise `p.2`, and these data are in the weighted classes. -/
structure Solves (ε m g : ℝ) (p : Field × (Site → ℝ≥0 → ℝ)) (u : ℝ≥0 → Field) : Prop where
  initial : IsWeightedField ε p.1
  driver : IsWeightedDriver ε p.2
  zero : u 0 = p.1
  path : IsLangevinPath (latticeInteraction ε) m g p.2 u

theorem Solves.unique (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) {p : Field × (Site → ℝ≥0 → ℝ)} {u u' : ℝ≥0 → Field} (h : Solves ε m g p u) (h' : Solves ε m g p u') : u = u' :=
  LatticeLangevin.langevinPath_unique hε hg h.path h'.path (h.zero.trans h'.zero.symm)

/-- The path of a solution as an element of `C([0,∞), ℝ^{ℤ³})`. -/
theorem Solves.continuous {p : Field × (Site → ℝ≥0 → ℝ)} {u : ℝ≥0 → Field} (h : Solves ε m g p u) : Continuous u :=
  continuous_pi h.path.continuous

/-- Laws on the space of paths are determined by the values of the paths. -/
private theorem ext_of_coe {Q Q' : Measure C(ℝ≥0, Field)} (h : Q.map (fun u (t : ℝ≥0) => u t) = Q'.map fun u (t : ℝ≥0) => u t) : Q = Q' := by
  have hc : Measurable fun (u : C(ℝ≥0, Field)) (t : ℝ≥0) => u t := Measurable.of_eval ContinuousMap.measurable_eval
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet[MeasurableSpace.comap (fun (u : C(ℝ≥0, Field)) (t : ℝ≥0) => u t) MeasurableSpace.pi] A := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval] at hA
    have he : MeasurableSpace.comap (fun (u : C(ℝ≥0, Field)) (t : ℝ≥0) => u t) MeasurableSpace.pi =
        ⨆ t : ℝ≥0, MeasurableSpace.comap (fun u : C(ℝ≥0, Field) => u t) MeasurableSpace.pi := by
      conv_lhs => rw [MeasurableSpace.pi.eq_def, MeasurableSpace.comap_iSup]
      exact iSup_congr fun t => MeasurableSpace.comap_comp
    rw [he]
    exact hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply hc hB, h, Measure.map_apply hc hB]

/-- **The solution for random data is a random path.** -/
theorem exists_randomPath (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) (m : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → Field × (Site → ℝ≥0 → ℝ)}
    (hp : AEMeasurable p P) (hw : ∀ᵐ ω ∂P, IsWeightedField ε (p ω).1 ∧ IsWeightedDriver ε (p ω).2) :
    ∃ Z : Ω → C(ℝ≥0, Field), AEMeasurable Z P ∧ ∀ᵐ ω ∂P, Solves ε m g (p ω) (Z ω) := by
  classical
  obtain ⟨Φ, hΦ, hsol⟩ := latticeLangevinWellPosedMeasurable ε hε m g hg
  have hS : ∀ {q}, IsWeightedField ε q.1 ∧ IsWeightedDriver ε q.2 → Solves ε m g q (Φ q) := fun {q} h =>
    ⟨h.1, h.2, (hsol q.1 q.2 h.1 h.2).1, (hsol q.1 q.2 h.1 h.2).2⟩
  let Z : Ω → C(ℝ≥0, Field) := fun ω => if h : IsWeightedField ε (p ω).1 ∧ IsWeightedDriver ε (p ω).2 then ⟨Φ (p ω), (hS h).continuous⟩ else 0
  have hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = Φ (p ω) t := by
    filter_upwards [hw] with ω hω t
    simp only [Z, hω, and_self, ↓reduceDIte, ContinuousMap.coe_mk]
  refine ⟨Z, NullMeasurable.aemeasurable ((ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P)).2 fun t => ?_), ?_⟩
  · exact (((hΦ t).comp_aemeasurable hp).congr (by filter_upwards [hZ] with ω hω using (hω t).symm)).nullMeasurable
  · filter_upwards [hw, hZ] with ω h1 h2
    rw [show (Z ω : ℝ≥0 → Field) = Φ (p ω) from funext h2]
    exact hS h1

/-- **The law of the solution depends only on the law of the data.** -/
theorem map_eq_of_data (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {p : Ω → Field × (Site → ℝ≥0 → ℝ)} {p' : Ω' → Field × (Site → ℝ≥0 → ℝ)} (hp : AEMeasurable p P) (hp' : AEMeasurable p' P') (h : P.map p = P'.map p')
    {Z : Ω → C(ℝ≥0, Field)} {Z' : Ω' → C(ℝ≥0, Field)} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P') (hs : ∀ᵐ ω ∂P, Solves ε m g (p ω) (Z ω))
    (hs' : ∀ᵐ ω ∂P', Solves ε m g (p' ω) (Z' ω)) : P.map Z = P'.map Z' := by
  obtain ⟨Φ, hΦ, hsol⟩ := latticeLangevinWellPosedMeasurable ε hε m g hg
  have hΦm : Measurable Φ := Measurable.of_eval hΦ
  have hc : Measurable fun (u : C(ℝ≥0, Field)) (t : ℝ≥0) => u t := Measurable.of_eval ContinuousMap.measurable_eval
  have key : ∀ {q u}, Solves ε m g q u → u = Φ q := fun {q u} hq =>
    hq.unique hε hg ⟨hq.initial, hq.driver, (hsol q.1 q.2 hq.initial hq.driver).1, (hsol q.1 q.2 hq.initial hq.driver).2⟩
  refine ext_of_coe ?_
  rw [AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hZ, AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hZ',
    Measure.map_congr (g := Φ ∘ p) (by filter_upwards [hs] with ω hω using key hω),
    Measure.map_congr (g := Φ ∘ p') (by filter_upwards [hs'] with ω hω using key hω),
    ← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hp, ← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hp', h]

/-! ### Data in a finite set of sites -/

/-- The data in the set `Q`, and zero outside. -/
@[expose] noncomputable def cutData (Q : Finset Site) (p : Field × (Site → ℝ≥0 → ℝ)) : Field × (Site → ℝ≥0 → ℝ) :=
  (fun x => if x ∈ Q then p.1 x else 0, fun x t => if x ∈ Q then p.2 x t else 0)

theorem measurable_cutData (Q : Finset Site) : Measurable (cutData Q) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_) (Measurable.of_eval fun x => Measurable.of_eval fun t => ?_)
  · by_cases hx : x ∈ Q
    · simp only [hx, ite_true]
      exact (measurable_pi_apply x).comp measurable_fst
    · simp only [hx, ite_false]
      exact measurable_const
  · by_cases hx : x ∈ Q
    · simp only [hx, ite_true]
      exact (measurable_pi_apply t).comp ((measurable_pi_apply x).comp measurable_snd)
    · simp only [hx, ite_false]
      exact measurable_const

private theorem isWeightedField_cut (ε : ℝ) (Q : Finset Site) (p : Field × (Site → ℝ≥0 → ℝ)) : IsWeightedField ε (cutData Q p).1 :=
  summable_of_ne_finset_zero (s := Q) fun x hx => by simp [cutData, hx]

private theorem isWeightedDriver_cut {w : Site → ℝ≥0 → ℝ} (Q : Finset Site) (φ : Field) (h0 : ∀ x, w x 0 = 0) (hc : ∀ x, Continuous (w x)) :
    IsWeightedDriver ε (cutData Q (φ, w)).2 := by
  refine ⟨fun x => by simp [cutData, h0], fun x => ?_, fun T => summable_of_ne_finset_zero (s := Q) fun x hx => by simp [cutData, hx]⟩
  by_cases hx : x ∈ Q
  · simpa only [cutData, hx, ite_true] using hc x
  · simpa only [cutData, hx, ite_false] using continuous_const

/-- **The solution for the data in a finite set of sites is a continuous function of the initial field**, and it depends only on the initial field in this set. -/
theorem exists_cutFlow (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : 0 ≤ g) (m : ℝ) (Q : Finset Site) {w : Site → ℝ≥0 → ℝ} (h0 : ∀ x, w x 0 = 0) (hc : ∀ x, Continuous (w x)) :
    ∃ S : Field → C(ℝ≥0, Field), Continuous S ∧ (∀ φ, Solves ε m g (cutData Q (φ, w)) (S φ)) ∧ ∀ φ φ' : Field, (∀ x ∈ Q, φ x = φ' x) → S φ = S φ' := by
  have hex : ∀ φ, ∃ u : ℝ≥0 → Field, Solves ε m g (cutData Q (φ, w)) u := fun φ => by
    have h1 := isWeightedField_cut ε Q (φ, w)
    have h2 := isWeightedDriver_cut (ε := ε) Q φ h0 hc
    obtain ⟨u, ⟨hu0, hu⟩, -⟩ := latticeLangevinWellPosedPath ε hε m g hg _ _ h1 h2
    exact ⟨u, h1, h2, hu0, hu⟩
  choose u hu using hex
  obtain ⟨K, -, hK⟩ := exists_compare hε m
  have hpos := fun x => DynWeight.dynamicsWeight_pos ε x
  have hjoint : Continuous fun p : Field × ℝ≥0 => u p.1 p.2 := by
    refine continuous_pi fun x => continuous_iff_continuousAt.2 fun ⟨φ, t⟩ => ?_
    have h1 : Tendsto (fun p : Field × ℝ≥0 => u φ p.2 x) (𝓝 (φ, t)) (𝓝 (u φ t x)) := (((hu φ).path.continuous x).comp continuous_snd).tendsto (φ, t)
    set b : Field → ℝ := fun ψ => 2 * (∑ y ∈ Q, dynamicsWeight ε y * |ψ y - φ y|) * Real.exp ((2 * K + 1) * (t + 1 : ℝ≥0)) with hb
    have hbc : Continuous b := by fun_prop
    have h2 : Tendsto (fun p : Field × ℝ≥0 => (dynamicsWeight ε x)⁻¹ * b p.1) (𝓝 (φ, t)) (𝓝 0) := by
      have h3 := ((hbc.comp continuous_fst).const_mul (dynamicsWeight ε x)⁻¹ : Continuous fun p : Field × ℝ≥0 => (dynamicsWeight ε x)⁻¹ * b p.1).tendsto (φ, t)
      have hb0 : b φ = 0 := by simp only [hb, sub_self, abs_zero, mul_zero, Finset.sum_const_zero, zero_mul]
      rwa [Function.comp_apply, hb0, mul_zero] at h3
    have h4 : Tendsto (fun p : Field × ℝ≥0 => u p.1 p.2 x - u φ p.2 x) (𝓝 (φ, t)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      have hn : ∀ᶠ p : Field × ℝ≥0 in 𝓝 (φ, t), p.2 < t + 1 := continuous_snd.continuousAt.eventually (Iio_mem_nhds (lt_add_one t))
      filter_upwards [hn] with p hp
      have hs : ∀ y ∉ Q, dynamicsWeight ε y * |(cutData Q (p.1, w)).1 y - (cutData Q (φ, w)).1 y| = 0 := fun y hy => by simp [cutData, hy]
      have h5 := hK g m _ _ (u p.1) (u φ) hg ((hu p.1).zero ▸ (hu p.1).initial) (hu p.1).driver (hu p.1).path ((hu φ).zero ▸ (hu φ).initial) (hu φ).driver (hu φ).path
        (t + 1) (fun _ => 0) (fun y => |(cutData Q (p.1, w)).1 y - (cutData Q (φ, w)).1 y|) (fun y s _ => by simp [cutData])
        (fun y => by rw [(hu p.1).zero, (hu φ).zero]; simp) (summable_of_ne_finset_zero (s := Q) hs) p.2 hp.le x
      rw [tsum_eq_sum (s := Q) hs] at h5
      rw [le_inv_mul_iff₀ (hpos x), Real.norm_eq_abs]
      refine h5.trans_eq ?_
      simp only [hb]
      congr 2
      exact Finset.sum_congr rfl fun y hy => by simp [cutData, hy]
    have h6 := h4.add h1
    rw [zero_add] at h6
    exact h6.congr fun p => sub_add_cancel _ _
  refine ⟨ContinuousMap.curry ⟨fun p : Field × ℝ≥0 => u p.1 p.2, hjoint⟩, (ContinuousMap.curry _).continuous, hu, fun φ φ' h => ?_⟩
  have he : cutData Q (φ, w) = cutData Q (φ', w) := by
    refine Prod.ext (funext fun x => ?_) rfl
    by_cases hx : x ∈ Q <;> simp [cutData, hx, h]
  exact ContinuousMap.ext fun t => congrFun ((hu φ).unique hε hg (he ▸ hu φ')) t

end Phi44Eps.Proofs.TorusLimit
