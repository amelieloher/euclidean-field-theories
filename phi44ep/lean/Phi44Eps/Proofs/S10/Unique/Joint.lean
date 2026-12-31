module

public import Phi44Eps.Proofs.S10.Unique.Late
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Lebowitz.LinearForms
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# Joint laws of finitely many averages, and the derivatives of `W`

Paper `paper/phi44eps.tex`, line 3360: "We may apply (e.fix.unique) to all linear combinations of finitely many test functions `q_i`. So the joint laws of the variables `⟨q_i^{N_k},φ⟩` converge, with all moments and exponential moments, and all
derivatives of `W_{N_k}` at sources in `C_c(ℝ³)` converge."

The Laplace transform of the joint law under `E_{R,h^R}` at `t` is `exp(W_R(h + ∑ t_i q_i) - W_R(h))` (`laplace_joint`). To see that the limits of two families are equal, both are joined to one family (`IsGood.sum`).
`exists_limit_deriv` uses the convergence theorem for Laplace transforms; `tendsto_deriv` identifies the limit with `fixedWDeriv`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- Two families that converge to the fixed point, joined to one family. -/
theorem IsGood.sum {κ κ' : Type*} {l : Filter κ} {l' : Filter κ'} {g : κ → ℝ≥0∞} {lam N : κ → ℝ} {g' : κ' → ℝ≥0∞} {lam' N' : κ' → ℝ}
    (H : IsGood ε l g lam N) (H' : IsGood ε l' g' lam' N') :
    IsGood ε (l.map Sum.inl ⊔ l'.map Sum.inr) (Sum.elim g g') (Sum.elim lam lam') (Sum.elim N N') where
  law := eventually_sup.2 ⟨eventually_map.2 H.law, eventually_map.2 H'.law⟩
  length := tendsto_sup.2 ⟨tendsto_map'_iff.2 H.length, tendsto_map'_iff.2 H'.length⟩
  functional q hq := tendsto_sup.2 ⟨tendsto_map'_iff.2 (H.functional q hq), tendsto_map'_iff.2 (H'.functional q hq)⟩
  mass := tendsto_sup.2 ⟨tendsto_map'_iff.2 H.mass, tendsto_map'_iff.2 H'.mass⟩
  coupling := tendsto_sup.2 ⟨tendsto_map'_iff.2 H.coupling, tendsto_map'_iff.2 H'.coupling⟩
  moment n k hn := by
    obtain ⟨C, hC⟩ := H.moment n k hn
    obtain ⟨C', hC'⟩ := H'.moment n k hn
    refine ⟨max C C', eventually_sup.2 ⟨eventually_map.2 (hC.mono fun j hj => ?_), eventually_map.2 (hC'.mono fun j hj => ?_)⟩⟩
    · exact hj.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact hj.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- If a quantity converges along every such family, its limits along two families are equal. -/
theorem IsGood.tendsto_of_exists {E : Type*} [TopologicalSpace E] [T2Space E] (F : ℝ≥0∞ → ℝ → ℝ → E)
    (h : ∀ {κ : Type} {l : Filter κ} [l.NeBot] {g : κ → ℝ≥0∞} {lam N : κ → ℝ}, IsGood ε l g lam N → ∃ x, Tendsto (fun k => F (g k) (lam k) (N k)) l (𝓝 x))
    {κ κ' : Type} {l : Filter κ} {l' : Filter κ'} [l'.NeBot] {g : κ → ℝ≥0∞} {lam N : κ → ℝ} {g' : κ' → ℝ≥0∞} {lam' N' : κ' → ℝ}
    (H : IsGood ε l g lam N) (H' : IsGood ε l' g' lam' N') {x : E} (hx : Tendsto (fun k => F (g' k) (lam' k) (N' k)) l' (𝓝 x)) :
    Tendsto (fun k => F (g k) (lam k) (N k)) l (𝓝 x) := by
  have hne : (l.map Sum.inl ⊔ l'.map Sum.inr : Filter (κ ⊕ κ')).NeBot := NeBot.mono (l'.map_neBot) le_sup_right
  obtain ⟨y, hy⟩ := h (H.sum H')
  obtain ⟨h1, h2⟩ := tendsto_sup.1 hy
  obtain rfl : y = x := tendsto_nhds_unique (tendsto_map'_iff.1 h2) hx
  exact tendsto_map'_iff.1 h1

theorem fieldPairing_add {f f' : Field} (hf : f.support.Finite) (hf' : f'.support.Finite) (φ : Field) :
    fieldPairing (f + f') φ = fieldPairing f φ + fieldPairing f' φ := by
  simp only [fieldPairing, Pi.add_apply, add_mul]
  refine Summable.tsum_add (summable_of_hasFiniteSupport (hf.subset fun x hx hx' => hx (by simp only [hx', zero_mul]))) ?_
  exact summable_of_hasFiniteSupport (hf'.subset fun x hx hx' => hx (by simp only [hx', zero_mul]))

/-- `E_{R,p^R}[e^{⟨v^R,φ⟩}] = e^{W_R(p+v) - W_R(p)}`. -/
theorem integral_exp_eq (H : IsLaw ε g lam R) {p v : Space → ℝ} (hp : IsCc p) (hv : IsCc v) :
    ∫ φ, Real.exp (fieldPairing (unitSource ε R v) φ) ∂cutLaw ε g lam R (unitSource ε R p) = Real.exp (runningW ε g lam R (p + v) - runningW ε g lam R p) := by
  have hZ {w : Space → ℝ} (hw : IsCc w) : 0 < ∫ φ, Real.exp (fieldPairing (unitSource ε R w) φ) ∂cutLaw ε g lam R 0 := by
    have hprob0 : IsProbabilityMeasure (cutLaw ε g lam R 0) := H.exists_zero.2.1
    refine integral_exp_pos ?_
    simpa only [unitSource_zero, one_mul] using integrable_exp_mul H isCc_zero hw 1
  have hp0 := cutLaw_add H isCc_zero hp
  rw [unitSource_zero, zero_add] at hp0
  rw [runningW, runningW, Real.exp_sub, Real.exp_log (hZ ⟨hp.1.add hv.1, hp.2.add hv.2⟩), Real.exp_log (hZ hp), hp0, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  beta_reduce
  have e : unitSource ε R (p + v) = unitSource ε R p + unitSource ε R v := by
    funext x
    simp only [unitSource, Pi.add_apply]
    ring
  rw [e, fieldPairing_add (Transfer.finite_unitSource H.pos hp.2) (Transfer.finite_unitSource H.pos hv.2), Real.exp_add, smul_eq_mul]
  ring

section Joint

variable {ι : Type} [Fintype ι]

/-- The variables `⟨q_i^R,φ⟩`. -/
private noncomputable def averages (ε R : ℝ) (q : ι → Space → ℝ) (φ : Field) : ι → ℝ := fun i => fieldPairing (unitSource ε R (q i)) φ

omit [Fintype ι] in
private theorem measurable_averages (H : IsLaw ε g lam R) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) : Measurable (averages ε R q) :=
  Measurable.of_eval fun i => by
    simp only [averages, LogZ.fieldPairing_eq_support (Transfer.finite_unitSource (ε := ε) H.pos (hq i).2)]
    exact (GrowingSource.isLocal_linearSum _ _).continuous.measurable

/-- The joint law has exponential moments. (The proof is that of `ScalingLimit.joint_expMoments`.) -/
private theorem expMoments_joint (H : IsLaw ε g lam R) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) {μ : Measure Field} (hμ : HasExpMoments μ) :
    HasExpMoments (μ.map (averages ε R q)) := by
  classical
  have hV := measurable_averages H hq
  refine ⟨(Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 hμ.1, fun s C => ?_⟩
  have hc : Continuous fun y : ι → ℝ => Real.exp (C * ∑ i ∈ s, |y i|) := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable hV.aemeasurable).2 ?_
  have hf (i : ι) := Transfer.finite_unitSource (ε := ε) H.pos (hq i).2
  let S := univ.biUnion fun i => (hf i).toFinset
  let B (i : ι) := ∑ x ∈ S, |unitSource ε R (q i) x|
  have bound (φ : Field) (i : ι) : |averages ε R q φ i| ≤ B i * ∑ x ∈ S, |φ x| := by
    have e : averages ε R q φ i = ∑ x ∈ S, unitSource ε R (q i) x * φ x := tsum_eq_sum fun x hx => by
      by_contra hne
      exact hx (mem_biUnion.2 ⟨i, mem_univ i, (hf i).mem_toFinset.2 fun h => hne (by rw [h, zero_mul])⟩)
    rw [e, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (single_le_sum (fun z _ => abs_nonneg (unitSource ε R (q i) z)) hx) (abs_nonneg _)
  refine (hμ.2 S (|C| * ∑ i ∈ s, B i)).mono' (hc.measurable.comp hV).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  calc C * ∑ i ∈ s, |averages ε R q φ i| ≤ |C| * ∑ i ∈ s, |averages ε R q φ i| := mul_le_mul_of_nonneg_right (le_abs_self _) (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ |C| * ∑ i ∈ s, (B i * ∑ x ∈ S, |φ x|) := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bound φ i) (abs_nonneg _)
    _ = (|C| * ∑ i ∈ s, B i) * ∑ x ∈ S, |φ x| := by rw [← sum_mul, mul_assoc]

omit [Fintype ι] in
private theorem isCc_sum {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) (t : ι → ℝ) (s : Finset ι) : IsCc (∑ i ∈ s, t i • q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCc_zero
  | insert i s hi ih =>
    rw [sum_insert hi, add_comm]
    exact IsCc.add_smul ih (hq i) (t i)

omit [Fintype ι] in
private theorem pairing_sum (H : IsLaw ε g lam R) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) (t : ι → ℝ) (φ : Field) (s : Finset ι) :
    fieldPairing (unitSource ε R (∑ i ∈ s, t i • q i)) φ = ∑ i ∈ s, t i * averages ε R q φ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitSource_zero, fieldPairing]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih, add_comm, unitSource_add_smul,
      fieldPairing_add (Transfer.finite_unitSource H.pos (isCc_sum hq t s).2) ((Transfer.finite_unitSource H.pos (hq i).2).subset (Function.support_const_smul_subset _ _)),
      fieldPairing_smul, averages, add_comm]

/-- The Laplace transform of the joint law. -/
private theorem laplace_joint (H : IsLaw ε g lam R) {h : Space → ℝ} (hh : IsCc h) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) (t : ι → ℝ) :
    ∫ y, Real.exp (∑ i, t i * y i) ∂(cutLaw ε g lam R (unitSource ε R h)).map (averages ε R q) =
      Real.exp (runningW ε g lam R (h + ∑ i, t i • q i) - runningW ε g lam R h) := by
  rw [integral_map (measurable_averages H hq).aemeasurable (by fun_prop : Continuous fun y : ι → ℝ => Real.exp (∑ i, t i * y i)).aestronglyMeasurable,
    ← integral_exp_eq H hh (isCc_sum hq t univ)]
  simp only [pairing_sum H hq]

variable [DecidableEq ι]

/-- A derivative of `W_R` is a joint cumulant of the joint law. -/
private theorem deriv_eq (H : IsLaw ε g lam R) (h : Space → ℝ) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) :
    runningWDeriv ε g lam R h q = jointCumulant ((cutLaw ε g lam R (unitSource ε R h)).map (averages ε R q)) fun i y => y i := by
  have e (Q : Finset ι) : ∫ y, ∏ i ∈ Q, y i ∂(cutLaw ε g lam R (unitSource ε R h)).map (averages ε R q) =
      ∫ φ, ∏ i ∈ Q, fieldPairing (unitSource ε R (q i)) φ ∂cutLaw ε g lam R (unitSource ε R h) :=
    integral_map (measurable_averages H hq).aemeasurable (by fun_prop : Continuous fun y : ι → ℝ => ∏ i ∈ Q, y i).aestronglyMeasurable
  simp only [runningWDeriv, logZDeriv, jointCumulant, e]

/-- The derivatives converge along every family. -/
private theorem exists_limit_deriv {h : Space → ℝ} (hh : IsCc h) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) {κ : Type} {l : Filter κ} [l.NeBot]
    {g : κ → ℝ≥0∞} {lam N : κ → ℝ} (H : IsGood ε l g lam N) : ∃ x, Tendsto (fun k => runningWDeriv ε (g k) (lam k) (N k) h q) l (𝓝 x) := by
  obtain ⟨ν, -, hν, -⟩ := convergenceFromLaplace ι κ l (fun k => (cutLaw ε (g k) (lam k) (N k) (unitSource ε (N k) h)).map (averages ε (N k) q))
    (H.law.mono fun k hk => expMoments_joint hk hq (hk.exists_law hh).2) fun t => by
      have hs : IsCc (h + ∑ i, t i • q i) := ⟨hh.1.add (isCc_sum hq t univ).1, hh.2.add (isCc_sum hq t univ).2⟩
      refine ⟨Real.exp (fixedW ε (h + ∑ i, t i • q i) - fixedW ε h), Tendsto.congr' (H.law.mono fun k hk => (laplace_joint hk hh hq t).symm) ?_⟩
      exact (Real.continuous_exp.tendsto _).comp ((H.functional _ hs).sub (H.functional h hh))
  refine ⟨jointCumulant ν fun i y => y i, Tendsto.congr' (H.law.mono fun k hk => (deriv_eq hk h hq).symm) ?_⟩
  unfold jointCumulant
  exact tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun Q _ => (hν (fun y => ∏ i ∈ Q, y i) (by fun_prop) (Lebowitz.expBounded_prod Q fun i => i)).2.2).const_mul _

/-- **The derivatives converge to those of the fixed point** (line 3360), if the critical law with `g = 1` is one of the families. -/
theorem IsGood.tendsto_deriv {κ : Type} {l : Filter κ} {g : κ → ℝ≥0∞} {lam N : κ → ℝ} (H : IsGood ε l g lam N)
    (H₁ : IsGood ε (atTop : Filter ℝ) (fun _ => 1) (fun _ => criticalMass ε 1) fun R => R) {h : Space → ℝ} (hh : IsCc h) {q : ι → Space → ℝ} (hq : ∀ i, IsCc (q i)) :
    Tendsto (fun k => runningWDeriv ε (g k) (lam k) (N k) h q) l (𝓝 (fixedWDeriv ε h q)) :=
  IsGood.tendsto_of_exists (fun g lam R => runningWDeriv ε g lam R h q) (fun H => exists_limit_deriv hh hq H) H H₁ (tendsto_nhds_limUnder (exists_limit_deriv hh hq H₁))

end Joint

end Phi44Eps.Proofs.FixedUnique
