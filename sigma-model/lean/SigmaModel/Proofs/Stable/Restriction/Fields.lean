module

public import SigmaModel.Statements.Stable.TwoField
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Restriction to two rotor fields

Proves `RotorRestrictFields.Stmt` (L6514–L6519), including specialization at zero
of the unused fields and the uniform bound on the closed bidisc.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology

namespace SigmaModel

namespace RotorRestrictFields

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private def field (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (zw : ℂ × ℂ) (ia : V × Fin (d + 1)) : ℂ :=
  if ia.1 ∈ A then zw.1 * (v ia : ℂ) else if ia.1 ∈ B then zw.2 * (v ia : ℂ) else 0

private theorem source_field (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (hAB : Disjoint A B) (zw : ℂ × ℂ) (q : Config V (d + 1)) :
    rotorSource (field A B v zw) q =
      zw.1 * rotorDirectionalSource A v q + zw.2 * rotorDirectionalSource B v q := by
  unfold rotorSource
  rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)), Finset.sum_union hAB]
  · congr 1
    · unfold rotorDirectionalSource
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [field, ite_eq_left hi]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro a _
        ring
    · unfold rotorDirectionalSource
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hnot : i ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hi
      simp only [field, ite_eq_right hnot, ite_eq_left hi]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro a _
        ring
  · intro i _ hi
    have hA : i ∉ A := fun ha => hi (Finset.mem_union_left B ha)
    have hB : i ∉ B := fun hb => hi (Finset.mem_union_right A hb)
    simp [field, hA, hB]

private theorem twoField_eq (h : RotorTransformNormalization.Stmt) (g : SpinGraph V)
    (A B : Finset V) (v : V × Fin (d + 1) → ℝ) (hAB : Disjoint A B) (zw : ℂ × ℂ) :
    g.normalizedTransform (field A B v zw) = g.twoField A B v zw.1 zw.2 := by
  rw [(h d V g (field A B v zw)).2]
  simp only [SpinGraph.twoField, source_field A B v hAB]

omit [Fintype V] [DecidableEq V] in
private theorem siteSource_norm (v : V × Fin (d + 1) → ℝ) (q : Config V (d + 1))
    (i : V) (hv : (∑ a : Fin (d + 1), v (i, a) ^ 2) < 1) :
    ‖Complex.I * (v (i, 0) : ℂ) * ((q i : Amb (d + 1)) 0 : ℂ) +
      ∑ a : Fin d, (v (i, a.succ) : ℂ) * ((q i : Amb (d + 1)) a.succ : ℂ)‖ ≤ 1 := by
  let s (a : Fin (d + 1)) : ℂ :=
    (if a = 0 then Complex.I else 1) * (v (i, a) : ℂ) * ((q i : Amb (d + 1)) a : ℂ)
  have hs : ∀ a, ‖s a‖ = |v (i, a)| * |(q i : Amb (d + 1)) a| := by
    intro a
    by_cases ha : a = 0 <;> simp [s, ha, Complex.norm_real]
  have hq : (∑ a : Fin (d + 1), (q i : Amb (d + 1)) a ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp (q i).property, one_pow]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |v (i, a)|) (fun a => |(q i : Amb (d + 1)) a|)
  simp only [sq_abs, hq, mul_one] at hCS
  have hsum : (∑ a : Fin (d + 1), ‖s a‖) ≤ 1 := by
    simp only [hs]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (hCS.trans (by simpa using hv.le))
  have hsplit := (Fin.sum_univ_succ s).symm
  simp only [s, eq_self, ite_true, Fin.succ_ne_zero, ite_false, one_mul] at hsplit
  rw [hsplit]
  exact (norm_sum_le _ s).trans hsum

omit [Fintype V] [DecidableEq V] in
private theorem directionalSource_norm (A : Finset V) (v : V × Fin (d + 1) → ℝ)
    (hv : RotorDirections A v) (q : Config V (d + 1)) :
    ‖rotorDirectionalSource A v q‖ ≤ (A.card : ℝ) := by
  unfold rotorDirectionalSource
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_le_sum fun i hi => siteSource_norm v q i (hv i hi).2.2)

private theorem twoField_nearOne (h : RotorTransformNormalization.Stmt) (g : SpinGraph V)
    (m : ℕ) (hm : 0 < m) (A B : Finset V) (hAB : Disjoint A B)
    (hA : A.card ≤ m) (hB : B.card ≤ m) (v : V × Fin (d + 1) → ℝ)
    (hv : RotorDirections (A ∪ B) v)
    (z w : ℂ) (hz : ‖z‖ ≤ rotorComparisonRadius m) (hw : ‖w‖ ≤ rotorComparisonRadius m) :
    ‖g.twoField A B v z w - 1‖ < 1 := by
  classical
  let _ := g.isProbabilityMeasure_law (Nat.zero_lt_succ d)
  let S (q : Config V (d + 1)) :=
    z * rotorDirectionalSource A v q + w * rotorDirectionalSource B v q
  have hint : Integrable (fun q => Complex.exp (S q)) (g.law (d + 1)) := by
    simpa only [S, source_field A B v hAB (z, w)] using (h d V g (field A B v (z, w))).1
  have hS (q : Config V (d + 1)) : ‖S q‖ ≤ 1 / 4 := by
    have ha := directionalSource_norm A v (fun i hi => hv i (Finset.mem_union_left B hi)) q
    have hb := directionalSource_norm B v (fun i hi => hv i (Finset.mem_union_right A hi)) q
    have hcardA : (A.card : ℝ) ≤ m := by exact_mod_cast hA
    have hcardB : (B.card : ℝ) ≤ m := by exact_mod_cast hB
    have hr : 0 ≤ rotorComparisonRadius m := (norm_nonneg z).trans hz
    calc
      ‖S q‖ ≤ ‖z‖ * ‖rotorDirectionalSource A v q‖ +
          ‖w‖ * ‖rotorDirectionalSource B v q‖ := by
        simpa only [S, norm_mul] using norm_add_le
          (z * rotorDirectionalSource A v q) (w * rotorDirectionalSource B v q)
      _ ≤ rotorComparisonRadius m * m + rotorComparisonRadius m * m := by
        gcongr
        · exact ha.trans hcardA
        · exact hb.trans hcardB
      _ = 1 / 4 := by
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        unfold rotorComparisonRadius
        field_simp
        ring
  have hbound (q : Config V (d + 1)) : ‖Complex.exp (S q) - 1‖ ≤ 1 / 2 := by
    refine (Complex.norm_exp_sub_one_le ((hS q).trans (by norm_num))).trans ?_
    linarith only [hS q]
  have hOne : (∫ _ : Config V (d + 1), (1 : ℂ) ∂(g.law (d + 1))) = 1 := by simp
  change ‖(∫ q, Complex.exp (S q) ∂(g.law (d + 1))) - 1‖ < 1
  rw [← hOne, ← integral_sub hint (integrable_const (1 : ℂ))]
  apply lt_of_le_of_lt _ (show (1 / 2 : ℝ) < 1 by norm_num)
  simpa using
    norm_integral_le_of_norm_le_const (μ := g.law (d + 1)) (Eventually.of_forall hbound)

omit [Fintype V] [DecidableEq V] in
private theorem continuous_directionalSource (A : Finset V) (v : V × Fin (d + 1) → ℝ) :
    Continuous (rotorDirectionalSource A v) := by
  unfold rotorDirectionalSource
  fun_prop

omit [Fintype V] [DecidableEq V] in
private def sourceMap (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (q : Config V (d + 1)) : ℂ × ℂ →L[ℂ] ℂ :=
  rotorDirectionalSource A v q • ContinuousLinearMap.fst ℂ ℂ ℂ +
    rotorDirectionalSource B v q • ContinuousLinearMap.snd ℂ ℂ ℂ

omit [Fintype V] [DecidableEq V] in
private theorem sourceMap_apply (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (q : Config V (d + 1)) (x : ℂ × ℂ) :
    sourceMap A B v q x = x.1 * rotorDirectionalSource A v q +
      x.2 * rotorDirectionalSource B v q := by
  change rotorDirectionalSource A v q * x.1 + rotorDirectionalSource B v q * x.2 = _
  rw [mul_comm _ x.1, mul_comm _ x.2]

private theorem differentiable_twoField (h : RotorTransformNormalization.Stmt) (g : SpinGraph V)
    (A B : Finset V) (hAB : Disjoint A B) (v : V × Fin (d + 1) → ℝ) :
    Differentiable ℂ (fun zw : ℂ × ℂ => g.twoField A B v zw.1 zw.2) := by
  let L := sourceMap A B v
  let F (x : ℂ × ℂ) (q : Config V (d + 1)) := Complex.exp (L q x)
  let D (x : ℂ × ℂ) (q : Config V (d + 1)) := F x q • L q
  have hL : Continuous L := by
    change Continuous (fun q => rotorDirectionalSource A v q • ContinuousLinearMap.fst ℂ ℂ ℂ +
      rotorDirectionalSource B v q • ContinuousLinearMap.snd ℂ ℂ ℂ)
    exact ((continuous_directionalSource A v).smul continuous_const).add
      ((continuous_directionalSource B v).smul continuous_const)
  have hF : Continuous (fun xq : (ℂ × ℂ) × Config V (d + 1) => F xq.1 xq.2) :=
    ((hL.comp continuous_snd).clm_apply continuous_fst).cexp
  have hD : Continuous (fun xq : (ℂ × ℂ) × Config V (d + 1) => D xq.1 xq.2) :=
    hF.smul (hL.comp continuous_snd)
  intro x
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).bddAbove_image
    hD.norm.continuousOn
  have hDmeas : AEStronglyMeasurable (D x) (g.law (d + 1)) :=
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hFint : ∀ y, Integrable (F y) (g.law (d + 1)) := fun y => by
    simpa only [F, L, sourceMap_apply, source_field A B v hAB] using
      (h d V g (field A B v y)).1
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := g.law (d + 1))
    (F := F) (F' := D) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hFint y).aestronglyMeasurable) (hFint x) hDmeas
    (Eventually.of_forall fun q y hy => hM ⟨(y, q), ⟨Metric.ball_subset_closedBall hy, trivial⟩,
      rfl⟩)
    (integrable_const M)
    (Eventually.of_forall fun q y _ => (L q).hasFDerivAt.cexp)
  simpa only [F, L, sourceMap_apply, SpinGraph.twoField] using hdiff.differentiableAt

private def restrictPoly (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) : MvPolynomial (Fin 2) ℝ :=
  bind₁ (fun ia => if ia.1 ∈ A then C (v ia) * X 0 else
    if ia.1 ∈ B then C (v ia) * X 1 else 0) p

omit [Fintype V] in
private theorem eval_restrictPoly (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) (zw : ℂ × ℂ) :
    rotorBiEval (restrictPoly A B v p) zw.1 zw.2 = aeval (field A B v zw) p := by
  unfold rotorBiEval restrictPoly
  rw [aeval_bind₁]
  congr 2
  funext ia
  by_cases ha : ia.1 ∈ A
  · simp [field, ha, mul_comm]
  · by_cases hb : ia.1 ∈ B <;> simp [field, ha, hb, mul_comm]

omit [Fintype V] in
private theorem differentiable_field_apply (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (ia : V × Fin (d + 1)) : Differentiable ℂ (fun zw => field A B v zw ia) := by
  by_cases ha : ia.1 ∈ A
  · simp only [field, ite_eq_left ha]
    fun_prop
  · by_cases hb : ia.1 ∈ B
    · simp only [field, ite_eq_right ha, ite_eq_left hb]
      fun_prop
    · simp only [field, ite_eq_right ha, ite_eq_right hb]
      fun_prop

omit [Fintype V] in
private def paddedField (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (t : ℝ) (zw : ℂ × ℂ) (ia : V × Fin (d + 1)) : ℂ :=
  field A B v zw ia +
    (t : ℂ) * (if ia.1 ∉ A ∪ B ∧ ia.2 = 0 then Complex.I else 0)

omit [Fintype V] [DecidableEq V] in
private theorem scaled_direction_cone (v : Fin (d + 1) → ℝ) (hv : 0 < v 0)
    (htrans : (∑ a : Fin d, v a.succ ^ 2) < v 0 ^ 2) (s : ℂ) (hs : 0 < s.im) :
    0 < (s * (v 0 : ℂ)).im ∧
      (∑ a : Fin d, (s * (v a.succ : ℂ)).im ^ 2) < (s * (v 0 : ℂ)).im ^ 2 := by
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re,
    mul_pow, ← Finset.mul_sum]
  exact ⟨mul_pos hs hv, mul_lt_mul_of_pos_left htrans (sq_pos_of_pos hs)⟩

omit [Fintype V] in
private theorem paddedField_mem_tube (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (hv : RotorDirections (A ∪ B) v) (t : ℝ) (ht : 0 < t) (zw : ℂ × ℂ)
    (hz : 0 < zw.1.im) (hw : 0 < zw.2.im) :
    paddedField A B v t zw ∈ rotorTube V d := by
  intro i
  by_cases ha : i ∈ A
  · have hi := Finset.mem_union_left B ha
    obtain ⟨h0, htrans, _⟩ := hv i hi
    simpa [paddedField, field, ha, hi] using
      scaled_direction_cone (fun a => v (i, a)) h0 htrans zw.1 hz
  · by_cases hb : i ∈ B
    · have hi := Finset.mem_union_right A hb
      obtain ⟨h0, htrans, _⟩ := hv i hi
      simpa [paddedField, field, ha, hb, hi] using
        scaled_direction_cone (fun a => v (i, a)) h0 htrans zw.2 hw
    · have hi : i ∉ A ∪ B := by simp [ha, hb]
      simpa [paddedField, field, ha, hb, hi, Fin.succ_ne_zero, Complex.mul_im] using
        And.intro ht (sq_pos_of_pos ht)

private theorem differentiable_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {σ : Type*} (p : MvPolynomial σ ℝ) (x : E → σ → ℂ)
    (hx : ∀ i, Differentiable ℂ (fun y => x y i)) :
    Differentiable ℂ (fun y => aeval (x y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.fun_mul (hx i)

private theorem padded_eval_limit (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) :
    TendstoLocallyUniformly (fun t zw => aeval (paddedField A B v t zw) p)
      (fun zw => aeval (field A B v zw) p) (𝓝[>] (0 : ℝ)) := by
  let F : C(ℝ × (ℂ × ℂ), ℂ) := ⟨fun y => aeval (paddedField A B v y.1 y.2) p, by
    refine (differentiable_eval p id (fun i => differentiable_apply i)).continuous.comp ?_
    refine continuous_pi fun ia => ?_
    exact ((differentiable_field_apply A B v ia).continuous.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)⟩
  have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (F.curry.continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  refine h.congr_right ?_
  intro zw
  change aeval (paddedField A B v 0 zw) p = aeval (field A B v zw) p
  congr 2
  funext ia
  simp [paddedField]

omit [Fintype V] in
private theorem field_zero (A B : Finset V) (v : V × Fin (d + 1) → ℝ) :
    field A B v (0, 0) = 0 := by
  funext ia
  simp [field]

/-- Pad the unused sites with a positive imaginary longitudinal field, then let it vanish. -/
private theorem restrictPoly_stable (A B : Finset V) (v : V × Fin (d + 1) → ℝ)
    (hv : RotorDirections (A ∪ B) v) (p : RotorPoly V d) (hp : p.Stable)
    (hp0 : aeval (0 : V × Fin (d + 1) → ℂ) p ≠ 0) :
    ∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval (restrictPoly A B v p) z w ≠ 0 := by
  let U : Set (ℂ × ℂ) := {zw | 0 < zw.1.im} ∩ {zw | 0 < zw.2.im}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have hF (t : ℝ) : Differentiable ℂ (fun zw => aeval (paddedField A B v t zw) p) := by
    apply differentiable_eval
    intro ia
    exact (differentiable_field_apply A B v ia).add_const _
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hnz : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ zw ∈ U, aeval (paddedField A B v t zw) p ≠ 0 :=
    ht.mono fun t ht zw hzw => hp _ (paddedField_mem_tube A B v hv t ht zw hzw.1 hzw.2)
  have h0 : aeval (field A B v (0, 0)) p ≠ 0 := by simpa only [field_zero] using hp0
  intro z w hz hw
  rw [eval_restrictPoly A B v p (z, w)]
  exact Bg.HurwitzTube.proof U hU _ _ hF (padded_eval_limit A B v p) hnz
    ⟨(0, 0), h0⟩ (z, w) ⟨hz, hw⟩

omit [DecidableEq V] in
private theorem normalized_zero (h : RotorTransformNormalization.Stmt) (g : SpinGraph V) :
    g.normalizedTransform (0 : V × Fin (d + 1) → ℂ) = 1 := by
  let _ := g.isProbabilityMeasure_law (Nat.zero_lt_succ d)
  rw [(h d V g 0).2]
  simp [rotorSource]

omit [DecidableEq V] in
private theorem transformZero_real (g : SpinGraph V)
    (h : Tendsto (fun N : V → ℕ => aeval (0 : V × Fin (d + 1) → ℂ) (g.deformation N 0 1))
      atTop (𝓝 (g.transform (0 : V × Fin (d + 1) → ℂ)))) :
    ((g.transform (0 : V × Fin (d + 1) → ℂ)).re : ℂ) =
      g.transform (0 : V × Fin (d + 1) → ℂ) := by
  have hreal (a : ℝ) : ((algebraMap ℝ ℂ) a).im = 0 := Complex.ofReal_im a
  have him : Tendsto (fun _ : V → ℕ => (0 : ℝ)) atTop
      (𝓝 (g.transform (0 : V × Fin (d + 1) → ℂ)).im) := by
    simpa only [Function.comp_def, aeval_zero, hreal] using
      Complex.continuous_im.continuousAt.tendsto.comp h
  exact Complex.ext (Complex.ofReal_re _) (by
    rw [Complex.ofReal_im, tendsto_nhds_unique him tendsto_const_nhds])

/-- Start the cofinal sequence beyond both the stability and nonvanishing thresholds. -/
private theorem cutoff_sequence (g : SpinGraph V) {P : (V → ℕ) → Prop}
    (hP : ∀ᶠ N in atTop, P N) :
    ∃ N : ℕ → V → ℕ, Tendsto N atTop atTop ∧ ∀ j,
      (∀ i, 0 < N j i) ∧ (∀ i, g.incidentWeight i / 2 ≤ (N j i : ℝ)) ∧ P (N j) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hP
  choose J hJ using fun i => exists_nat_ge (g.incidentWeight i / 2)
  let N (j : ℕ) (i : V) := j + max (K i) (J i) + 1
  refine ⟨N, tendsto_atTop.mpr fun b => ?_, fun j => ⟨?_, ?_, hK _ ?_⟩⟩
  · refine (eventually_ge_atTop (Finset.univ.sup b)).mono fun j hj i => ?_
    have hi : b i ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ i)
    exact hi.trans (hj.trans (by dsimp [N]; omega))
  · intro i
    dsimp [N]
    omega
  · intro i
    refine (hJ i).trans ?_
    exact_mod_cast (show J i ≤ N j i by dsimp [N]; omega)
  · intro i
    dsimp [N]
    omega

private theorem eval_scale (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    rotorBiEval (C c * p) z w = (c : ℂ) * rotorBiEval p z w := by
  simp only [rotorBiEval, map_mul, aeval_C]
  rfl

private theorem twoField_approx (hstable : RotorPolynomialStability.Stmt)
    (hlimit : RotorTransformLimit.Stmt) (hnorm : RotorTransformNormalization.Stmt)
    (hd : 2 ≤ d) (g : SpinGraph V) (hg : g.Ferromagnetic) (A B : Finset V)
    (hAB : Disjoint A B) (v : V × Fin (d + 1) → ℝ) (hv : RotorDirections (A ∪ B) v) :
    RotorBiApprox (g.twoField A B v) := by
  let T := g.transform (0 : V × Fin (d + 1) → ℂ)
  have hT : T ≠ 0 := by
    intro h
    have hz := normalized_zero (d := d) hnorm g
    change T / T = 1 at hz
    simp [h] at hz
  let Q (N : V → ℕ) := g.deformation (d := d) N 0 1
  have hconv := (hlimit d hd V g hg).1
  have hconv0 : Tendsto (fun N => aeval (0 : V × Fin (d + 1) → ℂ) (Q N)) atTop (𝓝 T) :=
    hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ _)
  have hreal := transformZero_real g hconv0
  let c : ℝ := T.re⁻¹
  have hc : (c : ℂ) = T⁻¹ := by
    rw [Complex.ofReal_inv]
    exact congrArg Inv.inv hreal
  obtain ⟨N, hN, hcut⟩ := cutoff_sequence g (hconv0.eventually (eventually_ne_nhds hT))
  let p (j : ℕ) := C c * restrictPoly A B v (Q (N j))
  refine ⟨p, ?_, ?_⟩
  · intro j z w hz hw
    obtain ⟨hpos, hweight, hzero⟩ := hcut j
    have hs := (hstable d hd V g hg (N j) hpos hweight).1
    dsimp only [p]
    rw [eval_scale, hc]
    exact mul_ne_zero (inv_ne_zero hT) (restrictPoly_stable A B v hv _ hs hzero z w hz hw)
  · have hseq : TendstoLocallyUniformly (fun j x => aeval x (Q (N j)))
        (g.transform (d := d)) atTop := by
      intro u hu x
      obtain ⟨s, hs, h⟩ := hconv u hu x
      exact ⟨s, hs, hN.eventually h⟩
    have hfield := hseq.comp (field A B v)
      (continuous_pi fun ia => (differentiable_field_apply A B v ia).continuous)
    have hscaled := (ContinuousLinearMap.mul ℂ ℂ (c : ℂ)).uniformContinuous
      |>.comp_tendstoLocallyUniformly hfield
    refine (hscaled.congr ?_).congr_right ?_
    · intro j zw
      change (c : ℂ) * aeval (field A B v zw) (Q (N j)) = rotorBiEval (p j) zw.1 zw.2
      dsimp only [p]
      rw [eval_scale, eval_restrictPoly]
    · intro zw
      change (c : ℂ) * g.transform (field A B v zw) = g.twoField A B v zw.1 zw.2
      rw [hc, mul_comm]
      exact twoField_eq hnorm g A B v hAB zw

end

end RotorRestrictFields

theorem RotorRestrictFields.proof : RotorRestrictFields.Stmt := by
  intro hstable hlimit hnorm m hm d hd V _ _ g hg A B hAB hA hB v hv
  exact ⟨RotorRestrictFields.twoField_approx hstable hlimit hnorm hd g hg A B hAB v hv,
    RotorRestrictFields.differentiable_twoField hnorm g A B hAB v,
    RotorRestrictFields.twoField_nearOne hnorm g m hm A B hAB hA hB v hv⟩

end SigmaModel
