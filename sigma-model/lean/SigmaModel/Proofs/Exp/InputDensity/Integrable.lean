module

public import SigmaModel.Statements.Exp.Product
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# InputDensityIntegrable

The input density is integrable on every finite regular disk step
(paper L1032–L1039, L1063–L1091, L1306–L1311 and L1481–L1499, with E1 and E3).

The polynomial majorant adapts `SigmaModel/Proofs/Model/Free/PolySumSeries.lean`
from the sigma-model repository. The ambient readback uses the argument in
`SigmaModel/Proofs/Spin/Smoothing/Charts.lean` in the same repository.

-/

public section

open MeasureTheory Classical

namespace SigmaModel
namespace InputDensityIntegrable

private def BoundedMeasurable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [Norm E] (f : α → E) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private theorem BoundedMeasurable.sum {α E ι : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [SeminormedAddCommGroup E] [MeasurableAdd₂ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  have hb (i : ι) : ∃ C : ℝ, i ∈ s → ∀ x, ‖f i x‖ ≤ C := by
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := (hf i hi).2
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose C hC using hb
  exact ⟨s.measurable_fun_sum fun i hi => (hf i hi).1, ∑ i ∈ s, C i,
    fun x => (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => hC i hi x)⟩

private theorem BoundedMeasurable.comp_continuous {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {f : α → E} {g : E → F} (hf : BoundedMeasurable f) (hg : Continuous g) :
    BoundedMeasurable (g ∘ f) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨hg.measurable.comp hm, D, fun x => hD (f x) (by simpa [Metric.mem_closedBall] using hC x)⟩

private theorem BoundedMeasurable.tsum {α E ι : Type*} [MeasurableSpace α] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : ι → α → E} {a : ι → ℝ}
    (hf : ∀ i, Measurable (f i)) (ha : Summable a) (hb : ∀ x i, ‖f i x‖ ≤ a i) :
    BoundedMeasurable (fun x => ∑' i, f i x) := by
  refine ⟨Measurable.tsum hf, ∑' i, a i, fun x => ?_⟩
  have hs := ha.of_nonneg_of_le (fun i => norm_nonneg (f i x)) (hb x)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_mono ha (hb x))

private theorem BoundedMeasurable.pair {α E F : Type*}
    [MeasurableSpace α] [MeasurableSpace E] [MeasurableSpace F]
    [SeminormedAddGroup E] [SeminormedAddGroup F] {f : α → E} {g : α → F}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => (f x, g x)) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.prodMk hm', max C D, fun x => max_le_max (hC x) (hD x)⟩

private theorem BoundedMeasurable.ite {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [Norm E] {p : α → Prop} [DecidablePred p] {f g : α → E}
    (hp : MeasurableSet {x | p x}) (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => if p x then f x else g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  refine ⟨hm.ite hp hm', max C D, fun x => ?_⟩
  change ‖(if p x then f x else g x)‖ ≤ max C D
  split_ifs
  · exact (hC x).trans (le_max_left _ _)
  · exact (hD x).trans (le_max_right _ _)

private theorem BoundedMeasurable.const {α E : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [Norm E] (c : E) : BoundedMeasurable (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

private theorem BoundedMeasurable.mul {α E : Type*} [MeasurableSpace α]
    [NormedRing E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f g : α → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  refine ⟨hm.mul hm', max C 0 * max D 0, fun x => ?_⟩
  exact (norm_mul_le _ _).trans (mul_le_mul ((hC x).trans (le_max_left _ _))
    ((hD x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))

private theorem BoundedMeasurable.prod {α E ι : Type*} [MeasurableSpace α]
    [NormedCommRing E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BoundedMeasurable.const (α := α) (1 : E)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))



local instance : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G)

omit [AddCommGroup G] [Fintype G] in
private theorem continuous_spin (x : G) : Continuous (fun q : Config G n => (q x : Amb n)) :=
  continuous_subtype_val.comp (continuous_apply x)

omit [Fintype G] in
private theorem continuous_diff (e : EdgeOf G) : Continuous (fun q : Config G n => T.diff q e) :=
  (continuous_spin (T.tip e)).sub (continuous_spin e.1)

omit [Fintype G] in
private theorem continuous_planeDiff (e : Bond 0) :
    Continuous (fun q : Config G n => bondDiff (T.extend q) e) :=
  (continuous_spin (T.proj (toLattice e.tip))).sub
    (continuous_spin (T.proj (toLattice e.1)))

omit [Fintype G] in
private theorem norm_planeDiff (q : Config G n) (e : Bond 0) :
    ‖bondDiff (T.extend q) e‖ ≤ 2 := by
  unfold bondDiff
  exact (norm_sub_le _ _).trans (by norm_num [norm_eq_of_mem_sphere])

private theorem measurable_short (u : ℝ) (J : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | T.Short u J q} := by
  have h : MeasurableSet (⋂ e ∈ J, {q : Config G n | ‖T.diff q e‖ ≤ u}) :=
    MeasurableSet.biInter J.finite_toSet.countable fun e _ =>
      measurableSet_le (continuous_diff T e).norm.measurable measurable_const
  convert h using 1
  ext q
  simp [Periods.Short]

private theorem measurable_planeShort (u : ℝ) (J : Finset (Bond 0)) :
    MeasurableSet {q : Config G n | IsShort u J (T.extend q)} := by
  have h : MeasurableSet (⋂ e ∈ J, {q : Config G n | ‖bondDiff (T.extend q) e‖ ≤ u}) :=
    MeasurableSet.biInter J.finite_toSet.countable fun e _ =>
      measurableSet_le (continuous_planeDiff T e).norm.measurable measurable_const
  convert h using 1
  ext q
  simp [IsShort]



private theorem bounded_apply (S : StepGeometry) (i : ℕ) (e : Bond 0)
    (hs : Summable fun y : Site 0 0 => ∑ ν, |S.edge i y e.2 ν|) :
    BoundedMeasurable (fun q : Config G n => S.apply i (bondDiff (T.extend q)) e) := by
  unfold StepGeometry.apply
  apply BoundedMeasurable.tsum (a := fun y => (∑ ν, |S.edge i y e.2 ν|) * 2)
  · intro y
    apply Finset.measurable_fun_sum
    intro ν _
    exact ((continuous_const : Continuous (fun _ : Config G n => S.edge i y e.2 ν)).smul
      (continuous_planeDiff T (e.1 + y, ν))).measurable
  · exact hs.mul_right 2
  · intro q y
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ν _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_planeDiff T q _) (abs_nonneg _)

private theorem bounded_mask (R u : ℝ) (e : EdgeOf G) :
    BoundedMeasurable (fun q : Config G n => T.mask R u q e) := by
  classical
  unfold Periods.mask
  apply BoundedMeasurable.ite _ (BoundedMeasurable.const 1) (BoundedMeasurable.const 0)
  have h : MeasurableSet (⋂ f : Bond 0, {q : Config G n |
      ‖bondDiff (T.extend q) f‖ ≤ u * Real.exp (bondDist (T.liftBond e) f / R)}) :=
    MeasurableSet.iInter fun f =>
      measurableSet_le (continuous_planeDiff T f).norm.measurable measurable_const
  convert h using 1
  ext q
  simp

private theorem bounded_energy (S : StepGeometry) (i : ℕ) (u : ℝ)
    (hs : ∀ μ, Summable fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν|) :
    BoundedMeasurable (T.energy (n := n) S i u) := by
  unfold Periods.energy
  apply BoundedMeasurable.sum
  intro e _
  have hd : BoundedMeasurable (fun q : Config G n => ‖T.diff q e‖) := by
    refine ⟨(continuous_diff T e).norm.measurable, 2, fun q => ?_⟩
    simp only [Real.norm_eq_abs, abs_norm, Periods.diff]
    exact (norm_sub_le _ _).trans (by norm_num [norm_eq_of_mem_sphere])
  have hsur : BoundedMeasurable (fun q : Config G n =>
      surrogate S.c₀ S.dStar u ‖T.diff q e‖) := by
    unfold surrogate
    apply BoundedMeasurable.ite (measurableSet_le hd.1 measurable_const)
    · exact hd.comp_continuous (g := fun r : ℝ => S.c₀ * r ^ 2 / 2) (by fun_prop)
    · exact hd.comp_continuous (g := fun r : ℝ => S.dStar * u * r) (by fun_prop)
  have hr := bounded_apply (n := n) T S i (T.liftBond e) (hs e.2)
  have hr' : BoundedMeasurable (fun q : Config G n =>
      ‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2) :=
    hr.comp_continuous (g := fun v : Amb n => ‖v‖ ^ 2 / 2) (by fun_prop)
  exact (hsur.pair ((bounded_mask (n := n) T S.rStar u e).mul hr')).comp_continuous
    (g := fun v : ℝ × ℝ => v.1 + v.2) (by fun_prop)





private theorem tangent_norm_le (q : Config (Site 0 0) n) (o x : Site 0 0) :
    ‖tangAt q o x‖ ≤ 1 := by
  unfold tangAt tang
  have hs : ‖(q x : Amb n) - inner ℝ (q o : Amb n) (q x : Amb n) • (q o : Amb n)‖ ^ 2 =
      1 - (inner ℝ (q o : Amb n) (q x : Amb n)) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (q x : Amb n),
      norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  nlinarith [sq_nonneg (inner ℝ (q o : Amb n) (q x : Amb n)),
    norm_nonneg ((q x : Amb n) - inner ℝ (q o : Amb n) (q x : Amb n) • (q o : Amb n))]

private theorem unitSquare_bounds (q : Config (Site 0 0) n) (o : Site 0 0) :
    0 ≤ unitSquare q o ∧ unitSquare q o ≤ 1 := by
  unfold unitSquare
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [tangent_norm_le q o (o + step 0 0 i),
        tangent_norm_le q o (o - step 0 0 i),
        norm_nonneg (tangAt q o (o + step 0 0 i)),
        norm_nonneg (tangAt q o (o - step 0 0 i))]
    _ = _ := by norm_num

private theorem one_le_polyWeight {σ : ℝ} (hσ : 0 ≤ σ) (x : Site 0 0) :
    1 ≤ polyWeight σ x := by
  unfold polyWeight
  refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
  exact one_le_pow₀ (by linarith [Real.sqrt_nonneg (sqNorm x)])

private theorem polyTerm_bound (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (q : Config (Site 0 0) n) (o : Site 0 0) (r : Fin h → Site 0 0 × Site 0 0)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    |polyTermOn sym r o q| ≤ (∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2) +
      if h = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight σ (1, 0) ^ 2 else 0 := by
  let monomial : Bool × Bool × Bool → ℝ := fun g =>
    ∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))
  have hmonomial (g : Bool × Bool × Bool) : |monomial g| ≤ 1 := by
    dsimp [monomial]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (tangent_norm_le _ _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using tangent_norm_le _ _ _)
  have havg : |(∑ g ∈ sym, monomial g) / sym.card| ≤ 1 := by
    by_cases hz : sym.card = 0
    · simp [hz]
    have hp : 0 < (sym.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    calc
      _ ≤ ∑ g ∈ sym, |monomial g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ sym, (1 : ℝ) := Finset.sum_le_sum fun g _ => hmonomial g
      _ = _ := by simp
  have hweight : 1 ≤ ∏ i, polyWeight σ (r i).1 * polyWeight σ (r i).2 :=
    Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (one_le_polyWeight hσ _) (one_le_polyWeight hσ _)
  unfold polyTermOn
  refine (abs_sub _ _).trans (add_le_add (havg.trans hweight) ?_)
  split_ifs
  · rw [abs_mul, abs_of_nonneg (unitSquare_bounds q o).1]
    exact mul_le_mul (Finset.abs_sum_le_sum_abs _ _)
      ((unitSquare_bounds q o).2.trans (one_le_pow₀ (one_le_polyWeight hσ _)))
      (unitSquare_bounds q o).1 (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · rw [abs_zero]

omit [Fintype G] in
private theorem continuous_tangAt (o x : Site 0 0) :
    Continuous (fun q : Config G n => tangAt (T.extend q) o x) := by
  unfold tangAt tang Periods.extend
  exact (continuous_spin (T.proj (toLattice x))).sub
    (((continuous_spin (T.proj (toLattice o))).inner (𝕜 := ℝ)
      (continuous_spin (T.proj (toLattice x)))).smul
      (continuous_spin (T.proj (toLattice o))))

omit [Fintype G] in
private theorem continuous_polyTerm (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    Continuous (fun q : Config G n => polyTermOn sym r o (T.extend q)) := by
  unfold polyTermOn unitSquare
  apply Continuous.sub
  · apply Continuous.div_const
    apply continuous_finsetSum
    intro g _
    apply continuous_finsetProd
    intro i _
    exact (continuous_tangAt T _ _).inner (𝕜 := ℝ) (continuous_tangAt T _ _)
  · split_ifs
    · refine continuous_const.mul (Continuous.div_const ?_ _)
      apply continuous_finsetSum
      intro i _
      exact ((continuous_tangAt T _ _).norm.pow 2).add
        ((continuous_tangAt T _ _).norm.pow 2)
    · exact continuous_const

private theorem bounded_polyAnchor (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) :
    BoundedMeasurable (fun q : Config G n =>
      ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        a p.1 p.2 r * if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)
          then polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0) := by
  classical
  let w (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) +
      if p.2 = 1 then
        (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2
      else 0
  have hnon (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ w r :=
    by
      dsimp [w]
      unfold polyWeight
      split_ifs <;> positivity
  apply BoundedMeasurable.tsum (a := fun r => |a p.1 p.2 r| * w r)
  · intro r
    refine measurable_const.mul (Measurable.ite (measurable_planeShort T u _) ?_ measurable_const)
    exact (continuous_polyTerm T sym r _).measurable
  · exact summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hnon r)) (ha p hp).2
  · intro q r
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split_ifs
    · exact polyTerm_bound sym _ _ _ (ha p hp).1.le
    · simpa using hnon r

private theorem bounded_polySum (sym : Finset (Bool × Bool × Bool)) (b u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) :
    BoundedMeasurable (T.polySum (n := n) sym a b u) := by
  unfold Periods.polySum
  apply BoundedMeasurable.sum
  intro p hp
  apply (BoundedMeasurable.const _).mul
  apply BoundedMeasurable.sum
  intro o _
  exact bounded_polyAnchor T sym u ha p hp o





private noncomputable def readAmbient (q : Config G n) (p : G → Amb n) : Config G n :=
  fun x => if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x

omit [AddCommGroup G] [Fintype G] in
private theorem readAmbient_ambient (q p : Config G n) :
    readAmbient q (fun x => (p x : Amb n)) = p := by
  funext x
  simp [readAmbient]

omit [AddCommGroup G] in
private theorem continuousAt_of_rotations (q : Config G n) (r : ℕ) (f : Config G n → ℝ)
    (hs : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z : Fin m → ℝ => f (rotateSpins A z q)) 0) :
    ContinuousAt f q := by
  let g := f ∘ readAmbient q ∘ Bg.moveSpins (fun _ : G => 1) q
  have hg : ContinuousAt g 0 := by
    apply ContDiffAt.continuousAt (n := (r : WithTop ℕ∞)) (𝕜 := ℝ)
    apply (AmbientSmooth.proof r (fun _ : G => 1) q (f ∘ readAmbient q) (fun _ => one_pos)).2
    intro m A
    simpa only [Function.comp_apply, readAmbient_ambient] using hs m A
  let d (p : Config G n) : G → Amb n := fun x => (p x : Amb n) - (q x : Amb n)
  have hd : Continuous d := continuous_pi fun x => (continuous_spin x).sub continuous_const
  have h0 : d q = 0 := by ext x; simp [d]
  have he (p : Config G n) :
      Bg.moveSpins (fun _ : G => 1) q (d p) = fun x => (p x : Amb n) := by
    funext x
    simp [Bg.moveSpins, Bg.normalizeVector, d, norm_eq_of_mem_sphere]
  have hg' : ContinuousAt g (d q) := by rwa [h0]
  have hh : g ∘ d = f := by
    funext p
    simp only [Function.comp_apply, g, he, readAmbient_ambient]
  rw [← hh]
  exact hg'.comp hd.continuousAt

omit [AddCommGroup G] in
private theorem continuousAt_rclike (q : Config G n) (r : ℕ) (f : Config G n → 𝕜)
    (hs : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z : Fin m → ℝ => f (rotateSpins A z q)) 0) :
    ContinuousAt f q := by
  have hre : ContinuousAt (fun p => RCLike.re (f p)) q :=
    continuousAt_of_rotations q r _ fun m A =>
      (RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.comp 0 (hs m A)
  have him : ContinuousAt (fun p => RCLike.im (f p)) q :=
    continuousAt_of_rotations q r _ fun m A =>
      (RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.comp 0 (hs m A)
  have hc : ContinuousAt (fun p => ((RCLike.re (f p) : ℝ) : 𝕜) +
      ((RCLike.im (f p) : ℝ) : 𝕜) * RCLike.I) q :=
    (RCLike.continuous_ofReal.continuousAt.comp hre).add
      ((RCLike.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)
  simpa only [RCLike.re_add_im] using hc



private theorem bounded_smoothTerm {F : TermFamily 𝕜 n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (hu : 0 < u)
    (o : G) (P : Finset G) (J : Finset (EdgeOf G)) :
    BoundedMeasurable (fun q => if T.Short u J q then F o P J q else 0) := by
  have hshort (q : Config G n) (hq : T.Short u J q) :
      ∀ e ∈ J, ‖T.diff q e‖ < 4 * u := fun e he => (hq e he).trans_lt (by linarith)
  have hc : ContinuousOn (F o P J) {q | T.Short u J q} := by
    intro q hq
    exact (continuousAt_rclike q r _ (hF.smooth o P J q (hshort q hq))).continuousWithinAt
  have hm := hc.measurable_piecewise (g := fun _ => (0 : 𝕜))
    continuous_const.continuousOn (measurable_short T u J)
  obtain ⟨N, hN, _⟩ := hF.bound
  obtain ⟨a, _, ha⟩ := hN o P J
  refine ⟨hm, max (a 0) 0, fun q => ?_⟩
  change ‖(if T.Short u J q then F o P J q else 0)‖ ≤ max (a 0) 0
  split_ifs with hq
  · have hz := ha 0 (Nat.zero_le _) q (hshort q hq) (0 : Fin 0 → G → Skew n)
      (fun j => Fin.elim0 j)
    rw [iteratedFDeriv_zero_apply] at hz
    have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 q = q := by
      funext x
      simp [rotateSpins, skewRot]
    rw [hrot] at hz
    exact hz.trans (le_max_left _ _)
  · simp

private theorem bounded_coverTest (u : ℝ)
    (Γ : Finset (Finset G × Finset (EdgeOf G))) :
    MeasurableSet {q : Config G n |
      IsSignedCover (Finset.univ.filter fun e => u < ‖T.diff q e‖) Γ} := by
  classical
  let A := (Γ : Set (Finset G × Finset (EdgeOf G))).PairwiseDisjoint Prod.fst ∧
    ∀ α ∈ Γ, α.2.Nonempty
  have hm (e : EdgeOf G) :
      MeasurableSet {q : Config G n | (u < ‖T.diff q e‖) ↔ ∃ α ∈ Γ, e ∈ α.2} := by
    by_cases h : ∃ α ∈ Γ, e ∈ α.2
    · simpa only [h, iff_true] using
        (measurableSet_lt measurable_const (continuous_diff T e).norm.measurable :
          MeasurableSet {q : Config G n | u < ‖T.diff q e‖})
    · simpa only [h, iff_false, Set.compl_ofPred] using
        (measurableSet_lt measurable_const (continuous_diff T e).norm.measurable :
          MeasurableSet {q : Config G n | u < ‖T.diff q e‖}).compl
  have h := (MeasurableSet.iInter hm).inter
    (show MeasurableSet {q : Config G n | A} from
      if hA : A then by simp [hA] else by simp [hA])
  convert h using 1
  ext q
  simp [IsSignedCover, A, and_left_comm, and_comm]



private theorem bounded_coverSum {K : WeightFamily 𝕜 n G} {M : ℕ} {u s κ : ℝ}
    (hK : K.IsRegular T M u s κ) :
    BoundedMeasurable (T.coverSum K u) := by
  classical
  unfold Periods.coverSum
  simp_rw [Finset.sum_filter]
  apply BoundedMeasurable.sum
  intro Γ _
  apply BoundedMeasurable.ite (bounded_coverTest T u Γ) _ (BoundedMeasurable.const 0)
  apply BoundedMeasurable.prod
  intro α _
  obtain ⟨N, hN, _⟩ := hK.bound
  exact ⟨hK.measurable _ _, N _ _, hN _ _⟩

private theorem bounded_density {S : StepGeometry} (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (hu : 0 < u) (hs : ∀ μ, Summable fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν|)
    (vol : 𝕜) {F : TermFamily 𝕜 n G} {K : WeightFamily 𝕜 n G} {r M : ℕ} {s δ κ : ℝ}
    (hF : F.IsRegular T r M u s δ) (hK : K.IsRegular T M u s κ) :
    BoundedMeasurable (T.densityForm S i sym b u a vol F K) := by
  unfold Periods.densityForm
  have he := (bounded_energy (n := n) T S i u hs).pair (bounded_polySum T sym b u ha)
  have he' : BoundedMeasurable (fun q : Config G n =>
      ((Real.exp (-b * T.energy S i u q - T.polySum sym a b u q) : ℝ) : 𝕜)) :=
    he.comp_continuous (g := fun v : ℝ × ℝ =>
      ((Real.exp (-b * v.1 - v.2) : ℝ) : 𝕜))
      (RCLike.continuous_ofReal.comp (by fun_prop))
  have hf : BoundedMeasurable (fun q => ∑ o, ∑ P, ∑ J,
      if T.Short u J q then F o P J q else 0) := by
    apply BoundedMeasurable.sum
    intro o _
    apply BoundedMeasurable.sum
    intro P _
    apply BoundedMeasurable.sum
    intro J _
    exact bounded_smoothTerm T hF hu o P J
  have hf' := hf.comp_continuous (g := fun z : 𝕜 =>
      NormedSpace.exp (vol * Fintype.card G - z))
    (NormedSpace.exp_continuous.comp (continuous_const.sub continuous_id))
  exact (he'.mul hf').mul (bounded_coverSum T hK)

private theorem summable_rootRows {ε : EdgeCoef} {c B : ℝ}
    (hc : 0 ≤ c) (he : ε.DistLe 0 c B) (μ : Fin 2) :
    Summable fun y : Site 0 0 => ∑ ν, |ε (toLattice y) μ ν| := by
  classical
  apply summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro A
  have hinj : Function.Injective toLattice := fun x y h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  have hh := he (A.image toLattice)
  rw [Finset.sum_image hinj.injOn] at hh
  simp only [Pi.zero_apply, sub_zero] at hh
  refine (Finset.sum_le_sum fun y _ => ?_).trans hh
  have hnon : 0 ≤ ∑ μ' : Fin 2, ∑ ν : Fin 2, |ε (toLattice y) μ' ν| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (Finset.single_le_sum (f := fun μ' : Fin 2 =>
    ∑ ν, |ε (toLattice y) μ' ν|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ μ)).trans ?_
  exact le_mul_of_one_le_left hnon (Real.one_le_exp
    (mul_nonneg hc (Real.sqrt_nonneg _)))

private theorem threshold_pos {n L : ℕ} {H P : ℝ} {k : ℕ}
    (hn : 3 ≤ n) (hL : 1 ≤ L) (hH : 2 ≤ H) :
    0 < stepU n L H P k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L := by
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL'))
      (by positivity)
  have hh : 1 < stepH n L H k := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg k)]
  unfold stepU stepP
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hh) _)
    (Real.sqrt_pos.2 (zero_lt_one.trans hh))

private theorem core : InputDensityIntegrable.Stmt := by
  intro n Cl hn hCl
  refine ⟨0, 1, 0, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, ?_⟩
  intro W _
  refine ⟨1, le_rfl, ?_⟩
  intro Kc _
  refine ⟨1, le_rfl, ?_⟩
  intro P _
  refine ⟨2, ?_⟩
  intro H hH k _ X₀ hData 𝕜 _ G G' _ _ X r δ κ hX hReg _ vol
  subst X₀
  have hu : 0 < X.u := by
    rw [hData.scaleU.1]
    exact threshold_pos hn hL hH
  obtain ⟨ε, coeff, covariance, hS, hO, _⟩ := hData.kernels
  have hs (μ : Fin 2) : Summable fun y : Site 0 0 => ∑ ν, |X.S.edge X.lvl y μ ν| := by
    rw [hS]
    exact summable_rootRows hCl.c_pos.le hO.root.bound μ
  obtain ⟨hm, C, hC⟩ := bounded_density X.T X.lvl X.sym X.b X.u
    hData.coef hu hs vol hReg.smooth hReg.cover
  let : IsFiniteMeasure (productUnif G n) := by
    unfold productUnif sphUnif normalize
    infer_instance
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

end InputDensityIntegrable

/-- The regular input density is integrable on its product area law. -/
theorem InputDensityIntegrable.proof : InputDensityIntegrable.Stmt :=
  InputDensityIntegrable.core

end SigmaModel
