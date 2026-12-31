module

public import SigmaModel.Statements.Count.TerminalIntegrands
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # CountTerminalIntegrable and CountTerminalCap (L7104–L7108)

Masked coefficients are measurable and bounded on finite configuration spaces.
The measurability and absolute convergence arguments adapt the sigma-model
repository's SigmaModel/Proofs/Exp/InputDensity/Integrable.lean (no licence
file found).
-/

public section

open MeasureTheory Classical
open scoped ENNReal

namespace SigmaModel
namespace CountTerminalIntegrable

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

omit [Fintype G] in
private theorem polyAnchor_budget (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) (q : Config G n) :
    ‖∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        a p.1 p.2 r * if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)
          then polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0‖ ≤ C := by
  classical
  let w (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) +
      if p.2 = 1 then
        (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2
      else 0
  have hnon (r : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ w r := by
    dsimp [w]
    unfold polyWeight
    split_ifs <;> positivity
  let f (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    a p.1 p.2 r * if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)
      then polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0
  have hs : Summable (fun r => |a p.1 p.2 r| * w r) :=
    summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hnon r)) (ha p hp).2
  have hbound (r) : ‖f r‖ ≤ |a p.1 p.2 r| * w r := by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split_ifs
    · exact polyTerm_bound sym _ _ _ (ha p hp).1.le
    · simpa using hnon r
  have hf := hs.of_nonneg_of_le (fun r => norm_nonneg (f r)) hbound
  exact (norm_tsum_le_tsum_norm hf).trans
    ((hf.tsum_mono hs hbound).trans (hs.tsum_le_of_sum_le (ha p hp).2))

private theorem bounded_polyAnchor (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : G) :
    BoundedMeasurable (fun q : Config G n =>
      ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        a p.1 p.2 r * if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)
          then polyTermOn sym r (toPlane (T.lift o)) (T.extend q) else 0) := by
  classical
  refine ⟨Measurable.tsum fun r => ?_, C, polyAnchor_budget T sym u ha p hp o⟩
  refine measurable_const.mul (Measurable.ite (measurable_planeShort T u _) ?_ measurable_const)
  exact (continuous_polyTerm T sym r _).measurable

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

omit [Fintype G] in
private theorem smoothTerm_budget {F : TermFamily 𝕜 n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (hu : 0 < u) (hs : 0 ≤ s)
    (o : G) (P : Finset G) (X : Finset (EdgeOf G)) (q : Config G n)
    (hq : T.Short u X q) : ‖F o P X q‖ ≤ δ := by
  obtain ⟨N, hN, hsum⟩ := hF.bound
  obtain ⟨a, hsum', ha⟩ := hN o P X
  have hshort : ∀ e ∈ X, ‖T.diff q e‖ < 4 * u :=
    fun e he => (hq e he).trans_lt (by linarith)
  have ha' (m : ℕ) (hm : m ≤ r) := ha m hm q hshort (0 : Fin m → G → Skew n)
    (by intro j x v; simp; positivity)
  have hnon (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ a m :=
    (norm_nonneg _).trans (ha' m (by simpa using hm))
  have hzero := ha' 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at hzero
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 q = q := by
    funext x
    simp [rotateSpins, skewRot]
  rw [hrot] at hzero
  have hle : ‖F o P X q‖ ≤ N o P X :=
    hzero.trans ((Finset.single_le_sum (f := a) hnon
      (Finset.mem_range.mpr (Nat.succ_pos r))).trans hsum')
  have hNnon := (norm_nonneg _).trans hle
  have h := hsum o {(P, X)}
  simp only [Finset.sum_singleton] at h
  exact hle.trans ((le_mul_of_one_le_left hNnon
    (Real.one_le_exp (mul_nonneg hs (Nat.cast_nonneg _)))).trans h)

private theorem bounded_smoothTerm {F : TermFamily 𝕜 n G} {r M : ℕ} {u s δ : ℝ}
    (hF : F.IsRegular T r M u s δ) (hu : 0 < u) (hs : 0 ≤ s)
    (o : G) (P : Finset G) (J : Finset (EdgeOf G)) :
    BoundedMeasurable (fun q => if T.Short u J q then F o P J q else 0) := by
  have hshort (q : Config G n) (hq : T.Short u J q) :
      ∀ e ∈ J, ‖T.diff q e‖ < 4 * u := fun e he => (hq e he).trans_lt (by linarith)
  have hc : ContinuousOn (F o P J) {q | T.Short u J q} := by
    intro q hq
    exact (continuousAt_rclike q r _ (hF.smooth o P J q (hshort q hq))).continuousWithinAt
  have hm := hc.measurable_piecewise (g := fun _ => (0 : 𝕜))
    continuous_const.continuousOn (measurable_short T u J)
  refine ⟨hm, max δ 0, fun q => ?_⟩
  change ‖(if T.Short u J q then F o P J q else 0)‖ ≤ max δ 0
  split_ifs with hq
  · exact (smoothTerm_budget T hF hu hs o P J q hq).trans (le_max_left _ _)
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

private theorem rootRows_budget {ε : EdgeCoef} {c B : ℝ}
    (hc : 0 ≤ c) (he : ε.DistLe 0 c B) (μ : Fin 2) (A : Finset (Site 0 0)) :
    ∑ y ∈ A, ∑ ν, |ε (toLattice y) μ ν| ≤ B := by
  classical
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

private theorem summable_rootRows {ε : EdgeCoef} {c B : ℝ}
    (hc : 0 ≤ c) (he : ε.DistLe 0 c B) (μ : Fin 2) :
    Summable fun y : Site 0 0 => ∑ ν, |ε (toLattice y) μ ν| :=
  summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (rootRows_budget hc he μ)

private theorem BoundedMeasurable.add {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [SeminormedAddCommGroup E] [MeasurableAdd₂ E] {f g : α → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', D, hD⟩ := hg
  exact ⟨hm.add hm', C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem bounded_coverSum {K : WeightFamily ℂ n G} (u : ℝ)
    (hK : ∀ P J, BoundedMeasurable (K P J)) :
    BoundedMeasurable (T.coverSum K u) := by
  classical
  unfold Periods.coverSum
  simp_rw [Finset.sum_filter]
  apply BoundedMeasurable.sum
  intro Γ _
  apply BoundedMeasurable.ite (bounded_coverTest T u Γ) _ (BoundedMeasurable.const 0)
  apply BoundedMeasurable.prod
  intro α _
  exact hK _ _

omit [Fintype G] in
private theorem bounded_coverTerm {K : WeightFamily ℂ n G} {M : ℕ} {u s κ : ℝ}
    (hK : K.IsRegular T M u s κ) (P : Finset G) (J : Finset (EdgeOf G)) :
    BoundedMeasurable (K P J) := by
  obtain ⟨N, hN, _⟩ := hK.bound
  exact ⟨hK.measurable _ _, N _ _, hN _ _⟩

private theorem bounded_terminal {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (i : ℕ) (b u c B c₀ d R : ℝ)
    (ε : ℕ → EdgeCoef) (a : PolyCoef) (e : CountRemainder n G)
    (M : ℕ) (δ ω w : ℝ) (σ : ℕ → ℕ → ℝ) (hc : 0 ≤ c) (hu : 0 < u)
    (he : (ε i).DistLe 0 c B) (ha : CoefBound a σ B)
    (hAd : e.IsAdmissible T turnCodes 8 M u 64 (2 * δ) (2 * ω) w) :
    BoundedMeasurable (T.densityForm (StepGeometry.ofRoots c₀ d R ε)
      i turnCodes b u a (0 : ℂ) e.smooth e.cover) := by
  classical
  let S := StepGeometry.ofRoots c₀ d R ε
  have hs (μ : Fin 2) : Summable fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν| :=
    summable_rootRows hc he μ
  have he := (bounded_energy (n := n) T S i u hs).pair (bounded_polySum T turnCodes b u ha)
  have he' : BoundedMeasurable (fun q : Config G n =>
      (Real.exp (-b * T.energy S i u q - T.polySum turnCodes a b u q) : ℂ)) :=
    he.comp_continuous (g := fun v : ℝ × ℝ => (Real.exp (-b * v.1 - v.2) : ℂ))
      (Complex.continuous_ofReal.comp (by fun_prop))
  have hf : BoundedMeasurable (fun q => ∑ o, ∑ P, ∑ J,
      if T.Short u J q then e.smooth o P J q else 0) := by
    apply BoundedMeasurable.sum
    intro o _
    apply BoundedMeasurable.sum
    intro P _
    apply BoundedMeasurable.sum
    intro J _
    have h := (bounded_smoothTerm T hAd.2.1 hu (by norm_num) o P J).add
      (bounded_smoothTerm T hAd.2.2.1 hu (by norm_num) o P J)
    convert h using 1
    funext q
    split_ifs <;> simp [CountRemainder.smooth]
  have hf' := hf.comp_continuous (g := fun z : ℂ => NormedSpace.exp (-z))
    (NormedSpace.exp_continuous.comp continuous_neg)
  have hk : BoundedMeasurable (T.coverSum e.cover u) :=
    bounded_coverSum T u fun P J => (bounded_coverTerm T hAd.2.2.2.1 P J).add
      (bounded_coverTerm T hAd.2.2.2.2.1 P J)
  obtain ⟨hm, C, hC⟩ := (he'.mul hf').mul hk
  refine ⟨?_, C, ?_⟩
  · unfold Periods.densityForm
    simp only [zero_mul, zero_sub]
    exact hm
  · intro q
    unfold Periods.densityForm
    simp only [zero_mul, zero_sub]
    exact hC q

private theorem integrable_terminal {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (i : ℕ) (b u c B c₀ d R : ℝ)
    (ε : ℕ → EdgeCoef) (a : PolyCoef) (e : CountRemainder n G)
    (M : ℕ) (δ ω w : ℝ) (σ : ℕ → ℕ → ℝ) (hc : 0 ≤ c) (hu : 0 < u)
    (he : (ε i).DistLe 0 c B) (ha : CoefBound a σ B)
    (hAd : e.IsAdmissible T turnCodes 8 M u 64 (2 * δ) (2 * ω) w) :
    Integrable (fun q => (T.densityForm (StepGeometry.ofRoots c₀ d R ε)
      i turnCodes b u a (0 : ℂ) e.smooth e.cover q).re) (productUnif G n) := by
  obtain ⟨hm, C, hC⟩ := bounded_terminal T i b u c B c₀ d R ε a e M δ ω w σ hc hu he ha hAd
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif sphUnif; infer_instance
  refine Integrable.of_bound (Complex.continuous_re.measurable.comp hm).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun q => ?_)
  exact (Complex.abs_re_le_norm _).trans (hC q)

omit [Fintype G] in
private theorem apply_budget (T : Periods G) {ε : ℕ → EdgeCoef} {i : ℕ}
    {c B c₀ d R : ℝ} (hc : 0 ≤ c) (he : (ε i).DistLe 0 c B)
    (q : Config G n) (e : Bond 0) :
    ‖(StepGeometry.ofRoots c₀ d R ε).apply i (bondDiff (T.extend q)) e‖ ≤ 2 * B := by
  let S := StepGeometry.ofRoots c₀ d R ε
  let w (y : Site 0 0) := ∑ ν, |ε i (toLattice y) e.2 ν|
  let f (y : Site 0 0) := ∑ ν, S.edge i y e.2 ν • bondDiff (T.extend q) (e.1 + y, ν)
  have hs : Summable w := summable_rootRows hc he e.2
  have hbound (y : Site 0 0) : ‖f y‖ ≤ w y * 2 := by
    refine (norm_sum_le _ _).trans ?_
    dsimp only [w]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ν _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_planeDiff T q _) (abs_nonneg _)
  have hsf := (hs.mul_right 2).of_nonneg_of_le (fun y => norm_nonneg (f y)) hbound
  change ‖∑' y, f y‖ ≤ _
  calc
    _ ≤ ∑' y, ‖f y‖ := norm_tsum_le_tsum_norm hsf
    _ ≤ ∑' y, w y * 2 := hsf.tsum_mono (hs.mul_right 2) hbound
    _ = (∑' y, w y) * 2 := tsum_mul_right
    _ ≤ B * 2 := mul_le_mul_of_nonneg_right (hs.tsum_le_of_sum_le
      (rootRows_budget hc he e.2)) (by norm_num)
    _ = 2 * B := mul_comm _ _

private theorem energy_budget (T : Periods G) {ε : ℕ → EdgeCoef} {i : ℕ}
    {c B c₀ d R u : ℝ} (hc : 0 ≤ c) (he : (ε i).DistLe 0 c B)
    (_hB : 0 ≤ B) (hc₀ : 0 ≤ c₀) (hd : 0 ≤ d) (hu : 0 ≤ u) (q : Config G n) :
    T.energy (StepGeometry.ofRoots c₀ d R ε) i u q ≤
      ∑ _ : EdgeOf G, (2 * c₀ + 2 * d * u + (2 * B)^2 / 2) := by
  classical
  unfold Periods.energy
  apply Finset.sum_le_sum
  intro e _
  have hdiff : ‖T.diff q e‖ ≤ 2 := by
    unfold Periods.diff
    exact (norm_sub_le _ _).trans (by norm_num [norm_eq_of_mem_sphere])
  have hroot := apply_budget T hc he q (T.liftBond e)
    (c₀ := c₀) (d := d) (R := R)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hroot 2
  simp only [StepGeometry.ofRoots] at hsq ⊢
  unfold surrogate Periods.mask
  split_ifs <;>
    nlinarith [sq_nonneg ‖T.diff q e‖,
      mul_nonneg (sub_nonneg.mpr hdiff) (norm_nonneg (T.diff q e)),
      mul_nonneg (sub_nonneg.mpr hdiff) (mul_nonneg hd hu),
      mul_nonneg hc₀ (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)),
      mul_nonneg hd hu, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) _hB]

private theorem polyPower_budget {b bmin bmax : ℝ} (hbmin : 0 < bmin)
    (hb : bmin ≤ b) (hb' : b ≤ bmax) {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    |b ^ ((p.2 : ℤ) - p.1)| ≤ 1 + bmax + bmin⁻¹ := by
  have hbpos := hbmin.trans_le hb
  have hi := (inv_le_inv₀ hbpos hbmin).2 hb
  have hbmax := hbpos.trans_le hb'
  have hbi : 0 ≤ bmin⁻¹ := by positivity
  simp [polyOrders] at hp
  rcases hp with h | h | h | h | h <;> subst p <;>
    norm_num [zpow_neg, abs_of_nonneg hbpos.le, abs_of_nonneg (inv_nonneg.mpr hbpos.le)] <;>
    linarith

private theorem poly_budget (sym : Finset (Bool × Bool × Bool)) (u : ℝ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {B b bmin bmax : ℝ}
    (ha : CoefBound a σ B) (_hB : 0 ≤ B) (hbmin : 0 < bmin) (hb : bmin ≤ b)
    (hb' : b ≤ bmax) (q : Config G n) :
    ‖T.polySum sym a b u q‖ ≤
      ∑ _ ∈ polyOrders, (1 + bmax + bmin⁻¹) * ∑ _ : G, B := by
  classical
  unfold Periods.polySum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_mul, Real.norm_eq_abs (b ^ _)]
  refine mul_le_mul (polyPower_budget hbmin hb hb' hp) ?_ (norm_nonneg _) ?_
  · exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun o _ => polyAnchor_budget T sym u ha p hp o q)
  · have hbmax := hbmin.trans_le (hb.trans hb')
    positivity

private theorem smooth_budget {e : CountRemainder n G} {M : ℕ} {u δ ω w : ℝ}
    (hAd : e.IsAdmissible T turnCodes 8 M u 64 (2 * δ) (2 * ω) w)
    (hu : 0 < u) (hδ : 0 ≤ δ) (q : Config G n) :
    ‖∑ o, ∑ P, ∑ X, if T.Short u X q then e.smooth o P X q else 0‖ ≤
      ∑ _ : G, ∑ _ : Finset G, ∑ _ : Finset (EdgeOf G), (4 * δ) := by
  classical
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  split_ifs with hq
  · unfold CountRemainder.smooth
    have hf := smoothTerm_budget T hAd.2.1 hu (by norm_num) o P X q hq
    have hp := smoothTerm_budget T hAd.2.2.1 hu (by norm_num) o P X q hq
    exact (norm_add_le _ _).trans (by linarith)
  · simp
    positivity

private def shortCap (T : Periods G) (u : ℝ) : Set (Config G n) :=
    ⋂ e : EdgeOf G, {q | ‖T.diff q e‖ < u}

private theorem shortCap_open (T : Periods G) (u : ℝ) :
    IsOpen (shortCap (n := n) T u) :=
  isOpen_iInter_of_finite fun e => isOpen_lt (continuous_diff T e).norm continuous_const

private theorem shortCap_pos (T : Periods G) {u : ℝ} (hu : 0 < u) (hn : 0 < n) :
    0 < (productUnif G n).real (shortCap T u) := by
  let x : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖PiLp.single 2 (β := fun _ : Fin n => ℝ) ⟨0, hn⟩ (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]
    norm_num⟩
  have hnon : (shortCap (n := n) T u).Nonempty := by
    refine ⟨fun _ => x, ?_⟩
    simp [shortCap, Periods.diff, hu]
  let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  let : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif; infer_instance
  let : (productUnif G n).IsOpenPosMeasure := by
    unfold productUnif
    exact Measure.pi.isOpenPosMeasure _
  exact ENNReal.toReal_pos
    ((shortCap_open T u).measure_pos (productUnif G n) hnon).ne' (measure_ne_top _ _)

private theorem cover_on_short (T : Periods G) (K : WeightFamily ℂ n G) (u : ℝ)
    (q : Config G n) (hq : q ∈ shortCap T u) :
    T.coverSum K u q = 1 := by
  classical
  have hD : Finset.univ.filter (fun e => u < ‖T.diff q e‖) = ∅ := by
    ext e
    have he := Set.mem_iInter.mp hq e
    simp only [Set.mem_ofPred_eq] at he
    simp [not_lt_of_ge he.le]
  have hΓ (Γ : Finset (Finset G × Finset (EdgeOf G))) :
      IsSignedCover (∅ : Finset (EdgeOf G)) Γ ↔ Γ = ∅ := by
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro α hα
      obtain ⟨e, he⟩ := h.2.1 α hα
      have hempty := (h.2.2 e).2 ⟨α, hα, he⟩
      simp at hempty
    · rintro rfl
      simp [IsSignedCover]
  unfold Periods.coverSum
  rw [hD]
  have hfilter : (Finset.univ.filter (IsSignedCover (∅ : Finset (EdgeOf G)))) =
      ({∅} : Finset (Finset (Finset G × Finset (EdgeOf G)))) := by
    ext Γ
    simp [hΓ]
  rw [hfilter]
  simp

private noncomputable def exponentBudget (G : Type) [Fintype G]
    (bmin bmax B c₀ d u δ : ℝ) : ℝ :=
  bmax * (∑ _ : EdgeOf G, (2 * c₀ + 2 * d * u + (2 * B)^2 / 2)) +
    (∑ _ ∈ polyOrders, (1 + bmax + bmin⁻¹) * ∑ _ : G, B) +
    ∑ _ : G, ∑ _ : Finset G, ∑ _ : Finset (EdgeOf G), (4 * δ)

private theorem density_on_short (T : Periods G) {ε : ℕ → EdgeCoef} {i : ℕ}
    {c B c₀ d R u b bmin bmax : ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ}
    {e : CountRemainder n G} {M : ℕ} {δ ω w : ℝ}
    (hc : 0 ≤ c) (he : (ε i).DistLe 0 c B) (hB : 0 ≤ B) (hc₀ : 0 ≤ c₀)
    (hd : 0 ≤ d) (hu : 0 < u) (hbmin : 0 < bmin) (hb : bmin ≤ b) (hb' : b ≤ bmax)
    (ha : CoefBound a σ B)
    (hAd : e.IsAdmissible T turnCodes 8 M u 64 (2 * δ) (2 * ω) w) (hδ : 0 ≤ δ)
    (q : Config G n) (hq : q ∈ shortCap T u) :
    Real.exp (-exponentBudget G bmin bmax B c₀ d u δ) ≤
      ‖T.densityForm (StepGeometry.ofRoots c₀ d R ε)
        i turnCodes b u a (0 : ℂ) e.smooth e.cover q‖ := by
  classical
  have hE := energy_budget T hc he hB hc₀ hd hu.le q (R := R)
  have hP := poly_budget T turnCodes u ha hB hbmin hb hb' q
  have hF := smooth_budget T hAd hu hδ q
  have hbpos := hbmin.trans_le hb
  have hprod := (mul_le_mul_of_nonneg_left hE hbpos.le).trans
    (mul_le_mul_of_nonneg_right hb' (by positivity))
  have hpoly := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hP)
  have hsmooth := (Complex.re_le_norm _).trans hF
  unfold Periods.densityForm
  rw [cover_on_short T e.cover u q hq, mul_one, zero_mul, zero_sub,
    ← Complex.exp_eq_exp_ℂ, Complex.norm_mul]
  change _ ≤ ‖(Real.exp (-b * T.energy (StepGeometry.ofRoots c₀ d R ε) i u q -
    T.polySum turnCodes a b u q) : ℂ)‖ * ‖Complex.exp
      (-(∑ o, ∑ P, ∑ X, if T.Short u X q then e.smooth o P X q else 0))‖
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
    Complex.neg_re, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold exponentBudget
  linarith only [hprod, hpoly, hsmooth]

private theorem shortCap_integral {f : Config G n → ℂ} {T : Periods G} {u C : ℝ}
    (hInt : Integrable (fun q => (f q).re) (productUnif G n))
    (hReal : ∀ q, (f q).im = 0 ∧ 0 ≤ (f q).re)
    (hcap : ∀ q ∈ shortCap T u, Real.exp (-C) ≤ ‖f q‖) :
    (productUnif G n).real (shortCap T u) * Real.exp (-C) ≤
      ∫ q, (f q).re ∂productUnif G n := by
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif sphUnif; infer_instance
  have hm := (shortCap_open (n := n) T u).measurableSet
  let g : Config G n → ℝ := (shortCap T u).indicator (fun _ => Real.exp (-C))
  have hgi : Integrable g (productUnif G n) := (integrable_const _).indicator hm
  have hle : g ≤ fun q => (f q).re := by
    intro q
    by_cases hq : q ∈ shortCap T u
    · have hz : (↑(f q).re : ℂ) = f q := by
        simpa [(hReal q).1] using Complex.re_add_im (f q)
      have hnorm : ‖f q‖ = (f q).re := by
        calc
          ‖f q‖ = ‖(↑(f q).re : ℂ)‖ := congrArg norm hz.symm
          _ = (f q).re := Complex.norm_of_nonneg (hReal q).2
      simpa only [g, Set.indicator_of_mem hq, hnorm] using hcap q hq
    · simpa only [g, Set.indicator_of_notMem hq] using (hReal q).2
  have h := integral_mono hgi hInt hle
  rwa [show g = (shortCap T u).indicator (fun _ => Real.exp (-C)) from rfl,
    integral_indicator hm, setIntegral_const, smul_eq_mul] at h

end CountTerminalIntegrable

theorem CountTerminalIntegrable.proof : CountTerminalIntegrable.Stmt := by
  intro n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  refine ⟨1, one_pos, ?_⟩
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' dist hfin f f' hReal
  exact ⟨CountTerminalIntegrable.integrable_terminal U i b u c B c₀ d R ε a e M δ ω w σ
    hc.le hu he ha hAd, CountTerminalIntegrable.integrable_terminal U i b u c B c₀ d R
    ε' a' e' M δ ω w σ hc.le hu he' ha' hAd'⟩

theorem CountTerminalCap.proof : CountTerminalCap.Stmt := by
  intro hI n hn G _ _ U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  classical
  let C := CountTerminalIntegrable.exponentBudget G bmin bmax B c₀ d u δ
  let cap := (productUnif G n).real (CountTerminalIntegrable.shortCap U u) * Real.exp (-C)
  have hcap : 0 < cap := mul_pos (CountTerminalIntegrable.shortCap_pos U hu (by omega))
    (Real.exp_pos _)
  refine ⟨cap, hcap, ?_⟩
  obtain ⟨K, hK, hI⟩ := hI n hn G U w hw hlong M u δ ω c B d R c₀ bmin bmax σ
    hM hu hδ hω hc hB hd hR hc₀ hb hb'
  intro b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' dist hfin f f' hReal
  have hi := hI b hb₁ hb₂ i ε ε' a a' e e' t ht he he' hee ha ha' haa hAd hAd' hfin hReal
  refine ⟨CountTerminalIntegrable.shortCap_integral hi.1 (fun q => ⟨(hReal q).1,
    (hReal q).2.2.1⟩) ?_, CountTerminalIntegrable.shortCap_integral hi.2
    (fun q => ⟨(hReal q).2.1, (hReal q).2.2.2⟩) ?_⟩
  · intro q hq
    exact CountTerminalIntegrable.density_on_short U hc.le he hB.le hc₀.le hd.le hu hb
      hb₁ hb₂ ha hAd hδ.le q hq
  · intro q hq
    exact CountTerminalIntegrable.density_on_short U hc.le he' hB.le hc₀.le hd.le hu hb
      hb₁ hb₂ ha' hAd' hδ.le q hq

end SigmaModel

