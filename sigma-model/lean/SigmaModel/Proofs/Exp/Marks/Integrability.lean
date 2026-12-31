module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude

/-!
# Integrability for MarkExpansion

The bounded measurable physical integrands in the finite sum of L1494–L1499.
-/

public section

open MeasureTheory
open scoped Topology

namespace SigmaModel.ExpMarks

private def BoundedMeasurable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Norm E] (f : Ω → E) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private theorem BoundedMeasurable.of_continuous {Ω E : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (h : Continuous f) : BoundedMeasurable f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable, C, fun x => hC x (Set.mem_univ _)⟩

private theorem BoundedMeasurable.finsetSum {Ω E ι : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (s : Finset ι) {f : ι → Ω → E} (h : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  choose C hC using fun i (hi : i ∈ s) => (h i hi).2
  let B (i : ι) := if hi : i ∈ s then C i hi else 0
  refine ⟨Finset.measurable_sum s (fun i hi => (h i hi).1), ∑ i ∈ s, B i, fun x => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by simpa [B, hi] using hC i hi x)

private theorem BoundedMeasurable.add {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {f g : Ω → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem BoundedMeasurable.mul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedRing E] [MeasurableSpace E] [MeasurableMul₂ E] {f g : Ω → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.mul hg.1, max C 0 * max D 0, fun x => (norm_mul_le _ _).trans
    (mul_le_mul ((hC x).trans (le_max_left _ _)) ((hD x).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))⟩

private theorem BoundedMeasurable.finsetProd {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedCommRing E] [MeasurableSpace E] [MeasurableMul₂ E]
    (s : Finset ι) {f : ι → Ω → E} (h : ∀ i ∈ s, BoundedMeasurable (f i)) :
    BoundedMeasurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simpa only [Finset.prod_empty] using measurable_const (a := (1 : E)),
      ‖(1 : E)‖, by simp only [Finset.prod_empty, le_refl, implies_true]⟩
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem BoundedMeasurable.tsum {Ω E ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : ι → Ω → E}
    (hm : ∀ i, Measurable (f i)) {B : ι → ℝ} (hB : Summable B)
    (hle : ∀ i x, ‖f i x‖ ≤ B i) :
    BoundedMeasurable (fun x => ∑' i, f i x) := by
  exact ⟨Measurable.tsum hm, ∑' i, B i, fun x => norm_tsum_le_tsum_norm
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i x)) |>.trans
    (Summable.tsum_le_tsum (fun i => hle i x)
      (hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i x)) hB)⟩

private theorem BoundedMeasurable.comp_continuous {Ω E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {f : Ω → E} {g : E → F} (hf : BoundedMeasurable f) (hg : Continuous g) :
    BoundedMeasurable (g ∘ f) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨hg.measurable.comp hf.1, D, fun x => hD _ (by simpa [Metric.mem_closedBall] using hC x)⟩

private theorem BoundedMeasurable.ite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Norm E] {p : Ω → Prop} [DecidablePred p] {f g : Ω → E}
    (hp : MeasurableSet {x | p x}) (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => if p x then f x else g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.ite hp hg.1, max C D, fun x => ?_⟩
  dsimp only
  split
  · exact (hC x).trans (le_max_left _ _)
  · exact (hD x).trans (le_max_right _ _)

section Density

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
  {𝕜 : Type} [RCLike 𝕜] (T : Periods G)

omit [AddCommGroup G] [Fintype G] in
private theorem continuous_spin (x : G) : Continuous (fun q : Config G n => (q x : Amb n)) :=
  continuous_subtype_val.comp (continuous_apply x)

omit [Fintype G] in
private theorem continuous_diff (e : EdgeOf G) : Continuous (fun q : Config G n => T.diff q e) :=
  (continuous_spin (T.tip e)).sub (continuous_spin e.1)

omit [Fintype G] in
private theorem continuous_planeDiff (e : Bond 0) :
    Continuous (fun q : Config G n => bondDiff (T.extend q) e) :=
  (continuous_spin (T.proj (toLattice e.tip))).sub (continuous_spin (T.proj (toLattice e.1)))

private theorem shortSet_measurable (u : ℝ) (J : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | T.Short u J q} := by
  rw [show {q : Config G n | T.Short u J q} = ⋂ e : J, {q | ‖T.diff q e‖ ≤ u} by
    ext q
    simp [Periods.Short]]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (continuous_diff T e).norm.measurable measurable_const

private theorem bounded_row (S : StepGeometry) (i : ℕ) (e : Bond 0)
    (hr : Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 e.2 p.2|) :
    BoundedMeasurable (fun q : Config G n => S.apply i (bondDiff (T.extend q)) e) := by
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  let f (y : Site 0 0) (q : Config G n) :=
    ∑ ν : Fin 2, S.edge i y e.2 ν • bondDiff (T.extend q) (e.1 + y, ν)
  let B (y : Site 0 0) := ∑ ν : Fin 2, 2 * |S.edge i y e.2 ν|
  have hs (ν : Fin 2) : Summable (fun y : Site 0 0 => |S.edge i y e.2 ν|) :=
    hr.comp_injective (show Function.Injective (fun y : Site 0 0 => (y, ν)) from
      fun _ _ h => congrArg Prod.fst h)
  have hB : Summable B := summable_sum fun ν _ => (hs ν).mul_left 2
  have hmeas (y : Site 0 0) : Measurable (f y) := by
    have hcont (ν : Fin 2) :
        Continuous (fun q : Config G n => S.edge i y e.2 ν • bondDiff (T.extend q) (e.1 + y, ν)) :=
      (show Continuous (fun _ : Config G n => S.edge i y e.2 ν) from
        continuous_const).smul (continuous_planeDiff T (e.1 + y, ν))
    exact (continuous_finsetSum Finset.univ (fun ν _ => hcont ν)).measurable
  have hdiff (q : Config G n) (d : Bond 0) : ‖bondDiff (T.extend q) d‖ ≤ 2 := by
    unfold bondDiff
    calc
      _ ≤ ‖(T.extend q d.tip : Amb n)‖ + ‖(T.extend q d.1 : Amb n)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  have hle (y : Site 0 0) (q : Config G n) : ‖f y q‖ ≤ B y := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hdiff q _) (abs_nonneg _)
  exact BoundedMeasurable.tsum hmeas hB hle

private theorem bounded_energy (S : StepGeometry) (i : ℕ) (u : ℝ)
    (hr : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 μ p.2|) :
    BoundedMeasurable (T.energy (n := n) S i u) := by
  classical
  refine BoundedMeasurable.finsetSum _ fun e _ => ?_
  let chord := fun q : Config G n => ‖T.diff q e‖
  have hc : Continuous chord := (continuous_diff T e).norm
  have hs : BoundedMeasurable (fun q => surrogate S.c₀ S.dStar u (chord q)) := by
    unfold surrogate
    exact BoundedMeasurable.ite (measurableSet_le hc.measurable measurable_const)
      (.of_continuous ((continuous_const.mul (hc.pow 2)).div_const 2))
      (.of_continuous (continuous_const.mul hc))
  have hm : BoundedMeasurable (T.mask (n := n) S.rStar u · e) := by
    unfold Periods.mask
    apply BoundedMeasurable.ite
    · let : Countable (Bond 0) := inferInstanceAs (Countable ((ℤ × ℤ) × Fin 2))
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun f =>
        measurableSet_le (continuous_planeDiff T f).norm.measurable measurable_const
    · exact .of_continuous continuous_const
    · exact .of_continuous continuous_const
  have hrow := bounded_row (n := n) T S i (T.liftBond e) (hr e.2)
  have ht := hrow.comp_continuous
    (g := fun v => ‖v‖ ^ 2 / 2) ((continuous_norm.pow 2).div_const 2)
  exact hs.add (hm.mul ht)

omit [AddCommGroup G] in
private theorem continuousAt_of_rotations {r : ℕ} {f : Config G n → ℝ} (q : Config G n)
    (hf : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    ContinuousAt f q := by
  classical
  let read (p : G → Amb n) : Config G n := fun x =>
    if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x
  have hread (p : Config G n) : read (Bg.ambientConfig p) = p := by
    funext x
    simp [read, Bg.ambientConfig]
  let g := (f ∘ read) ∘ Bg.moveSpins (fun _ : G => 1) q
  have hg : ContinuousAt g 0 := ((AmbientSmooth.proof r (fun _ : G => 1) q (f ∘ read)
    (fun _ => one_pos)).2 (fun m A => by
      change ContDiffAt ℝ r (fun z => f (read (Bg.ambientConfig (rotateSpins A z q)))) 0
      simpa only [hread] using hf m A)).continuousAt
  let t (p : Config G n) := Bg.ambientConfig p - Bg.ambientConfig q
  have ht : Continuous t := (continuous_pi fun x => continuous_spin x).sub continuous_const
  have htq : t q = 0 := sub_self _
  have he (p : Config G n) : Bg.moveSpins (fun _ : G => 1) q (t p) = Bg.ambientConfig p := by
    funext x
    simp [Bg.moveSpins, Bg.normalizeVector, t, Bg.ambientConfig]
  have hcomp : ContinuousAt (g ∘ t) q := hg.comp_of_eq ht.continuousAt htq
  simpa only [Function.comp_def, g, he, hread] using hcomp

omit [Fintype G] in
private theorem smooth_value_bound {r : ℕ} {u N : ℝ} {o : G} {J : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} (hf : T.JetLe r u o J f N) (hu : 0 < u)
    {q : Config G n} (hq : T.Short u J q) : ‖f q‖ ≤ N := by
  obtain ⟨c, hc, hj⟩ := hf
  have hz m (hm : m ≤ r) := hj m hm q (fun e he => (hq e he).trans_lt (by linarith)) 0
    (fun j x v => by
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
      positivity)
  have hval := hz 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at hval
  have he (z : Fin 0 → ℝ) : rotateSpins (0 : Fin 0 → G → Skew n) z q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  simp only [he] at hval
  exact hval.trans ((Finset.single_le_sum
    (fun j hj => (norm_nonneg _).trans (hz j (by simpa using hj)))
    (show 0 ∈ Finset.range (r + 1) by simp)).trans hc)

open Classical in
private theorem bounded_smooth {r M : ℕ} {u δ : ℝ} {F : TermFamily 𝕜 n G}
    (hF : F.IsRegular T r M u 32 δ) (hu : 0 < u) (o : G) (P : Finset G)
    (J : Finset (EdgeOf G)) :
    BoundedMeasurable (fun q => if T.Short u J q then F o P J q else 0) := by
  classical
  obtain ⟨N, hN, _⟩ := hF.bound
  have hc : ContinuousOn (F o P J) {q | T.Short u J q} := by
    intro q hq
    have hs : ∀ e ∈ J, ‖T.diff q e‖ < 4 * u :=
      fun e he => (hq e he).trans_lt (by linarith)
    have hre := continuousAt_of_rotations q (r := r) (f := fun p => RCLike.re (F o P J p))
      (fun m A => (RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hF.smooth o P J q hs m A))
    have him := continuousAt_of_rotations q (r := r) (f := fun p => RCLike.im (F o P J p))
      (fun m A => (RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hF.smooth o P J q hs m A))
    have hcast : Continuous (fun t : ℝ => (t : 𝕜)) := RCLike.continuous_ofReal
    have h := (hcast.continuousAt.comp hre).add
      ((hcast.continuousAt.comp him).mul (continuousAt_const (y := (RCLike.I : 𝕜))))
    change ContinuousAt (fun p => (RCLike.re (F o P J p) : 𝕜) +
      (RCLike.im (F o P J p) : 𝕜) * RCLike.I) q at h
    simpa only [RCLike.re_add_im] using h.continuousWithinAt
  refine ⟨hc.measurable_piecewise continuous_const.continuousOn (shortSet_measurable T u J),
    max (N o P J) 0, fun q => ?_⟩
  dsimp only
  split_ifs with hq
  · exact (smooth_value_bound T (hN o P J) hu hq).trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right (N o P J) (0 : ℝ)

omit [Fintype G] in
private theorem continuous_polyTerm (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) (o : G) :
    Continuous (fun q : Config G n => polyTermOn sym r (toPlane (T.lift o)) (T.extend q)) := by
  let x := toPlane (T.lift o)
  have ht (y : Site 0 0) : Continuous (fun q : Config G n => tangAt (T.extend q) x y) := by
    unfold tangAt tang Periods.extend
    let cx := continuous_spin (n := n) (T.proj (toLattice x))
    let cy := continuous_spin (n := n) (T.proj (toLattice y))
    exact cy.sub ((cx.inner (𝕜 := ℝ) cy).smul cx)
  have hu : Continuous (fun q : Config G n => unitSquare (T.extend q) x) := by
    unfold unitSquare
    exact (continuous_finsetSum _ fun i _ =>
      (((ht _).norm.pow 2).add ((ht _).norm.pow 2))).div_const 4
  unfold polyTermOn
  apply Continuous.sub
  · exact (continuous_finsetSum _ fun g _ => continuous_finsetProd _ fun i _ =>
      (ht _).inner (ht _)).div_const _
  · split_ifs
    · exact continuous_const.mul hu
    · exact continuous_const

private theorem bounded_polySum (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (b u : ℝ) :
    BoundedMeasurable (T.polySum (n := n) sym a b u) := by
  classical
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  refine BoundedMeasurable.finsetSum _ fun p hp => ?_
  apply BoundedMeasurable.mul (.of_continuous continuous_const)
  refine BoundedMeasurable.finsetSum _ fun o _ => ?_
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) := |a p.1 p.2 r| * LocSiteSums.displacementFactor r ^ 3
  have hW : Summable W := by
    refine summable_of_sum_le (c := C) (fun r => ?_) fun s => ?_
    · have := LocSiteSums.displacement_one_le r
      positivity
    · refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 s)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (LocSiteSums.displacement_cubed_le r (ha p hp).1.le).trans
      apply le_add_of_nonneg_right
      split <;> positivity
  apply BoundedMeasurable.tsum (B := fun r => 2 * W r) (hB := hW.mul_left 2)
  · intro r
    refine measurable_const.mul (Measurable.ite ?_ (continuous_polyTerm T sym r o).measurable
      measurable_const)
    rw [show {q : Config G n | IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)} =
        ⋂ e : polyGraphOn sym r (toPlane (T.lift o)), {q | ‖bondDiff (T.extend q) e.val‖ ≤ u} by
      ext q
      simp [IsShort]]
    exact MeasurableSet.iInter fun e =>
      measurableSet_le (continuous_planeDiff T e).norm.measurable measurable_const
  · intro r q
    have hdisp := LocSiteSums.displacement_one_le r
    dsimp only [W]
    rw [norm_mul, Real.norm_eq_abs, mul_left_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs
    · rw [Real.norm_eq_abs]
      exact (LocSiteSums.polyTermOn_bound sym r _ _).trans <|
        mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using pow_le_pow_right₀ hdisp (by decide : 1 ≤ 3)) (by norm_num)
    · rw [norm_zero]
      positivity

end Density

section Tests

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  [Fintype G] (X : StepOn 𝕜 n G G')

omit [Fintype G] in
private theorem continuous_mean (Y : G') :
    Continuous (fun q : Config G n => X.g.mean
      (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))) := by
  unfold StepGrid.mean
  exact continuous_finsetSum _ fun k _ =>
    (show Continuous (fun _ : Config G n => X.g.weight k) from
      continuous_const).smul (continuous_spin (X.T.siteOf X.g X.T' Y k))

private theorem bounded_chosen (A : G' → Option Lattice) (Y : G') :
    BoundedMeasurable (fun q => X.chosen A q Y) := by
  unfold StepOn.chosen
  cases A Y with
  | some k => exact .of_continuous (continuous_spin _)
  | none =>
    have hm := (continuous_mean X Y).measurable
    refine ⟨hm.norm.inv.smul hm, 1, fun q => ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]

private theorem bounded_blockSq (V : Config G' n) (A : G' → Option Lattice) (Y : G') :
    BoundedMeasurable (fun q => ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) :=
  (bounded_chosen X A Y).comp_continuous
    (g := fun x => ‖(V Y : Amb n) - x‖ ^ 2) ((continuous_const.sub continuous_id).norm.pow 2)

omit [Fintype G] in
private theorem continuous_choiceWeight (A : G' → Option Lattice) (Y : G') :
    Continuous (fun q => X.choiceWeight A q Y) := by
  have hc := Bg.SelectorFlatDeriv.proof.1.continuous.comp (continuous_mean X Y).norm
  unfold StepOn.choiceWeight
  cases A Y with
  | none => exact hc
  | some k => exact (continuous_const.sub hc).mul continuous_const

private theorem continuous_descendingCutoff (a b : ℝ) :
    Continuous (Bg.descendingCutoff a b) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _))

private theorem bounded_allTests (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => X.allTests ⟨B, m, V, q⟩ act A) := by
  classical
  unfold StepOn.allTests
  dsimp only
  apply BoundedMeasurable.mul
  · refine BoundedMeasurable.finsetProd (X.edges B) fun e _ => ?_
    let p := fun q : Config G n => X.profile q V (X.chosen A q) (Sum.inl e)
    have hp : Continuous p :=
      (continuous_descendingCutoff _ _).comp ((continuous_diff X.T e).norm.pow 2)
    change BoundedMeasurable (fun q => if Sum.inl e ∈ m then (1 - p q) *
      (if (e ∈ act ↔ X.u < ‖X.T.diff q e‖) then 1 else 0) else p q)
    by_cases h : Sum.inl e ∈ m
    · simp only [h, ite_true]
      apply BoundedMeasurable.mul (.of_continuous (continuous_const.sub hp))
      have hd := measurableSet_lt (measurable_const (a := X.u))
        (continuous_diff X.T (n := n) e).norm.measurable
      have htest : MeasurableSet {q : Config G n | e ∈ act ↔ X.u < ‖X.T.diff q e‖} := by
        by_cases hh : e ∈ act
        · simpa [hh] using hd
        · simpa [hh] using measurableSet_le
            (continuous_diff X.T (n := n) e).norm.measurable (measurable_const (a := X.u))
      exact BoundedMeasurable.ite htest (.of_continuous continuous_const)
        (.of_continuous continuous_const)
    · simpa only [h, ite_false] using BoundedMeasurable.of_continuous hp
  · refine BoundedMeasurable.finsetProd _ fun Y _ => ?_
    have hp : BoundedMeasurable
        (fun q => X.profile q V (X.chosen A q) (Sum.inr Y)) :=
      (bounded_blockSq X V A Y).comp_continuous (continuous_descendingCutoff _ _)
    apply BoundedMeasurable.mul _ (.of_continuous (continuous_choiceWeight X A Y))
    by_cases h : Sum.inr (Sum.inl Y) ∈ m <;> simp only [h, ite_true, ite_false]
    · exact hp.comp_continuous (continuous_const.sub continuous_id)
    · exact hp

/-- Each physical term of the pattern partition can be integrated separately. -/
theorem patternIntegrand_integrable [Fintype G'] {r : ℕ} {K δ κ : ℝ}
    (hD : DensityGuard X.S X.lvl X.sym X.b X.u X.poly) (hX : X.IsRegular r K δ κ true)
    (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice) :
    Integrable (X.patternIntegrand vol V m Γ A) (productUnif G n) := by
  classical
  obtain ⟨σ, C, hcoef⟩ := hD.coef
  have hE := bounded_energy (n := n) X.T X.S X.lvl X.u hD.rows
  have hP := bounded_polySum (n := n) X.T X.sym hcoef X.b X.u
  have hY : BoundedMeasurable (fun q => ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) :=
    BoundedMeasurable.finsetSum _ (fun Y _ => bounded_blockSq X V A Y)
  have hk : BoundedMeasurable (fun q =>
      -X.b * X.T.energy X.S X.lvl X.u q - X.T.polySum X.sym X.poly X.b X.u q -
        X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) := by
    simp only [sub_eq_add_neg, ← neg_mul]
    exact ((hE.comp_continuous (continuous_const.mul continuous_id)).add
      (hP.comp_continuous continuous_neg)).add
      (hY.comp_continuous (g := fun t => -(X.b / 2) * t) (continuous_const.mul continuous_id))
  have hf : BoundedMeasurable (fun q : Config G n =>
      ∑ o, ∑ P, ∑ J, if X.T.Short X.u J q then X.F o P J q else 0) :=
    BoundedMeasurable.finsetSum _ (fun o _ => BoundedMeasurable.finsetSum _ (fun P _ =>
      BoundedMeasurable.finsetSum _ (fun J _ => bounded_smooth X.T hX.smooth hD.threshold o P J)))
  have hs : BoundedMeasurable (fun q =>
      NormedSpace.exp (vol * Fintype.card G -
        ∑ o, ∑ P, ∑ J, if X.T.Short X.u J q then X.F o P J q else 0)) :=
    (hf.comp_continuous (continuous_const.sub continuous_id)).comp_continuous
      NormedSpace.exp_continuous
  have hK : BoundedMeasurable (fun q => ∏ α ∈ Γ, X.K α.1 α.2 q) := by
    obtain ⟨N, hN, _⟩ := hX.cover.bound
    exact BoundedMeasurable.finsetProd Γ fun α _ => ⟨hX.cover.measurable _ _, N _ _, hN _ _⟩
  have ht := bounded_allTests X Finset.univ m V (Γ.biUnion Prod.snd) A
  have hm : BoundedMeasurable (X.patternIntegrand vol V m Γ A) := by
    exact (((ht.mul (hk.comp_continuous Real.continuous_exp)).comp_continuous
      RCLike.continuous_ofReal).mul hs |>.mul hK).mul (.of_continuous continuous_const)
  let : IsFiniteMeasure (productUnif G n) := by unfold productUnif sphUnif; infer_instance
  obtain ⟨B, hB⟩ := hm.2
  exact Integrable.of_bound hm.1.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

end Tests

end SigmaModel.ExpMarks
