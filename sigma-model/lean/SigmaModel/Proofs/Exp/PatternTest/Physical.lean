module

public import SigmaModel.Statements.Exp.ProductStages
import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# Bounded physical integrands for FixedPatternTestBound (L1481–L1499)

The finite products and sums preserve bounded measurability; summable coefficient
majorants handle the infinite sums inside the kinetic and polynomial exponents.
-/

public section

open MeasureTheory

namespace SigmaModel.FixedPatternTestBound

private def BM {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Norm E]
    (f : Ω → E) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private theorem bm_cont {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : Ω → E} (h : Continuous f) : BM f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable, C, fun x => hC x (Set.mem_univ x)⟩

private theorem bm_comp {Ω E F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SeminormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {f : Ω → E} {g : E → F} (hf : BM f) (hg : Continuous g) :
    BM (fun x => g (f x)) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) C).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨hg.measurable.comp hm, D, fun x => hD (f x) (by simpa [Metric.mem_closedBall] using hC x)⟩

private theorem bm_add {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {f g : Ω → E} (hf : BM f) (hg : BM g) :
    BM (fun x => f x + g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  exact ⟨hm.add hn, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private theorem bm_mul {Ω E : Type*} [MeasurableSpace Ω] [NormedRing E] [MeasurableSpace E]
    [MeasurableMul₂ E] {f g : Ω → E} (hf : BM f) (hg : BM g) :
    BM (fun x => f x * g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  exact ⟨hm.mul hn, max C 0 * max D 0, fun x => (norm_mul_le _ _).trans
    (mul_le_mul ((hC x).trans (le_max_left _ _)) ((hD x).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))⟩

private theorem bm_sum {Ω E ι : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (s : Finset ι) {f : ι → Ω → E}
    (h : ∀ i ∈ s, BM (f i)) : BM (fun x => ∑ i ∈ s, f i x) := by
  classical
  have hb (i : ι) : ∃ C : ℝ, i ∈ s → ∀ x, ‖f i x‖ ≤ C := by
    by_cases hi : i ∈ s
    · obtain ⟨C, hC⟩ := (h i hi).2
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose C hC using hb
  exact ⟨s.measurable_fun_sum fun i hi => (h i hi).1, ∑ i ∈ s, C i,
    fun x => (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => hC i hi x)⟩

private theorem bm_prod {Ω E ι : Type*} [MeasurableSpace Ω] [NormedCommRing E]
    [MeasurableSpace E] [MeasurableMul₂ E] (s : Finset ι) {f : ι → Ω → E}
    (h : ∀ i ∈ s, BM (f i)) : BM (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨measurable_const, ‖(1 : E)‖, fun _ => le_rfl⟩
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      bm_mul (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bm_tsum {Ω E ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : ι → Ω → E}
    (hm : ∀ i, Measurable (f i)) {B : ι → ℝ} (hB : Summable B)
    (hle : ∀ i x, ‖f i x‖ ≤ B i) : BM (fun x => ∑' i, f i x) := by
  refine ⟨Measurable.tsum hm, ∑' i, B i, fun x => ?_⟩
  have hs := hB.of_nonneg_of_le (fun i => norm_nonneg (f i x)) (fun i => hle i x)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => hle i x) hB)

private theorem bm_ite {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Norm E]
    {p : Ω → Prop} [DecidablePred p] {f g : Ω → E}
    (hp : MeasurableSet {x | p x}) (hf : BM f) (hg : BM g) :
    BM (fun x => if p x then f x else g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  refine ⟨hm.ite hp hn, max C D, fun x => ?_⟩
  dsimp only
  split_ifs
  · exact (hC x).trans (le_max_left _ _)
  · exact (hD x).trans (le_max_right _ _)

section Energy

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

omit [AddCommGroup G] [Fintype G] in
private theorem spin_cont (x : G) : Continuous (fun q : Config G n => (q x : Amb n)) :=
  continuous_subtype_val.comp (continuous_apply x)

omit [Fintype G] in
private theorem diff_cont (e : EdgeOf G) : Continuous (fun q : Config G n => T.diff q e) :=
  (spin_cont (T.tip e)).sub (spin_cont e.1)

omit [Fintype G] in
private theorem planeDiff_cont (e : Bond 0) :
    Continuous (fun q : Config G n => bondDiff (T.extend q) e) :=
  (spin_cont (T.proj (toLattice e.tip))).sub (spin_cont (T.proj (toLattice e.1)))

private theorem row_bm (S : StepGeometry) (i : ℕ) (e : Bond 0)
    (hr : Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 e.2 p.2|) :
    BM (fun q : Config G n => S.apply i (bondDiff (T.extend q)) e) := by
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  let B (z : Site 0 0) := ∑ ν : Fin 2, 2 * |S.edge i z e.2 ν|
  have hν (ν : Fin 2) : Summable (fun z : Site 0 0 => |S.edge i z e.2 ν|) :=
    hr.comp_injective (show Function.Injective (fun z : Site 0 0 => (z, ν)) from
      fun _ _ h => congrArg Prod.fst h)
  have hB : Summable B := summable_sum fun ν _ => (hν ν).mul_left 2
  apply bm_tsum (B := B) (hB := hB)
  · intro z
    exact (continuous_finsetSum Finset.univ fun ν _ =>
      (planeDiff_cont T (e.1 + z, ν)).const_smul (S.edge i z e.2 ν)).measurable
  · intro z q
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold bondDiff
    exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem energy_bm (S : StepGeometry) (i : ℕ) (u : ℝ)
    (hr : ∀ μ, Summable fun p : Site 0 0 × Fin 2 => |S.edge i p.1 μ p.2|) :
    BM (T.energy (n := n) S i u) := by
  classical
  unfold Periods.energy
  apply bm_sum Finset.univ
  intro e _
  have hc := (diff_cont T (n := n) e).norm
  apply bm_add
  · unfold surrogate
    exact bm_ite (measurableSet_le hc.measurable measurable_const)
      (bm_cont ((continuous_const.mul (hc.pow 2)).div_const 2))
      (bm_cont (continuous_const.mul hc))
  · apply bm_mul
    · unfold Periods.mask
      apply bm_ite
      · let : Countable (Bond 0) := inferInstanceAs (Countable ((ℤ × ℤ) × Fin 2))
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun f =>
          measurableSet_le (planeDiff_cont T f).norm.measurable measurable_const
      · exact bm_cont continuous_const
      · exact bm_cont continuous_const
    · exact bm_comp (row_bm T S i (T.liftBond e) (hr e.2))
        ((continuous_norm.pow 2).div_const 2)

end Energy

section Polynomial

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

omit [Fintype G] in
private theorem polyTerm_cont (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) (o : G) :
    Continuous (fun q : Config G n => polyTermOn sym r (toPlane (T.lift o)) (T.extend q)) := by
  let x := toPlane (T.lift o)
  have ht (y : Site 0 0) : Continuous (fun q : Config G n => tangAt (T.extend q) x y) := by
    unfold tangAt tang Periods.extend
    let cx := spin_cont (n := n) (T.proj (toLattice x))
    let cy := spin_cont (n := n) (T.proj (toLattice y))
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
    · exact hu.const_mul _
    · exact continuous_const

private theorem polyMajorant_sum {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    Summable (fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      |a p.1 p.2 r| * LocSiteSums.displacementFactor r ^ 3) := by
  refine summable_of_sum_le (c := C) (fun r => ?_) fun s => ?_
  · have := LocSiteSums.displacement_one_le r
    positivity
  · refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 s)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (LocSiteSums.displacement_cubed_le r (ha p hp).1.le).trans
    apply le_add_of_nonneg_right
    split <;> positivity

private theorem polySum_bm (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (b u : ℝ) :
    BM (T.polySum (n := n) sym a b u) := by
  classical
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  unfold Periods.polySum
  apply bm_sum polyOrders
  intro p hp
  apply bm_mul (bm_cont continuous_const)
  apply bm_sum Finset.univ
  intro o _
  let B (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    2 * (|a p.1 p.2 r| * LocSiteSums.displacementFactor r ^ 3)
  apply bm_tsum (B := B) (hB := (polyMajorant_sum ha p hp).mul_left 2)
  · intro r
    apply measurable_const.mul
    apply Measurable.ite _ (polyTerm_cont T sym r o).measurable measurable_const
    rw [show {q : Config G n | IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend q)} =
        ⋂ e : polyGraphOn sym r (toPlane (T.lift o)), {q | ‖bondDiff (T.extend q) e.val‖ ≤ u} by
      ext q
      simp [IsShort]]
    exact MeasurableSet.iInter fun e =>
      measurableSet_le (planeDiff_cont T e.val).norm.measurable measurable_const
  · intro r q
    dsimp only [B]
    rw [norm_mul, Real.norm_eq_abs, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split_ifs
    · rw [Real.norm_eq_abs]
      exact (LocSiteSums.polyTermOn_bound sym r _ _).trans
        (mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using
            pow_le_pow_right₀ (LocSiteSums.displacement_one_le r) (by decide : 1 ≤ 3))
          (by norm_num))
    · rw [norm_zero]
      have := LocSiteSums.displacement_one_le r
      positivity

end Polynomial

section Smooth

variable {𝕜 : Type} [RCLike 𝕜] {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
  (T : Periods G)

omit [AddCommGroup G] in
private theorem rotation_cont {r : ℕ} {f : Config G n → ℝ} (q : Config G n)
    (hf : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) : ContinuousAt f q := by
  classical
  let read (p : G → Amb n) : Config G n := fun x =>
    if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x
  have hr (p : Config G n) : read (Bg.ambientConfig p) = p := by
    funext x
    simp [read, Bg.ambientConfig]
  have hc := ((AmbientSmooth.proof r (fun _ : G => 1) q (f ∘ read)
    (fun _ => one_pos)).2 (fun m A => by
      change ContDiffAt ℝ r (fun z => f (read (Bg.ambientConfig (rotateSpins A z q)))) 0
      simpa only [hr] using hf m A)).continuousAt
  let t (p : Config G n) := Bg.ambientConfig p - Bg.ambientConfig q
  have ht : Continuous t := (continuous_pi fun x => spin_cont x).sub continuous_const
  have htq : t q = 0 := sub_self _
  have he (p : Config G n) : Bg.moveSpins (fun _ : G => 1) q (t p) = Bg.ambientConfig p := by
    funext x
    simp [Bg.moveSpins, Bg.normalizeVector, t, Bg.ambientConfig]
  simpa only [Function.comp_def, he, hr] using hc.comp_of_eq ht.continuousAt htq

omit [Fintype G] in
private theorem jet_value {r : ℕ} {u N : ℝ} {o : G} {J : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} (hf : T.JetLe r u o J f N) (hu : 0 < u)
    {q : Config G n} (hq : T.Short u J q) : ‖f q‖ ≤ N := by
  obtain ⟨c, hc, hj⟩ := hf
  have hz m (hm : m ≤ r) := hj m hm q (fun e he => (hq e he).trans_lt (by linarith)) 0
    (fun j x v => by
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
      positivity)
  have h0 := hz 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at h0
  have he (z : Fin 0 → ℝ) : rotateSpins (0 : Fin 0 → G → Skew n) z q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  simp only [he] at h0
  exact h0.trans ((Finset.single_le_sum
    (fun j hj => (norm_nonneg _).trans (hz j (by simpa using hj)))
    (show 0 ∈ Finset.range (r + 1) by simp)).trans hc)

private theorem short_meas (u : ℝ) (J : Finset (EdgeOf G)) :
    MeasurableSet {q : Config G n | T.Short u J q} := by
  rw [show {q : Config G n | T.Short u J q} = ⋂ e : J, {q | ‖T.diff q e‖ ≤ u} by
    ext q
    simp [Periods.Short]]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le (diff_cont T e).norm.measurable measurable_const

open Classical in
private theorem smooth_bm {r M : ℕ} {u δ : ℝ} {F : TermFamily 𝕜 n G}
    (hF : F.IsRegular T r M u 32 δ) (hu : 0 < u) (o : G) (P : Finset G)
    (J : Finset (EdgeOf G)) :
    BM (fun q => if T.Short u J q then F o P J q else 0) := by
  classical
  obtain ⟨N, hN, _⟩ := hF.bound
  have hc : ContinuousOn (F o P J) {q | T.Short u J q} := by
    intro q hq
    have hs : ∀ e ∈ J, ‖T.diff q e‖ < 4 * u :=
      fun e he => (hq e he).trans_lt (by linarith)
    have hre := rotation_cont q (r := r) (f := fun p => RCLike.re (F o P J p))
      (fun m A => (RCLike.reCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hF.smooth o P J q hs m A))
    have him := rotation_cont q (r := r) (f := fun p => RCLike.im (F o P J p))
      (fun m A => (RCLike.imCLM (K := 𝕜)).contDiff.contDiffAt.comp _ (hF.smooth o P J q hs m A))
    have hcast : Continuous (fun t : ℝ => (t : 𝕜)) := RCLike.continuous_ofReal
    have h := (hcast.continuousAt.comp hre).add
      ((hcast.continuousAt.comp him).mul (continuousAt_const (y := (RCLike.I : 𝕜))))
    change ContinuousAt (fun p => (RCLike.re (F o P J p) : 𝕜) +
      (RCLike.im (F o P J p) : 𝕜) * RCLike.I) q at h
    simpa only [RCLike.re_add_im] using h.continuousWithinAt
  refine ⟨hc.measurable_piecewise continuous_const.continuousOn (short_meas T u J),
    max (N o P J) 0, fun q => ?_⟩
  dsimp only
  split_ifs with hq
  · exact (jet_value T (hN o P J) hu hq).trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right (N o P J) (0 : ℝ)

end Smooth

section Tests

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] (X : StepOn 𝕜 n G G')

omit [Fintype G] in
private theorem mean_cont (Y : G') :
    Continuous (fun q : Config G n =>
      X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))) := by
  unfold StepGrid.mean
  exact continuous_finsetSum _ fun k _ =>
    (spin_cont (X.T.siteOf X.g X.T' Y k)).const_smul (X.g.weight k)

private theorem chosen_bm (A : G' → Option Lattice) (Y : G') :
    BM (fun q => X.chosen A q Y) := by
  unfold StepOn.chosen
  cases A Y with
  | some k => exact bm_cont (spin_cont _)
  | none =>
    have hm := (mean_cont X Y).measurable
    refine ⟨hm.norm.inv.smul hm, 1, fun q => ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases h : ‖X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]

private theorem blockSq_bm (V : Config G' n) (A : G' → Option Lattice) (Y : G') :
    BM (fun q => ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) :=
  bm_comp (chosen_bm X A Y) (g := fun x => ‖(V Y : Amb n) - x‖ ^ 2)
    ((continuous_const.sub continuous_id).norm.pow 2)

omit [Fintype G] in
private theorem choiceWeight_cont (A : G' → Option Lattice) (Y : G') :
    Continuous (fun q => X.choiceWeight A q Y) := by
  have hc := Bg.SelectorFlatDeriv.proof.1.continuous.comp (mean_cont X Y).norm
  unfold StepOn.choiceWeight
  cases A Y with
  | none => exact hc
  | some k => exact (continuous_const.sub hc).mul continuous_const

private theorem cutoff_cont (a b : ℝ) : Continuous (Bg.descendingCutoff a b) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _))

private theorem tests_bm (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    BM (fun q => X.allTests ⟨B, m, V, q⟩ act A) := by
  classical
  unfold StepOn.allTests
  dsimp only
  apply bm_mul
  · apply bm_prod (X.edges B)
    intro e _
    let p := fun q : Config G n => X.profile q V (X.chosen A q) (Sum.inl e)
    have hp : Continuous p :=
      (cutoff_cont _ _).comp ((diff_cont X.T e).norm.pow 2)
    change BM (fun q => if Sum.inl e ∈ m then (1 - p q) *
      (if (e ∈ act ↔ X.u < ‖X.T.diff q e‖) then 1 else 0) else p q)
    by_cases h : Sum.inl e ∈ m
    · simp only [h, ite_true]
      apply bm_mul (bm_cont (continuous_const.sub hp))
      have hd := measurableSet_lt (measurable_const (a := X.u))
        (diff_cont X.T (n := n) e).norm.measurable
      have ht : MeasurableSet {q : Config G n | e ∈ act ↔ X.u < ‖X.T.diff q e‖} := by
        by_cases hh : e ∈ act
        · simpa [hh] using hd
        · simpa [hh] using
            (measurableSet_le (diff_cont X.T (n := n) e).norm.measurable
              (measurable_const (a := X.u)))
      exact bm_ite ht (bm_cont continuous_const) (bm_cont continuous_const)
    · simpa only [h, ite_false] using bm_cont hp
  · apply bm_prod B
    intro Y _
    have hp : BM (fun q => X.profile q V (X.chosen A q) (Sum.inr Y)) :=
      bm_comp (blockSq_bm X V A Y)
        (g := Bg.descendingCutoff ((X.W * X.u) ^ 2) ((2 * X.W * X.u) ^ 2))
        (cutoff_cont _ _)
    apply bm_mul _ (bm_cont (choiceWeight_cont X A Y))
    by_cases h : Sum.inr (Sum.inl Y) ∈ m <;> simp only [h, ite_true, ite_false]
    · exact bm_comp hp (continuous_const.sub continuous_id)
    · exact hp

/-- In a fixed pattern the physical integrand is bounded and measurable. -/
theorem physicalBound [Fintype G'] {r : ℕ} {K δ κ : ℝ}
    (hu : 0 < X.u) (hrows : ∀ μ, Summable fun p : Site 0 0 × Fin 2 =>
      |X.S.edge X.lvl p.1 μ p.2|) {σ : ℕ → ℕ → ℝ} {a : ℝ}
    (hcoef : CoefBound X.poly σ a) (hX : X.IsRegular r K δ κ true)
    (vol : 𝕜) (V : Config G' n) (m : Finset (Mark G G'))
    (Γ : Finset (Finset G × Finset (EdgeOf G))) (A : G' → Option Lattice) :
    Measurable (X.patternIntegrand vol V m Γ A) ∧
      ∃ c : ℝ, ∀ q, ‖X.patternIntegrand vol V m Γ A q‖ ≤ c := by
  classical
  have hE := energy_bm (n := n) X.T X.S X.lvl X.u hrows
  have hP := polySum_bm (n := n) X.T X.sym hcoef X.b X.u
  have hY : BM (fun q => ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) :=
    bm_sum Finset.univ (fun Y _ => blockSq_bm X V A Y)
  have hk : BM (fun q =>
      -X.b * X.T.energy X.S X.lvl X.u q - X.T.polySum X.sym X.poly X.b X.u q -
        X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) := by
    simp only [sub_eq_add_neg, ← neg_mul]
    exact bm_add (bm_add (bm_comp hE (continuous_const.mul continuous_id))
      (bm_comp hP continuous_neg))
      (bm_comp hY (g := fun t => -(X.b / 2) * t) (continuous_const.mul continuous_id))
  have hf : BM (fun q : Config G n =>
      ∑ o, ∑ P, ∑ J, if X.T.Short X.u J q then X.F o P J q else 0) :=
    bm_sum _ (fun o _ => bm_sum _ (fun P _ =>
      bm_sum _ (fun J _ => smooth_bm X.T hX.smooth hu o P J)))
  have hs : BM (fun q =>
      NormedSpace.exp (vol * Fintype.card G -
        ∑ o, ∑ P, ∑ J, if X.T.Short X.u J q then X.F o P J q else 0)) :=
    bm_comp (bm_comp hf (continuous_const.sub continuous_id)) NormedSpace.exp_continuous
  have hK : BM (fun q => ∏ α ∈ Γ, X.K α.1 α.2 q) := by
    obtain ⟨N, hN, _⟩ := hX.cover.bound
    exact bm_prod Γ fun α _ => ⟨hX.cover.measurable _ _, N _ _, hN _ _⟩
  have ht := tests_bm X Finset.univ m V (Γ.biUnion Prod.snd) A
  have hm : BM (X.patternIntegrand vol V m Γ A) :=
    bm_mul (bm_mul (bm_mul (bm_comp (bm_mul ht (bm_comp hk Real.continuous_exp))
      RCLike.continuous_ofReal) hs) hK) (bm_cont continuous_const)
  exact hm

end Tests

end SigmaModel.FixedPatternTestBound
