module

public import SigmaModel.Proofs.Exp.Integrands.Bounded
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The sampled fields for IntegrandBounded (L1317–L1333, L1435, L1481–L1486)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem BoundedMeasurable.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {f : Ω → ℝ} {g : Ω → E}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x • g x) :=
  (hf.prodMk hg).comp_continuous (g := fun p : ℝ × E => p.1 • p.2) (by fun_prop)

theorem BoundedMeasurable.inner {n : ℕ} {f g : Ω → Amb n}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => @Inner.inner ℝ (Amb n) _ (f x) (g x)) :=
  (hf.prodMk hg).comp_continuous
    (g := fun p : Amb n × Amb n => @Inner.inner ℝ (Amb n) _ p.1 p.2) (by fun_prop)

theorem BoundedMeasurable.norm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {f : Ω → E} (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x => ‖f x‖) := by
  obtain ⟨K, hK⟩ := hf.2
  exact ⟨hf.1.norm, K, fun x => by simpa using hK x⟩

theorem BoundedMeasurable.ofReal {𝕜 : Type} [RCLike 𝕜] {f : Ω → ℝ}
    (hf : BoundedMeasurable f) : BoundedMeasurable (fun x => (f x : 𝕜)) :=
  hf.comp_continuous RCLike.continuous_ofReal

theorem BoundedMeasurable.pow {E : Type*} [NormedRing E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : Ω → E} (hf : BoundedMeasurable f) (j : ℕ) :
    BoundedMeasurable (fun x => f x ^ j) :=
  hf.comp_continuous (continuous_pow j)

theorem BoundedMeasurable.div_const {E : Type*} [NormedField E] [MeasurableSpace E]
    [MeasurableMul₂ E] {f : Ω → E} (hf : BoundedMeasurable f) (c : E) :
    BoundedMeasurable (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

omit [AddCommGroup G] in
theorem continuous_spin (x : G) : Continuous (fun q : Config G n => (q x : Amb n)) :=
  continuous_subtype_val.comp (continuous_apply x)

omit [AddCommGroup G] in
theorem bounded_spin (x : G) : BoundedMeasurable (fun q : Config G n => (q x : Amb n)) :=
  ⟨measurable_subtype_coe.comp (measurable_pi_apply x), 1, fun q => by simp⟩

theorem bounded_diff (T : Periods G) (e : EdgeOf G) :
    BoundedMeasurable (fun q : Config G n => T.diff q e) :=
  (bounded_spin (T.tip e)).sub (bounded_spin e.1)

theorem bounded_mask (T : Periods G) (R u : ℝ) (e : EdgeOf G) :
    BoundedMeasurable (fun q : Config G n => T.mask R u q e) := by
  classical
  unfold Periods.mask
  apply BoundedMeasurable.ite
  · let : Countable (Bond 0) := inferInstanceAs (Countable ((ℤ × ℤ) × Fin 2))
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun f => measurableSet_le
      (((bounded_spin (n := n) (T.proj (toLattice f.tip))).sub
        (bounded_spin (T.proj (toLattice f.1)))).1.norm) measurable_const
  · exact const _
  · exact const _

theorem bounded_turnSq (x : G) :
    BoundedMeasurable (fun q => X.turnSq V q x) :=
  ((bounded_spin x).sub (const (X.parent V x : Amb n))).norm.pow 2

theorem bounded_coord (x : G) : BoundedMeasurable (fun q => X.coord V q x) := by
  apply (bounded_spin x).comp_continuous
  unfold tang
  fun_prop

theorem bounded_cutA (x : G) : BoundedMeasurable (fun q => X.cutA (X.turnSq V q x)) := by
  apply (bounded_turnSq X V x).comp_continuous
  unfold StepOn.cutA Bg.descendingCutoff
  exact continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))

theorem bounded_cutB (x : G) : BoundedMeasurable (fun q => X.cutB (X.turnSq V q x)) := by
  apply (bounded_turnSq X V x).comp_continuous
  unfold StepOn.cutB Bg.descendingCutoff
  exact continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))

theorem bounded_chosen (A : G' → Option Lattice) (Y : G') :
    BoundedMeasurable (fun q => X.chosen A q Y) := by
  cases h : A Y with
  | some k =>
    simpa only [StepOn.chosen, h] using bounded_spin (n := n) (X.T.siteOf X.g X.T' Y k)
  | none =>
    let v (q : Config G n) := X.g.mean fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)
    have hv : BoundedMeasurable v := by
      apply BoundedMeasurable.finsetSum
      intro k _
      exact (const (X.g.weight k)).smul (bounded_spin _)
    change BoundedMeasurable (fun q => X.chosen A q Y)
    simp only [StepOn.chosen, h]
    change BoundedMeasurable (fun q => ‖v q‖⁻¹ • v q)
    refine ⟨hv.1.norm.inv.smul hv.1, 1, fun q => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hz : ‖v q‖ = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]

theorem bounded_affine (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.affine ⟨B, m, V, q⟩ h) := by
  let f (x : G) (q : Config G n) :=
    (X.rowK h x * X.cutA (X.turnSq V q x)) • X.coord V q x
  have hf (x : G) : BoundedMeasurable (f x) :=
    ((const (X.rowK h x)).mul (bounded_cutA X V x)).smul (bounded_coord X V x)
  exact (const (X.phys B (X.parent V) V h)).add
    (BoundedMeasurable.finsetSum (X.fixed B m) fun x _ => hf x)

theorem bounded_mu (x : G) : BoundedMeasurable (fun q => X.mu ⟨B, m, V, q⟩ x) := by
  classical
  by_cases hx : x ∈ X.free B m
  · simp only [StepOn.mu, hx, dite_true, tangentMean]
    apply BoundedMeasurable.neg
    let f (y : X.free B m) (q : Config G n) :=
      ∑ r : X.rows B m, X.matD B m r y • X.affine ⟨B, m, V, q⟩ r
    have hf (y : X.free B m) : BoundedMeasurable (f y) :=
      BoundedMeasurable.finsetSum Finset.univ fun r _ =>
        (const (X.matD B m r y)).smul (bounded_affine X B m V r)
    have ht (y : G) : Continuous (tang (X.parent V y : Amb n)) := by
      unfold tang
      fun_prop
    let g (y : X.free B m) (q : Config G n) :=
      X.matC B m ⟨x, hx⟩ y • tang (X.parent V y : Amb n) (f y q)
    have hg (y : X.free B m) : BoundedMeasurable (g y) :=
      (const (X.matC B m ⟨x, hx⟩ y)).smul ((hf y).comp_continuous (ht y))
    exact (BoundedMeasurable.finsetSum Finset.univ (fun y _ => hg y)).comp_continuous (ht x)
  · simpa only [StepOn.mu, hx, dite_false] using (const (Ω := Config G n) (0 : Amb n))

theorem bounded_affineAt {z : Config G n → G → Amb n}
    (hz : ∀ x, BoundedMeasurable (fun q => z q x)) (h : RowOf G ⊕ G') :
    BoundedMeasurable (fun q => X.affineAt ⟨B, m, V, q⟩ (z q) h) := by
  have hf (x : G) : BoundedMeasurable (fun q => X.rowK h x • z q x) :=
    (const (X.rowK h x)).smul (hz x)
  exact (BoundedMeasurable.finsetSum (X.free B m) fun x _ => hf x).add
    (bounded_affine X B m V h)

theorem measurable_chart (T : Sph n) : Measurable (chartSpin T) := by
  have h : Measurable (fun z => (chartSpin T z : Amb n)) := by
    have ht : Continuous (tang (T : Amb n)) := by unfold tang; fun_prop
    have he : (fun z => (chartSpin T z : Amb n)) =
        fun z => if ‖tang (T : Amb n) z‖ ≤ 1 then
          √(1 - ‖tang (T : Amb n) z‖ ^ 2) • (T : Amb n) + tang (T : Amb n) z
          else -(T : Amb n) := by
      funext z
      unfold chartSpin
      split <;> simp_all
    rw [he]
    apply Measurable.ite (measurableSet_le ht.norm.measurable measurable_const)
    · exact (((continuous_const.sub (ht.norm.pow 2)).sqrt.smul continuous_const).add
        ht).measurable
    · exact measurable_const
  exact h.subtype_mk

theorem measurable_sample :
    Measurable (fun p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ) =>
      X.sample B m V p.1 p.2) := by
  classical
  have hfixed : Measurable (fun p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ) =>
      X.withFixed B m V p.1) := by
    apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ X.fixed B m
    · simp only [StepOn.withFixed, hx, dite_true]
      exact (measurable_pi_apply (⟨x, hx⟩ : X.fixed B m)).comp measurable_fst
    · simp only [StepOn.withFixed, hx, dite_false]
      exact measurable_const
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ X.free B m
  · simp only [StepOn.sample, hx, dite_true, tangentSample]
    apply (measurable_chart (X.parent V x)).comp
    apply Measurable.add ((bounded_mu X B m V x).1.comp hfixed)
    let z (p : Config (X.fixed B m) n × (X.free B m × Fin n → ℝ)) : Amb n :=
      WithLp.toLp 2 fun i => p.2 (⟨x, hx⟩, i)
    have hz : Measurable z := by
      apply (PiLp.continuous_toLp 2 _).measurable.comp
      exact Measurable.of_eval fun i =>
        (measurable_pi_apply ((⟨x, hx⟩ : X.free B m), i)).comp measurable_snd
    have ht : Continuous (tang (X.parent V x : Amb n)) := by unfold tang; fun_prop
    exact (ht.measurable.comp hz).const_smul X.eps
  · simp only [StepOn.sample, hx, dite_false]
    exact (measurable_pi_apply x).comp hfixed

end SigmaModel.IntegrandBounded
