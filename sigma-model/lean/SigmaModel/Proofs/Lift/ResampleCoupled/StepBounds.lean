module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Geometry

/-! Contraction and disagreement of one coupled observation, L3830–L3842. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} {V : Type*} [Fintype V]

/-- Maximum chord between two finite spin configurations, as at L3827. -/
@[expose] noncomputable def maxChord (q : Config V n × Config V n) : ℝ≥0 :=
  Finset.univ.sup fun x => ‖(q.1 x : Amb n) - q.2 x‖.toNNReal

theorem norm_le_maxChord (q : Config V n × Config V n) (x : V) :
    ‖(q.1 x : Amb n) - q.2 x‖ ≤ (maxChord q : ℝ) := by
  have h := Finset.le_sup (s := Finset.univ)
    (f := fun x => ‖(q.1 x : Amb n) - q.2 x‖.toNNReal) (Finset.mem_univ x)
  exact Real.toNNReal_le_iff_le_coe.mp h

theorem maxChord_le (q : Config V n × Config V n) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖(q.1 x : Amb n) - q.2 x‖ ≤ δ) : (maxChord q : ℝ) ≤ δ := by
  have h' : maxChord q ≤ δ.toNNReal := Finset.sup_le fun x _ =>
    Real.toNNReal_le_toNNReal (h x)
  exact_mod_cast (show (maxChord q : ℝ) ≤ (δ.toNNReal : ℝ) from h').trans
    (Real.coe_toNNReal δ hδ).le

theorem maxChord_le_two (q : Config V n × Config V n) : (maxChord q : ℝ) ≤ 2 := by
  apply maxChord_le q (by norm_num)
  intro x
  exact (norm_sub_le _ _).trans (by norm_num)

theorem measurable_maxChord : Measurable (maxChord : Config V n × Config V n → ℝ≥0) := by
  classical
  let f (x : V) (q : Config V n × Config V n) :=
    ‖(q.1 x : Amb n) - q.2 x‖.toNNReal
  have hf (x : V) : Measurable (f x) :=
    ((measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_fst)).sub
      (measurable_subtype_coe.comp ((measurable_pi_apply x).comp
        measurable_snd))).norm.real_toNNReal
  have h (s : Finset V) : Measurable (fun q => s.sup fun x => f x q) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp only [Finset.sup_insert]
      exact (hf x).sup ih
  exact h Finset.univ

variable (X : TorusChain) (G : StepGrid) (i : ℕ)

structure BlockCoupling (n : ℕ) (G : StepGrid) (b : ℝ) where
  kernel : Kernel (Config G.block n × Config G.block n) (Sph n × Sph n)
  markov : IsMarkovKernel kernel
  fst_eq : ∀ q q', (kernel (q,q')).map Prod.fst = liftBlockLaw G b q
  snd_eq : ∀ q q', (kernel (q,q')).map Prod.snd = liftBlockLaw G b q'
  diag : ∀ q, ∀ᵐ z ∂kernel (q,q), z.1 = z.2

attribute [instance] BlockCoupling.markov

variable {b : ℝ} (K : BlockCoupling n G b)

/-- Mean length tests on the affected output labels. -/
@[expose] def lengthTest (S : Finset (X.Grp (i + 1)))
    (q : State (n := n) X i × State (n := n) X i) : Prop :=
  ∀ Y ∈ S, 3 / 4 ≤ ‖liftBlockMean G (readBlock X G i q.1 Y)‖ ∧
    3 / 4 ≤ ‖liftBlockMean G (readBlock X G i q.2 Y)‖

/-- Coordinate-wise transfer of almost-everywhere bounds to the full block product. -/
theorem ae_block (q : State (n := n) X i × State (n := n) X i)
    (Y : X.Grp (i + 1)) (p : Sph n × Sph n → Prop)
    (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ z ∂K.kernel (readBlock X G i q.1 Y, readBlock X G i q.2 Y), p z) :
    ∀ᵐ z ∂coupledTransition X G i K.kernel q, p (z.1 Y, z.2 Y) := by
  have hm : Measurable (fun z : State (n := n) X (i + 1) × State (n := n) X (i + 1) =>
      (z.1 Y, z.2 Y)) :=
    ((measurable_pi_apply Y).comp measurable_fst).prodMk
      ((measurable_pi_apply Y).comp measurable_snd)
  apply (ae_map_iff hm.aemeasurable hp).mp
  rw [coupledTransition_eval]
  exact h

open Classical in
/-- Equality outside the affected set survives a coupled observation. -/
theorem coupled_support (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (S : Finset (X.Grp i))
    (q : State (n := n) X i × State (n := n) X i)
    (h : ∀ x ∉ S, q.1 x = q.2 x) :
    ∀ᵐ z ∂coupledTransition X G i K.kernel q,
      ∀ Y ∉ S.image (parent X G i hG hX), z.1 Y = z.2 Y := by
  rw [ae_all_iff]
  intro Y
  by_cases hY : Y ∈ S.image (parent X G i hG hX)
  · exact Filter.Eventually.of_forall fun _ hn => (hn hY).elim
  · have he := readBlock_eq_of_not_mem X G i hG hX S q.1 q.2 h Y hY
    have hd := K.diag (readBlock X G i q.1 Y)
    have h' : ∀ᵐ z ∂K.kernel (readBlock X G i q.1 Y, readBlock X G i q.2 Y), z.1 = z.2 := by
      rw [← he]
      exact hd
    filter_upwards [ae_block X G i K q Y (fun z => z.1 = z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd) h'] with z hz _
    exact hz

open Classical in
/-- The maximum chord contracts on the long-mean event. -/
theorem coupled_contract (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (S : Finset (X.Grp i))
    (hS : S.card ≤ 18) (c : ℝ) (hc : 0 ≤ c)
    (hrot : ∀ q q' δ, 0 ≤ δ → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ δ) →
      Nat.card {x : G.block // q x ≠ q' x} ≤ 18 →
      3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
      ∀ᵐ z ∂K.kernel (q,q'), ‖(z.1 : Amb n) - z.2‖ ≤ c * δ)
    (q : State (n := n) X i × State (n := n) X i)
    (hs : ∀ x ∉ S, q.1 x = q.2 x)
    (hg : lengthTest X G i (S.image (parent X G i hG hX)) q) :
    ∀ᵐ z ∂coupledTransition X G i K.kernel q,
      (maxChord z : ℝ) ≤ c * (maxChord q : ℝ) := by
  have hδ : 0 ≤ (maxChord q : ℝ) := NNReal.coe_nonneg _
  have h (Y : X.Grp (i + 1)) : ∀ᵐ z ∂coupledTransition X G i K.kernel q,
      ‖(z.1 Y : Amb n) - z.2 Y‖ ≤ c * (maxChord q : ℝ) := by
    by_cases hY : Y ∈ S.image (parent X G i hG hX)
    · obtain ⟨h1,h2⟩ := hg Y hY
      have he := hrot _ _ _ hδ
        (fun x => norm_le_maxChord q ((X.per i).siteOf G (X.per (i + 1)) Y x))
        ((readBlock_card_le X G i hG hX S q.1 q.2 hs Y).trans hS) h1 h2
      exact ae_block X G i K q Y _ (measurableSet_le
        ((measurable_subtype_coe.comp measurable_fst).sub
          (measurable_subtype_coe.comp measurable_snd)).norm measurable_const) he
    · filter_upwards [coupled_support X G i K hG hX S q hs] with z hz
      rw [hz Y hY, sub_self, norm_zero]
      positivity
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact maxChord_le z (mul_nonneg hc hδ) hz

open Classical in
/-- Union over the at most eighteen affected output labels at the maximal step. -/
theorem coupled_merge (hG : G.IsLawful)
    (hX : (X.per i).IsCoarse G (X.per (i + 1))) (S : Finset (X.Grp i))
    (hS : S.card ≤ 18) (c : ℝ) (hc : 0 ≤ c)
    (hmax : ∀ q q' δ, 0 ≤ δ → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ δ) →
      Nat.card {x : G.block // q x ≠ q' x} ≤ 18 →
      3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
      K.kernel (q,q') {z | z.1 ≠ z.2} ≤ ENNReal.ofReal (c * δ))
    (q : State (n := n) X i × State (n := n) X i)
    (hs : ∀ x ∉ S, q.1 x = q.2 x)
    (hg : lengthTest X G i (S.image (parent X G i hG hX)) q) :
    coupledTransition X G i K.kernel q {z | z.1 ≠ z.2} ≤
      ENNReal.ofReal (18 * c * (maxChord q : ℝ)) := by
  let T := S.image (parent X G i hG hX)
  let ν := coupledTransition X G i K.kernel q
  let E (Y : X.Grp (i + 1)) : Set (State (n := n) X (i + 1) × State (n := n) X (i + 1)) :=
    {z | z.1 Y ≠ z.2 Y}
  have hAE : ∀ᵐ z ∂ν, z.1 ≠ z.2 → z ∈ ⋃ Y ∈ T, E Y := by
    filter_upwards [coupled_support X G i K hG hX S q hs] with z hz hne
    obtain ⟨Y,hY⟩ := Function.ne_iff.mp hne
    exact Set.mem_iUnion.mpr ⟨Y, Set.mem_iUnion.mpr ⟨by
      by_contra hy
      exact hY (hz Y hy), hY⟩⟩
  have hδ : 0 ≤ (maxChord q : ℝ) := NNReal.coe_nonneg _
  calc
    _ ≤ ν (⋃ Y ∈ T, E Y) := measure_mono_ae hAE
    _ ≤ ∑ Y ∈ T, ν (E Y) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _Y ∈ T, ENNReal.ofReal (c * (maxChord q : ℝ)) := by
      apply Finset.sum_le_sum
      intro Y hY
      obtain ⟨h1,h2⟩ := hg Y hY
      have hm : Measurable (fun z : State (n := n) X (i + 1) × State (n := n) X (i + 1) =>
          (z.1 Y, z.2 Y)) :=
        ((measurable_pi_apply Y).comp measurable_fst).prodMk
          ((measurable_pi_apply Y).comp measurable_snd)
      have he : MeasurableSet {z : Sph n × Sph n | z.1 ≠ z.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      change ν ((fun z : State (n := n) X (i + 1) × State (n := n) X (i + 1) =>
        (z.1 Y, z.2 Y)) ⁻¹' {z | z.1 ≠ z.2}) ≤ _
      rw [← Measure.map_apply hm he, coupledTransition_eval]
      exact hmax _ _ _ hδ
        (fun x => norm_le_maxChord q ((X.per i).siteOf G (X.per (i + 1)) Y x))
        ((readBlock_card_le X G i hG hX S q.1 q.2 hs Y).trans hS) h1 h2
    _ ≤ ENNReal.ofReal (18 * c * (maxChord q : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hcard : (T.card : ℝ) ≤ 18 := by exact_mod_cast Finset.card_image_le.trans hS
      calc
        _ ≤ 18 * (c * (maxChord q : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hc hδ)
        _ = _ := by ring

end SigmaModel.ResampleCoupled
