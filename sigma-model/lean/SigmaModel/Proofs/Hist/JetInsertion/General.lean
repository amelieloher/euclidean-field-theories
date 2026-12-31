module

public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# HistoryJetInsertion: general lemmas

General facts used for HistoryJetInsertion (P2:L2213–2241): measurability on dependent sums, the
operator norm of a multilinear map read on a coordinate basis, derivatives of affine slices and
measurability of derivatives in a parameter.
-/

public section

open MeasureTheory SigmaModel.Compact Filter
open scoped Topology

namespace SigmaModel.HistoryJetInsertion

/-! ### Dependent sums -/

section Sigma

variable {ι α γ : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [MeasurableSpace α]
  [MeasurableSpace γ]

theorem measurableSet_sigma_iff {t : Set (Sigma β)} :
    MeasurableSet t ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' t) := by
  change MeasurableSet[⨅ i, (inferInstance : MeasurableSpace (β i)).map (Sigma.mk i)] t ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

theorem measurable_sigma_iff {f : Sigma β → γ} :
    Measurable f ↔ ∀ i, Measurable fun x => f ⟨i, x⟩ := by
  constructor
  · intro h i t ht
    exact measurableSet_sigma_iff.mp (h ht) i
  · intro h t ht
    exact measurableSet_sigma_iff.mpr fun i => h i ht

theorem measurableEmbedding_sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : β i → Sigma β) := by
  refine ⟨sigma_mk_injective, measurable_sigma_iff.mp measurable_id i, fun {s} hs => ?_⟩
  refine measurableSet_sigma_iff.mpr fun k => ?_
  by_cases h : k = i
  · subst h
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have : Sigma.mk (β := β) k ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _, he⟩
      exact h (congrArg Sigma.fst he).symm
    rw [this]
    exact MeasurableSet.empty

theorem measurable_prod_sigma [Countable ι] {f : α × Sigma β → γ}
    (h : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) : Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun p : α × β i => f (p.1, ⟨i, p.2⟩)) ⁻¹' t) := by
    ext ⟨a, i, x⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      exact ⟨i, (a, x), hx, rfl⟩
    · rintro ⟨k, ⟨b, y⟩, hy, he⟩
      simp only [Prod.map, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rw [← he]
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).measurableSet_image.mpr
      (h i ht)

end Sigma

/-! ### A countable valued function inside a measurable condition -/

theorem measurableSet_of_countable_value {α β : Type*} [MeasurableSpace α] [Countable β]
    {f : α → β} (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have he : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [he]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-! ### Multilinear maps -/

/-- The operator norm of a multilinear map on a finite product of Euclidean spaces is read on
the coordinate basis. -/
theorem opNorm_le_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {n j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => ι → Amb n) F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (I : Fin j → ι) (k : Fin j → Fin n),
      ‖f fun i => Pi.single (I i) (EuclideanSpace.single (k i) 1)‖ ≤ B) :
    ‖f‖ ≤ (Fintype.card ι * n : ℝ) ^ j * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun a => ?_
  have hdec : ∀ i : Fin j, a i =
      ∑ p : ι × Fin n, a i p.1 p.2 • Pi.single p.1 (EuclideanSpace.single p.2 1) := by
    intro i
    funext x
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [Pi.smul_apply, Pi.single_eq_same]
      ext k
      simp [Pi.single_apply]
    · intro y _ hy
      exact Finset.sum_eq_zero fun k _ => by
        simp [Pi.single_eq_of_ne (Ne.symm hy)]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  have he : f a = ∑ q : Fin j → ι × Fin n, f fun i =>
      a i (q i).1 (q i).2 • Pi.single (q i).1 (EuclideanSpace.single (q i).2 1) := by
    conv_lhs => rw [show a = fun i => ∑ p : ι × Fin n,
      a i p.1 p.2 • Pi.single p.1 (EuclideanSpace.single p.2 1) from funext hdec]
    exact f.toMultilinearMap.map_sum fun i (p : ι × Fin n) =>
      a i p.1 p.2 • Pi.single p.1 (EuclideanSpace.single p.2 (1 : ℝ))
  have hterm : ∀ q : Fin j → ι × Fin n, ‖f fun i =>
      a i (q i).1 (q i).2 • Pi.single (q i).1 (EuclideanSpace.single (q i).2 1)‖ ≤
      B * ∏ i, ‖a i‖ := by
    intro q
    have hs := f.toMultilinearMap.map_smul_univ (fun i => a i (q i).1 (q i).2)
      (fun i => Pi.single (q i).1 (EuclideanSpace.single (q i).2 (1 : ℝ)))
    change ‖f.toMultilinearMap _‖ ≤ _
    rw [hs, norm_smul, norm_prod, mul_comm B]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (h (fun i => (q i).1) fun i => (q i).2) (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    exact (PiLp.norm_apply_le (a i (q i).1) (q i).2).trans (norm_le_pi_norm (a i) (q i).1)
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => hterm q).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Affine slices -/

/-- Derivatives of an affine slice of a smooth function on an open set. -/
theorem iteratedFDeriv_affine {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {φ : E → F} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (v₀ : E)
    (M : G →L[ℝ] E) {x : G} (hx : v₀ + M x ∈ U) (k : ℕ) :
    iteratedFDeriv ℝ k (fun t => φ (v₀ + M t)) x =
      (iteratedFDeriv ℝ k φ (v₀ + M x)).compContinuousLinearMap fun _ => M := by
  set ψ : E → F := fun w => φ (v₀ + w) with hψ
  set V : Set E := (fun w => v₀ + w) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hψs : ContDiffOn ℝ (⊤ : ℕ∞) ψ V :=
    hφ.comp (contDiff_const.add contDiff_id).contDiffOn fun w hw => hw
  have hMo : IsOpen (M ⁻¹' V) := hVo.preimage M.continuous
  have h := M.iteratedFDerivWithin_comp_right (i := k) hψs hVo.uniqueDiffOn hMo.uniqueDiffOn
    (x := x) hx (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hMo hx, iteratedFDerivWithin_of_isOpen k hVo hx] at h
  change iteratedFDeriv ℝ k (ψ ∘ M) x = _
  rw [h, hψ, iteratedFDeriv_comp_add_left']

/-! ### Measurability of derivatives in a parameter -/

/-- Derivatives at a point of an open set are measurable in a parameter when the values are. -/
theorem measurable_iteratedFDeriv_param {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {f : Ω → E → ℝ}
    (hf : ∀ ω, ContDiffOn ℝ (⊤ : ℕ∞) (f ω) U) (hm : ∀ y ∈ U, Measurable fun ω => f ω y)
    (k : ℕ) (dirs : Fin k → E) {y : E} (hy : y ∈ U) :
    Measurable fun ω => iteratedFDeriv ℝ k (f ω) y dirs := by
  induction k generalizing y with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hm y hy
  | succ k ih =>
    set h : ℕ → ℝ := fun i => 1 / (i + 1) with hh
    have h0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h0' : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall fun i => by
        simp only [h, Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity⟩
    set q : ℕ → Ω → ℝ := fun i ω => by
      classical
      exact if y + h i • dirs 0 ∈ U then
        (h i)⁻¹ * (iteratedFDeriv ℝ k (f ω) (y + h i • dirs 0) (Fin.tail dirs) -
          iteratedFDeriv ℝ k (f ω) y (Fin.tail dirs))
      else 0 with hq
    have hqm : ∀ i, Measurable (q i) := by
      intro i
      by_cases hi : y + h i • dirs 0 ∈ U
      · simp only [q, ite_eq_left hi]
        exact ((ih (Fin.tail dirs) hi).sub (ih (Fin.tail dirs) hy)).const_mul _
      · simp only [q, ite_eq_right hi]
        exact measurable_const
    refine measurable_of_tendsto_metrizable hqm (tendsto_pi_nhds.mpr fun ω => ?_)
    have hsm : ContDiffAt ℝ (k + 1 : ℕ) (f ω) y :=
      ((hf ω).contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast le_top)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f ω)) y :=
      hsm.differentiableAt_iteratedFDeriv (by exact_mod_cast k.lt_succ_self)
    have hline : HasLineDerivAt ℝ (fun z => iteratedFDeriv ℝ k (f ω) z (Fin.tail dirs))
        (iteratedFDeriv ℝ (k + 1) (f ω) y dirs) y (dirs 0) := by
      have h1 := (hd.hasFDerivAt.continuousMultilinear_apply_const (Fin.tail dirs))
      have h2 := h1.hasLineDerivAt (dirs 0)
      rw [iteratedFDeriv_succ_apply_left]
      exact h2
    have ht := hline.tendsto_slope_zero.comp h0'
    refine ht.congr' ?_
    have hmem : ∀ᶠ i in atTop, y + h i • dirs 0 ∈ U := by
      have : Tendsto (fun i => y + h i • dirs 0) atTop (𝓝 (y + (0 : ℝ) • dirs 0)) :=
        tendsto_const_nhds.add (h0.smul_const _)
      rw [zero_smul, add_zero] at this
      exact this.eventually (hU.mem_nhds hy)
    filter_upwards [hmem] with i hi
    simp only [q, ite_eq_left hi, Function.comp_apply, smul_eq_mul]

end SigmaModel.HistoryJetInsertion
