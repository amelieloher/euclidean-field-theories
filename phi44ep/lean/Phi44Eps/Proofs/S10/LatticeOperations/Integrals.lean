module

public import Phi44Eps.Defs.S10.SignedConfigurations
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Integrals of bounded functions against the operations on signed measures

A signed measure is determined by the integrals of the bounded measurable functions (`ext_integral`). The formulas for these integrals, for images, convolutions, contacts and joins, give the algebra of
the convolution, and the join as a convolution (`signedJoin_eq_conv`), used for the paper's lines 1801–1815 and 3654.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeOps

open KernelNorm

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] in
public theorem abs_indicator_le (s : Set X) (x : X) : |s.indicator (1 : X → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

public theorem integrable_bdd (μ : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ.variation := by
  have := isFiniteMeasure_variation μ
  exact Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

public theorem integral_indicator_set (ρ : SignedMeasure X) {s : Set X} (hs : MeasurableSet s) : ∫ᵛ x, s.indicator 1 x ∂•ρ = ρ s := by
  have hm : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  rw [integral_jordan ρ (integrable_bdd ρ hm (B := 1) fun _ => abs_indicator_le _ _), integral_indicator_one hs, integral_indicator_one hs]
  conv_rhs => rw [← ρ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  simp [Measure.toSignedMeasure_apply_measurable hs]

/-- A signed measure is determined by the integrals of the bounded measurable functions. -/
public theorem ext_integral {μ ν : SignedMeasure X} (h : ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → ∫ᵛ x, f x ∂•μ = ∫ᵛ x, f x ∂•ν) : μ = ν := by
  refine VectorMeasure.ext fun s hs => ?_
  rw [← integral_indicator_set μ hs, ← integral_indicator_set ν hs]
  exact h _ (measurable_one.indicator hs) (abs_indicator_le s)

public theorem integral_map_bdd (μ : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) {f : Y → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ᵛ y, f y ∂•(μ.map φ) = ∫ᵛ x, f (φ x) ∂•μ :=
  VectorMeasure.integral_map hφ hf.aestronglyMeasurable (integrable_bdd μ (hf.comp hφ) fun _ => hB _)

public theorem integral_sub_bdd (μ ν : SignedMeasure X) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ᵛ x, f x ∂•(μ - ν) = ∫ᵛ x, f x ∂•μ - ∫ᵛ x, f x ∂•ν :=
  VectorMeasure.integral_sub_vectorMeasure (integrable_bdd μ hf hB) (integrable_bdd ν hf hB)

/-! ### Products -/

omit [MeasurableSpace X] in
public theorem exists_bound_inner (ν : SignedMeasure Y) {g : X × Y → ℝ} {B : ℝ} (hB : ∀ p, |g p| ≤ B) : ∃ C, ∀ x, |∫ᵛ y, g (x, y) ∂•ν| ≤ C := by
  have := isFiniteMeasure_variation ν
  have h (x : X) := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ν) (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (C := B) (f := fun y => g (x, y))
    (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hB (x, y)))
  exact ⟨_, fun x => (Real.norm_eq_abs _).symm.trans_le (h x)⟩

public theorem measurable_inner (ν : SignedMeasure Y) {g : X × Y → ℝ} (hg : Measurable g) : Measurable fun x => ∫ᵛ y, g (x, y) ∂•ν := by
  have := isFiniteMeasure_variation ν
  exact hg.stronglyMeasurable.integral_vectorMeasure_prod_right'.measurable

private theorem mul_flip_eq : (ContinuousLinearMap.mul ℝ ℝ).flip = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  ext
  simp

private theorem mul_eq_lsmul : ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  ext
  simp

/-- Fubini's theorem. -/
public theorem integral_prod_bdd (μ : SignedMeasure X) (ν : SignedMeasure Y) {g : X × Y → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ p, |g p| ≤ B) :
    ∫ᵛ p, g p ∂•(μ.prod ν (ContinuousLinearMap.mul ℝ ℝ)) = ∫ᵛ x, (∫ᵛ y, g (x, y) ∂•ν) ∂•μ := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation ν
  have hi : Integrable g (μ.variation.prod ν.variation) := Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [VectorMeasure.integral_prod_smul hi, mul_flip_eq]

public theorem integral_prod_symm_bdd (μ : SignedMeasure X) (ν : SignedMeasure Y) {g : X × Y → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ p, |g p| ≤ B) :
    ∫ᵛ p, g p ∂•(μ.prod ν (ContinuousLinearMap.mul ℝ ℝ)) = ∫ᵛ y, (∫ᵛ x, g (x, y) ∂•μ) ∂•ν := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation ν
  have hi : Integrable g (μ.variation.prod ν.variation) := Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [VectorMeasure.integral_prod_smul_symm hi, mul_eq_lsmul]

/-! ### Convolutions -/

section Conv

variable {G : Type*} [MeasurableSpace G]

public theorem integral_conv [Add G] [MeasurableAdd₂ G] (α ρ : SignedMeasure G) {f : G → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ᵛ x, f x ∂•(signedConv α ρ) = ∫ᵛ x, (∫ᵛ y, f (x + y) ∂•ρ) ∂•α := by
  have h2 : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  rw [signedConv, integral_map_bdd _ h2 hf hB, integral_prod_bdd α ρ (g := fun p => f (p.1 + p.2)) (hf.comp h2) fun p => hB _]

public theorem signedConv_comm [AddCommMagma G] [MeasurableAdd₂ G] (α ρ : SignedMeasure G) : signedConv α ρ = signedConv ρ α := by
  refine ext_integral fun f hf hB => ?_
  have h2 : Measurable fun p : G × G => p.1 + p.2 := measurable_add
  rw [integral_conv ρ α hf hB, signedConv, integral_map_bdd _ h2 hf hB, integral_prod_symm_bdd α ρ (g := fun p => f (p.1 + p.2)) (hf.comp h2) fun p => hB _]
  simp only [add_comm]

public theorem signedConv_assoc [AddSemigroup G] [MeasurableAdd₂ G] (α β γ : SignedMeasure G) : signedConv (signedConv α β) γ = signedConv α (signedConv β γ) := by
  refine ext_integral fun f hf hB => ?_
  have h2 : Measurable fun p : G × G => f (p.1 + p.2) := hf.comp measurable_add
  obtain ⟨C, hC⟩ := exists_bound_inner γ (g := fun p : G × G => f (p.1 + p.2)) fun p => hB _
  rw [integral_conv _ γ hf hB, integral_conv α β (f := fun x => ∫ᵛ y, f (x + y) ∂•γ) (measurable_inner γ h2) hC, integral_conv α _ hf hB]
  have h (x : G) : ∫ᵛ w, f (x + w) ∂•(signedConv β γ) = ∫ᵛ y, (∫ᵛ z, f (x + y + z) ∂•γ) ∂•β := by
    rw [integral_conv β γ (f := fun w => f (x + w)) (hf.comp (measurable_const_add x)) fun w => hB _]
    simp only [add_assoc]
  simp only [h]

public theorem map_signedConv {H : Type*} [MeasurableSpace H] [Add G] [MeasurableAdd₂ G] [Add H] [MeasurableAdd₂ H] {S : G → H} (hS : Measurable S)
    (hadd : ∀ x y, S (x + y) = S x + S y) (α ρ : SignedMeasure G) : (signedConv α ρ).map S = signedConv (α.map S) (ρ.map S) := by
  refine ext_integral fun f hf hB => ?_
  have h2 : Measurable fun p : H × H => f (p.1 + p.2) := hf.comp measurable_add
  obtain ⟨C, hC⟩ := exists_bound_inner (ρ.map S) (g := fun p : H × H => f (p.1 + p.2)) fun p => hB _
  rw [integral_map_bdd _ hS hf hB, integral_conv α ρ (f := fun x => f (S x)) (hf.comp hS) fun x => hB _, integral_conv _ _ hf hB, integral_map_bdd α hS (measurable_inner (ρ.map S) h2) hC]
  have h (x : G) : ∫ᵛ y, f (S x + y) ∂•(ρ.map S) = ∫ᵛ y, f (S (x + y)) ∂•ρ := by
    rw [integral_map_bdd ρ hS (f := fun y => f (S x + y)) (hf.comp (measurable_const_add _)) fun y => hB _]
    simp only [hadd]
  simp only [h]

public theorem signedConv_sub_left [Add G] [MeasurableAdd₂ G] (α β ρ : SignedMeasure G) : signedConv α ρ - signedConv β ρ = signedConv (α - β) ρ := by
  refine ext_integral fun f hf hB => ?_
  have h2 : Measurable fun p : G × G => f (p.1 + p.2) := hf.comp measurable_add
  obtain ⟨C, hC⟩ := exists_bound_inner ρ (g := fun p : G × G => f (p.1 + p.2)) fun p => hB _
  rw [integral_sub_bdd _ _ hf hB, integral_conv _ _ hf hB, integral_conv _ _ hf hB, integral_conv _ _ hf hB,
    integral_sub_bdd α β (f := fun x => ∫ᵛ y, f (x + y) ∂•ρ) (measurable_inner ρ h2) hC]

end Conv

public theorem map_sub_signed (μ ν : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) : μ.map φ - ν.map φ = (μ - ν).map φ := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_sub_bdd _ _ hf hB, integral_map_bdd _ hφ hf hB, integral_map_bdd _ hφ hf hB, integral_map_bdd _ hφ hf hB,
    integral_sub_bdd μ ν (f := fun x => f (φ x)) (hf.comp hφ) fun x => hB _]

/-! ### Differences of finite measures -/

public theorem signedDiff_eq_sub (κ κ' : Measure X) [IsFiniteMeasure κ] [IsFiniteMeasure κ'] : signedDiff κ 0 - signedDiff κ' 0 = signedDiff κ κ' := by
  refine VectorMeasure.ext fun s hs => ?_
  rw [_root_.sub_apply, signedDiff_apply _ _ hs, signedDiff_apply _ _ hs, signedDiff_apply _ _ hs]
  simp

/-- The contact as an integral. -/
public theorem integral_trace {k : Space → ℝ} (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) {K : ℝ} (hK : ∀ z, k z ≤ K) {m : ℕ} (μ : SignedMeasure (Fin (m + 2) → Space))
    {f : (Fin m → Space) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    ∫ᵛ z, f z ∂•(signedConfigTrace k μ) = ∫ᵛ z, k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i)) ∂•μ := by
  have hkm : Measurable fun z : Fin (m + 2) → Space => k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) := hk.comp (by fun_prop)
  have hp : Measurable fun (z : Fin (m + 2) → Space) (i : Fin m) => z (Fin.castAdd 2 i) := by fun_prop
  have h1 (ν : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure ν] : IsFiniteMeasure (configTrace k ν) ∧
      ∫ z, f z ∂configTrace k ν = ∫ z, k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f (fun i => z (Fin.castAdd 2 i)) ∂ν := by
    have h2 : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)))) := by
      refine isFiniteMeasure_withDensity ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hK _)).trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    unfold configTrace
    refine ⟨inferInstance, ?_⟩
    rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hkm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul]
  obtain ⟨p1, p2⟩ := h1 μ.toJordanDecomposition.posPart
  obtain ⟨n1, n2⟩ := h1 μ.toJordanDecomposition.negPart
  have hb (ν : Measure (Fin m → Space)) [IsFiniteMeasure ν] : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [signedConfigTrace, integral_signedDiff _ _ (hb _) (hb _), p2, n2, integral_jordan μ]
  refine integrable_bdd μ (hkm.mul (hf.comp hp)) (B := K * B) fun z => ?_
  rw [abs_mul, abs_of_nonneg (hk0 _)]
  exact mul_le_mul (hK _) (hB _) (abs_nonneg _) ((hk0 0).trans (hK 0))

/-! ### The join -/

section Join

variable {n m m' : ℕ}

/-- The points of the join without the displacement of the second configuration. -/
@[expose] public def joinBase (B : Finset (Fin n)) (p : (Fin m → Space) × (Fin m' → Space)) : Fin n → Space := joinPoints B p.1 p.2 0

public theorem measurable_joinBase (B : Finset (Fin n)) : Measurable (joinBase B : (Fin m → Space) × (Fin m' → Space) → _) :=
  (measurable_joinPoints B).comp (measurable_id.prodMk measurable_const)

public theorem joinPoints_eq (B : Finset (Fin n)) (z : Fin m → Space) (z' : Fin m' → Space) (v : Space) : joinPoints B z z' v = edgeShift Bᶜ v + joinBase B (z, z') := by
  funext i
  by_cases hi : i ∈ B <;> simp [joinBase, joinPoints, edgeShift, hi]

/-- The integral against a join. -/
public theorem integral_join (κ : Measure Space) [IsFiniteMeasure κ] (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space))
    {f : (Fin n → Space) → ℝ} (hf : Measurable f) {A : ℝ} (hA : ∀ z, |f z| ≤ A) :
    ∫ᵛ z, f z ∂•(signedJoin κ B μ μ') = ∫ᵛ p, (∫ v, f (joinPoints B p.1 p.2 v) ∂κ) ∂•(μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)) := by
  have hJ := measurable_joinPoints (m := m) (m' := m') B
  let g : (Fin m → Space) × (Fin m' → Space) → ℝ := fun p => ∫ v, f (joinPoints B p.1 p.2 v) ∂κ
  have hs : StronglyMeasurable fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => f (joinPoints B p.1.1 p.1.2 p.2) := (hf.comp hJ).stronglyMeasurable
  have hg : Measurable g := hs.integral_prod_right'.measurable
  have hb (p : (Fin m → Space) × (Fin m' → Space)) : |g p| ≤ A * κ.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun v => hA _)
  have hfin (α : Measure (Fin m → Space)) (β : Measure (Fin m' → Space)) [IsFiniteMeasure α] [IsFiniteMeasure β] : IsFiniteMeasure (measureJoin κ B α β) := by
    unfold measureJoin; infer_instance
  have hint (α : Measure (Fin m → Space)) (β : Measure (Fin m' → Space)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      ∫ z, f z ∂measureJoin κ B α β = ∫ p, g p ∂(α.prod β) := by
    rw [measureJoin, integral_map hJ.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound hs.aestronglyMeasurable A (Filter.Eventually.of_forall fun p => hA _))
  have i1 (α : Measure (Fin n → Space)) [IsFiniteMeasure α] : Integrable f α := Integrable.of_bound hf.aestronglyMeasurable A (Filter.Eventually.of_forall hA)
  have i2 (α : Measure ((Fin m → Space) × (Fin m' → Space))) [IsFiniteMeasure α] : Integrable g α := Integrable.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  have hx (x : Fin m → Space) : Integrable (fun y => g (x, y)) μ'.variation := integrable_bdd μ' (hg.comp measurable_prodMk_left) fun y => hb _
  have hj (β : Measure (Fin m' → Space)) [IsFiniteMeasure β] : Integrable (fun x => ∫ y, g (x, y) ∂β) μ.variation := (i2 (μ.variation.prod β)).integral_prod_left
  change _ = ∫ᵛ p, g p ∂•_
  rw [signedJoin, integral_signedDiff _ _ (i1 _) (i1 _), integral_add_measure (i1 _) (i1 _), integral_add_measure (i1 _) (i1 _), hint, hint, hint, hint,
    integral_prod_bdd μ μ' hg hb]
  simp only [fun x => integral_jordan μ' (hx x)]
  rw [VectorMeasure.integral_fun_sub (hj _) (hj _), integral_jordan μ (hj _), integral_jordan μ (hj _), integral_prod _ (i2 _), integral_prod _ (i2 _),
    integral_prod _ (i2 _), integral_prod _ (i2 _)]
  ring

/-- The join is the convolution of the law of the displacement of the points with labels in `Bᶜ` with the join without a displacement. -/
public theorem signedJoin_eq_conv (κ : Measure Space) [IsFiniteMeasure κ] (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space)) (μ' : SignedMeasure (Fin m' → Space)) :
    signedJoin κ B μ μ' = signedConv ((signedDiff κ 0).map (edgeShift Bᶜ)) ((μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).map (joinBase B)) := by
  refine ext_integral fun f hf hA => ?_
  have hE := measurable_edgeShift (Bᶜ : Finset (Fin n))
  have hJ := measurable_joinBase (m := m) (m' := m') B
  have h2 : Measurable fun p : (Fin n → Space) × (Fin n → Space) => f (p.1 + p.2) := hf.comp measurable_add
  obtain ⟨C, hC⟩ := exists_bound_inner ((signedDiff κ 0).map (edgeShift Bᶜ)) (g := fun p : (Fin n → Space) × (Fin n → Space) => f (p.1 + p.2)) fun p => hA _
  rw [integral_join κ B μ μ' hf hA, signedConv_comm, integral_conv _ _ hf hA,
    integral_map_bdd _ hJ (measurable_inner ((signedDiff κ 0).map (edgeShift Bᶜ)) h2) hC]
  congr 1
  funext p
  have i1 (α : Measure Space) [IsFiniteMeasure α] : Integrable (fun v => f (joinBase B p + edgeShift Bᶜ v)) α :=
    Integrable.of_bound (hf.comp ((measurable_const_add _).comp hE)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => hA _)
  rw [integral_map_bdd _ hE (f := fun y => f (joinBase B p + y)) (hf.comp (measurable_const_add _)) fun y => hA _, integral_signedDiff _ _ (i1 _) (i1 _),
    integral_zero_measure, sub_zero]
  simp only [joinPoints_eq, add_comm]

/-- The change of a join if the law of the displacement is replaced. -/
public theorem signedJoin_sub (κ κ' : Measure Space) [IsFiniteMeasure κ] [IsFiniteMeasure κ'] (B : Finset (Fin n)) (μ : SignedMeasure (Fin m → Space))
    (μ' : SignedMeasure (Fin m' → Space)) :
    signedJoin κ B μ μ' - signedJoin κ' B μ μ' =
      signedConv ((signedDiff κ κ').map (edgeShift Bᶜ)) ((μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)).map (joinBase B)) := by
  rw [signedJoin_eq_conv, signedJoin_eq_conv, signedConv_sub_left, map_sub_signed _ _ (measurable_edgeShift _), signedDiff_eq_sub]

end Join

end Phi44Eps.Proofs.LatticeOps
