module

public import SigmaModel.Proofs.Range.Local.RangeLimit
import all SigmaModel.Proofs.Range.Local.RangeLimit
import all SigmaModel.Proofs.FormCalc.Restrict.Adjoint
public import SigmaModel.Proofs.Range.Local.Cylinder

/-!
# The exterior derivative of the local form (P2:L6526–L6535)

The two-form `T = dY` of `RangeLocalApproximation`, from the exterior gradients `d_{I^c} a_s` of the
components of `Y`, and its norm.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg FormCalc FormCalc.Restrict Bg.FormSmoothing

variable {n t w : ℕ}

private theorem sum_extend {ι M : Type*} [AddCommMonoid M] {I J : Finset ι} (h : I ⊆ J) (G : I → M)
    [∀ x : ι, Decidable (x ∈ I)] :
    ∑ x : J, (if hx : (x : ι) ∈ I then G ⟨x, hx⟩ else 0) = ∑ x : I, G x := by
  let f (x : ι) : M := if hx : x ∈ I then G ⟨x, hx⟩ else 0
  have h1 : ∑ x : I, G x = ∑ x : I, f x := Finset.sum_congr rfl fun x _ => by simp [f]
  rw [h1, Finset.sum_coe_sort I f, Finset.sum_subset h fun x _ hx => by simp [f, hx]]
  exact Finset.sum_coe_sort J f

/-- The norm of the ambient two-form at one configuration. -/
private theorem two_sum {J : Finset (Site t w)} (V : Idx J n 2 → ℂ) :
    ∑' p : Site t w × Site t w, ENNReal.ofReal (‖twoRead J n p (arr V)‖ ^ 2) =
      ENNReal.ofReal (∑ a : J × Fin n, ∑ b : J × Fin n, ‖V ![a, b]‖ ^ 2) := by
  classical
  rw [tsum_eq_sum (s := J ×ˢ J) fun p hp => by
    rw [twoRead_off fun h => hp (Finset.mem_product.2 h)]; simp]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  congr 1
  rw [Finset.sum_product, ← Finset.sum_coe_sort J, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_coe_sort J]
  have h1 (z : J) : ‖twoRead J n ((x : Site t w), (z : Site t w)) (arr V)‖ ^ 2 =
      ∑ i, ∑ j, ‖V ![(x, i), (z, j)]‖ ^ 2 := by
    rw [twoRead_arr, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp
  simp_rw [h1, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private theorem gradient_sum {J : Finset (Site t w)} (d : Site t w → EuclideanSpace ℂ (Fin n)) :
    ENNReal.ofReal (∑ a : J × Fin n, ‖d a.1 a.2‖ ^ 2) ≤ ∑' z, ENNReal.ofReal (‖d z‖ ^ 2) := by
  have h1 : ∑ a : J × Fin n, ‖d a.1 a.2‖ ^ 2 = ∑ z ∈ J, ‖d z‖ ^ 2 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun z _ => (EuclideanSpace.norm_sq_eq (d z)).symm
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.sum_le_tsum J

open Classical in
/-- The norm of the two-form with components `∑_s D_s ∧ dq_s`. -/
private theorem two_form_norm {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    {I J : Finset (Site t w)} (hIJ : I ⊆ J) (da : I → Fin n → FormL2 μ)
    (hoff : ∀ x i, ∀ᵐ q ∂μ, ∀ z ∈ I, da x i (q, z) = 0)
    (D : J × Fin n → Config J n → Idx J n 1 → ℂ)
    (hD : ∀ (x : I) i, ∀ᵐ q ∂μ, ∀ (z : J) (j : Fin n),
      da x i (q, (z : Site t w)) j = D (⟨x, hIJ x.2⟩, i) (J.restrict q) fun _ => (z, j))
    (hD0 : ∀ s : J × Fin n, (s.1 : Site t w) ∉ I → ∀ q K, D s q K = 0) {T : TwoFormL2 μ}
    (hT : T =ᵐ[μ.prod Measure.count] fun z => twoRead J n z.2
      (arr (wedgeTwo (J.restrict z.1) fun s a => D s (J.restrict z.1) fun _ => a))) :
    ‖T‖ / √2 ≤ √(∑ x, ∑ i, ‖da x i‖ ^ 2) := by
  let R (x : I) (i : Fin n) (q : Config (Site t w) n) : ℝ≥0∞ :=
    ∑' z, ENNReal.ofReal (‖da x i (q, z)‖ ^ 2)
  have hR (x : I) (i : Fin n) : Measurable (R x i) := by
    refine Measurable.tsum fun z => ?_
    exact (((Lp.stronglyMeasurable (da x i)).measurable.comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal
  have hpt : ∀ᵐ q ∂μ, ∑' p, ENNReal.ofReal (‖T (q, p)‖ ^ 2) ≤ 2 * ∑ x, ∑ i, R x i q := by
    filter_upwards [Measure.ae_ae_of_ae_prod hT, ae_all_iff.2 fun x => ae_all_iff.2 (hoff x),
      ae_all_iff.2 fun x => ae_all_iff.2 (hD x)] with q hq h0 h1
    have hq' (p : Site t w × Site t w) : T (q, p) = twoRead J n p
        (arr (wedgeTwo (J.restrict q) fun s a => D s (J.restrict q) fun _ => a)) :=
      Measure.ae_count_iff.1 hq p
    simp_rw [hq']
    rw [two_sum]
    have h2 := wedgeTwo_sq_le {x : J | (x : Site t w) ∈ I} (J.restrict q)
      (fun s a => D s (J.restrict q) fun _ => a) (fun s a hs => hD0 s hs _ _) (fun s a haI => by
        by_cases hs : (s.1 : Site t w) ∈ I
        · have h3 := h1 ⟨s.1, hs⟩ s.2 a.1 a.2
          rw [h0 ⟨s.1, hs⟩ s.2 a.1 haI] at h3
          exact h3.symm
        · exact hD0 s hs _ _)
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ?_ 2
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _,
      Fintype.sum_prod_type, ← sum_extend hIJ fun x => ∑ i, R x i q]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : (x : Site t w) ∈ I
    · rw [dite_eq_left hx]
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (le_of_eq ?_) (gradient_sum (J := J) fun z => da ⟨x, hx⟩ i (q, z))
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [h1 ⟨x, hx⟩ i a.1 a.2]
    · rw [dite_eq_right hx]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      simp [hD0 (x, i) hx]
  have hsq : ENNReal.ofReal (‖T‖ ^ 2) ≤ ENNReal.ofReal (2 * ∑ x, ∑ i, ‖da x i‖ ^ 2) := by
    rw [field_norm_sq]
    refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun x _ =>
        Finset.measurable_fun_sum _ fun i _ => hR x i),
      lintegral_finsetSum _ fun x _ => Finset.measurable_fun_sum _ fun i _ => hR x i,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_finsetSum _ fun i _ => hR x i, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => (field_norm_sq (da x i)).symm
  have hnn : 0 ≤ ∑ x, ∑ i, ‖da x i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsq
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith

private theorem adjoint_enlarge {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    {I J : Finset (Site t w)} (hIJ : I ⊆ J) {Y : FormL2 μ} {h : FunL2 μ}
    (hY : WaveLayer.siteMask (I : Set (Site t w)) Y = Y)
    (hadj : GraphAdjoint (partialGraph μ (I : Set (Site t w))) Y h) :
    GraphAdjoint (partialGraph μ (J : Set (Site t w))) Y h := by
  intro p hp
  have h1 := hadj _ (WaveLayer.partial_mask (J : Set (Site t w)) I (Finset.coe_subset.2 hIJ) p hp)
  rw [WaveLayer.maskPair_apply] at h1
  change ⟪h, p.fst⟫_ℂ = ⟪Y, WaveLayer.siteMask (I : Set (Site t w)) p.snd⟫_ℂ at h1
  rwa [← WaveLayer.mask_inner, hY] at h1

/-- A square integrable function is its own class. -/
private theorem function_class {κ : Type} [Fintype κ] {ν : Measure (Config κ n)} {H : Config κ n → ℂ}
    (hm : MemLp H 2 ν) : IsClass (cls ν fun q => funArr (H q)) fun q => funArr (H q) := by
  refine (FieldClass.proof ℂ κ n 0 ν).1 _ ?_ (.of_forall fun q => ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩)
  have h1 : AEStronglyMeasurable (fun q => arr (funArr (ι := κ) (n := n) (H q))) ν :=
    arr_aesm fun _ => hm.aestronglyMeasurable
  refine MemLp.of_le hm h1 (.of_forall fun q => ?_)
  rw [EuclideanSpace.norm_eq]
  simp [arr, funArr]

private theorem zero_class {κ : Type} [Fintype κ] {ν : Measure (Config κ n)} {p : ℕ} :
    IsClass (0 : FormSp ℂ ν p) fun _ _ => 0 := by
  refine (Lp.coeFn_zero _ 2 ν).trans (.of_forall fun q => ?_)
  apply PiLp.ext
  intro K
  simp [arr]

/-- The exterior derivative of a one-form from its components, for components which may vanish. -/
private theorem form_derivative {κ : Type} [Fintype κ] {ν : Measure (Config κ n)} [IsFiniteMeasure ν]
    (s : κ → ℝ) (A : κ × Fin n → Config κ n → ℂ) (D : κ × Fin n → Config κ n → Idx κ n 1 → ℂ)
    (h : ∀ b, (∃ (V : FormSp ℂ ν 0) (T : FormSp ℂ ν 1), IsClass V (fun q => funArr (A b q)) ∧
      IsClass T (D b) ∧ WithLp.toLp 2 (V, T) ∈ extGraph ℂ ν s 0) ∨ (A b = fun _ => 0) ∧ D b = fun _ _ => 0)
    {y : FormSp ℂ ν 1} (hy : IsClass y fun q => oneArr fun x i => A (x, i) q) :
    ∃ T : FormSp ℂ ν 2, IsClass T (fun q => wedgeTwo q fun b a => D b q fun _ => a) ∧
      WithLp.toLp 2 (y, T) ∈ extGraph ℂ ν s 1 := by
  have hpair (b : κ × Fin n) : IsClass (cls ν fun q => funArr (A b q)) (fun q => funArr (A b q)) ∧
      IsClass (cls ν (D b)) (D b) ∧
      WithLp.toLp 2 (cls ν (fun q => funArr (A b q)), cls ν (D b)) ∈ extGraph ℂ ν s 0 := by
    rcases h b with ⟨V, T, hV, hT, hG⟩ | ⟨hA, hD⟩
    · rw [cls_eq hV, cls_eq hT]
      exact ⟨hV, hT, hG⟩
    · have h1 : IsClass (0 : FormSp ℂ ν 0) (fun q => funArr (A b q)) := by rw [hA]; exact zero_class
      have h2 : IsClass (0 : FormSp ℂ ν 1) (D b) := by rw [hD]; exact zero_class
      rw [cls_eq h1, cls_eq h2]
      exact ⟨h1, h2, Submodule.zero_mem _⟩
  obtain ⟨-, hW₂, hW⟩ := wedge_mem s A D hpair
  have hyW : cls ν (fun q => wedgeOne q fun b => A b q) = y := by
    refine cls_eq ?_
    filter_upwards [hy, y.2] with q h1 h2
    have h3 : arr (oneArr fun x i => A (x, i) q) ∈ fibre ℂ q 1 := by
      rwa [show y.val q = _ from h1] at h2
    rw [h1, wedgeOne_tangential q (fun b => A b q) h3]
  rw [hyW] at hW
  exact ⟨_, hW₂, hW⟩

open Classical in
/-- Extend the components by zero to all labels in `J`. -/
private noncomputable def extA {I J : Finset (Site t w)} (α : I → Fin n → Config J n → ℂ)
    (b : J × Fin n) (q : Config J n) : ℂ :=
  if hb : (b.1 : Site t w) ∈ I then α ⟨b.1, hb⟩ b.2 q else 0

open Classical in
/-- The slices of the exterior gradients, extended by zero. -/
private noncomputable def extD {μ : Measure (Config (Site t w) n)} {I J : Finset (Site t w)}
    (da : I → Fin n → FormL2 μ) (η : Config (Site t w) n) (b : J × Fin n) (q : Config J n) :
    Idx J n 1 → ℂ :=
  if hb : (b.1 : Site t w) ∈ I then
    oneArr fun (z : J) (j : Fin n) => da ⟨b.1, hb⟩ b.2 (glue J q η, (z : Site t w)) j else fun _ => 0

open Classical in
/-- The limit, from the slices at one exterior configuration. -/
private theorem limit_of_base (hn : 3 ≤ n) {β : ℝ} {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsLaw β μ) {I J : Finset (Site t w)} (hIJ : BondsInside I J)
    {h : FunL2 μ} {Y : FormL2 μ} {da : I → Fin n → FormL2 μ} (α : I → Fin n → Config J n → ℂ)
    (H : Config J n → ℂ) (η₀ : Config (Site t w) n)
    (hYα : ∀ᵐ q ∂μ, ∀ (x : I) (i : Fin n), Y (q, (x : Site t w)) i = α x i (J.restrict q))
    (hYoff : ∀ᵐ q ∂μ, ∀ x ∉ I, Y (q, x) = 0) (hdoff : ∀ x i, ∀ᵐ q ∂μ, ∀ z ∈ I, da x i (q, z) = 0)
    (hH : h =ᵐ[μ] fun q => H (J.restrict q))
    {φ₀ h₀ : FormSp ℂ (condLaw β J η₀) 0} {y : FormSp ℂ (condLaw β J η₀) 1}
    {s s' : J → ℝ} (hs : ∀ x : J, x.val ∈ I → s x = 1 ∧ s' x = 0)
    (hs' : ∀ x : J, x.val ∉ I → s x = 0 ∧ s' x = 1)
    (hφy : WithLp.toLp 2 (φ₀, y) ∈ extGraph ℂ (condLaw β J η₀) s 0)
    (hy : IsClass y fun q => oneArr fun x i => extA α (x, i) q)
    (hh₀ : IsClass h₀ fun q => funArr (H q))
    (hadj : GraphAdjoint (extGraph ℂ (condLaw β J η₀) (fun _ => 1) 0) y h₀)
    (hD₀ : ∀ (x : I) i,
      let D := fun q => oneArr fun (z : J) (j : Fin n) => da x i (glue J q η₀, (z : Site t w)) j
      (∃ (V : FormSp ℂ (condLaw β J η₀) 0) (T : FormSp ℂ (condLaw β J η₀) 1),
        IsClass V (fun q => funArr (α x i q)) ∧ IsClass T D ∧ WithLp.toLp 2 (V, T) ∈
          extGraph ℂ (condLaw β J η₀) s' 0) ∧
      ∀ᵐ q ∂μ, ∀ (z : J) (j : Fin n), da x i (q, (z : Site t w)) j = D (J.restrict q) fun _ => (z, j)) :
    ∃ T : TwoFormL2 μ, (Y, T, h) ∈ rangeFormGraph μ I J ∧ ‖T‖ / √2 ≤ √(∑ x, ∑ i, ‖da x i‖ ^ 2) := by
  have hn0 : 0 < n := by omega
  have : IsProbabilityMeasure (condLaw β J η₀) := isProbabilityMeasure_condLaw hn0 β J η₀
  obtain ⟨T₀, hT₀, hG₀⟩ := form_derivative _ (extA α) (extD da η₀) (fun b => by
    by_cases hb : (b.1 : Site t w) ∈ I
    · refine Or.inl ?_
      have h1 : extA α b = α ⟨b.1, hb⟩ b.2 := funext fun q => dite_eq_left hb
      have h2 : extD da η₀ b = fun q => oneArr fun (z : J) (j : Fin n) =>
          da ⟨b.1, hb⟩ b.2 (glue J q η₀, (z : Site t w)) j := funext fun q => dite_eq_left hb
      rw [h1, h2]
      exact (hD₀ ⟨b.1, hb⟩ b.2).1
    · exact Or.inr ⟨funext fun q => dite_eq_right hb, funext fun q => dite_eq_right hb⟩) hy
  obtain ⟨c, hc⟩ := condLaw_potential hn0 β J η₀
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => bondPotential β J η₀ u + c) :=
    (bondPotential_smooth β J η₀).add contDiff_const
  obtain ⟨b, hb, hbc, l₁, l₂, l₀⟩ := smooth_forms_of_eq (by omega) hc hU
    (fun x => by
      by_cases hx : (x : Site t w) ∈ I
      · rw [(hs x hx).1, (hs x hx).2, add_zero]
      · rw [(hs' x hx).1, (hs' x hx).2, zero_add]) hφy hG₀ hadj
  simp_rw [codiff_shift] at hbc l₀
  obtain ⟨T, hT, hTr⟩ := ambient_limit hn0 hμ hIJ η₀ b
    (fun k q x i hx => hb k q x i (hs' x hx).1) hy hT₀ hh₀ hbc l₁ l₂ l₀ (Y := Y) (h := h)
    (ae_labels fun x => by
      filter_upwards [hYα, hYoff] with q h1 h2
      rw [oneRead_arr]
      apply PiLp.ext
      intro i
      by_cases hx : x ∈ I
      · simp only [dite_eq_left (hIJ.1 hx), oneArr, extA, dite_eq_left hx]
        exact h1 ⟨x, hx⟩ i
      · rw [h2 x hx]
        by_cases hxJ : x ∈ J <;> simp [hxJ, oneArr, extA, hx])
    (hH.mono fun q hq => hq.trans (zeroRead_arr (J := J) (funArr (H (J.restrict q)))).symm)
  refine ⟨T, hT, two_form_norm hIJ.1 da hdoff (extD da η₀) (fun x i => ?_) (fun b hb q K => ?_) hTr⟩
  · filter_upwards [(hD₀ x i).2] with q hq z j
    rw [hq z j]
    simp [extD]
  · simp [extD, hb]

private theorem off_zero {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ] (S : Set (Site t w))
    (d : FormL2 μ) (h : WaveLayer.siteMask S d = d) : ∀ᵐ q ∂μ, ∀ x ∉ S, d (q, x) = 0 := by
  have h1 := WaveLayer.siteMask_ae S d
  rw [h] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with q hq x hx
  have h2 := Measure.ae_count_iff.1 hq x
  rwa [ite_eq_right hx] at h2

/-- The class of `h` in the conditional law. -/
private theorem conditional_function (hn : 0 < n) {β : ℝ} {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsLaw β μ) {J : Finset (Site t w)} {h : FunL2 μ}
    {H : Config J n → ℂ} (hHm : Measurable H) (hH : h =ᵐ[μ] fun q => H (J.restrict q))
    (η₀ : Config (Site t w) n) :
    IsClass (cls (condLaw β J η₀) fun q => funArr (H q)) fun q => funArr (H q) := by
  obtain ⟨c, hc, hle⟩ := DifferenceGraph.conditional_domination (n := n) hn β J
  obtain ⟨c', hc', -, hle'⟩ := DifferenceGraph.marginal_domination hn β μ hμ J
  have h1 : MemLp H 2 (μ.map J.restrict) :=
    (memLp_map_measure_iff hHm.aestronglyMeasurable J.measurable_restrict.aemeasurable).2
      ((memLp_congr_ae hH).1 (Lp.memLp h))
  exact function_class ((h1.of_measure_le_smul hc' hle').of_measure_le_smul hc (hle η₀).1)

open Classical in
/-- The slice of `Y` has the components `α`, extended by zero. -/
private theorem slice_components {μ : Measure (Config (Site t w) n)} {β : ℝ} {I J : Finset (Site t w)}
    {Y : FormL2 μ} {α : I → Fin n → Config J n → ℂ} {η₀ : Config (Site t w) n}
    (hα : ∀ᵐ q ∂condLaw β J η₀, ∀ (x : I) (i : Fin n),
      Y (glue J q η₀, (x : Site t w)) i = α x i (J.restrict (glue J q η₀)))
    (hoff : ∀ᵐ q ∂condLaw β J η₀, ∀ x ∉ I, Y (glue J q η₀, x) = 0) :
    ∀ᵐ q ∂condLaw β J η₀, (oneArr fun (x : J) i => Y (glue J q η₀, (x : Site t w)) i) =
      oneArr fun (x : J) i => extA α (x, i) q := by
  have hrestrict (q : Config J n) : J.restrict (glue J q η₀) = q := by
    funext x
    exact glue_of_mem q η₀ x.property
  filter_upwards [hα, hoff] with q h1 h2
  funext K
  change Y (glue J q η₀, ((K 0).1 : Site t w)) (K 0).2 = extA α ((K 0).1, (K 0).2) q
  by_cases hx : ((K 0).1 : Site t w) ∈ I
  · simp only [extA, dite_eq_left hx]
    rw [h1 ⟨_, hx⟩, hrestrict]
  · simp only [extA, dite_eq_right hx]
    rw [h2 _ hx]
    rfl

/-- The form `Y` is a limit of smooth forms with labels in `I` in the spins of `J`, in the joint graph
norm of the divergence and the exterior derivative. The norm of `T = dY` is at most that of the
exterior gradients of the components of `Y`. -/
theorem exists_range_limit (hn : 3 ≤ n) {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsLaw β μ) {I J : Finset (Site t w)} (hIJ : BondsInside I J) {φ h : FunL2 μ} {Y : FormL2 μ}
    {a : I → Fin n → FunL2 μ} {da : I → Fin n → FormL2 μ}
    (hφ : WithLp.toLp 2 (φ, Y) ∈ partialGraph μ (I : Set (Site t w)))
    (hadj : GraphAdjoint (partialGraph μ (I : Set (Site t w))) Y h) (hh : RangeSupported J h)
    (hY : IsRangeComponents I Y a) (ha : ∀ x i, RangeSupported J (a x i))
    (hda : ∀ x i, WithLp.toLp 2 (a x i, da x i) ∈ partialGraph μ (I : Set (Site t w))ᶜ) :
    ∃ T : TwoFormL2 μ, (Y, T, h) ∈ rangeFormGraph μ I J ∧ ‖T‖ / √2 ≤ √(∑ x, ∑ i, ‖da x i‖ ^ 2) := by
  have hn0 : 0 < n := by omega
  have hmask : WaveLayer.siteMask (I : Set (Site t w)) Y = Y := WaveLayer.partial_supported _ _ hφ
  have hYoff : ∀ᵐ q ∂μ, ∀ x ∉ I, Y (q, x) = 0 := off_zero (I : Set (Site t w)) Y hmask
  have hdoff (x : I) (i : Fin n) : ∀ᵐ q ∂μ, ∀ z ∈ I, da x i (q, z) = 0 :=
    (off_zero _ (da x i) (WaveLayer.partial_supported _ _ (hda x i))).mono fun q hq z hz =>
      hq z (Set.notMem_compl_iff.2 hz)
  obtain ⟨H, hHm, hH⟩ := hh
  choose α hαm hα using ha
  have hYα : ∀ᵐ q ∂μ, ∀ (x : I) (i : Fin n), Y (q, (x : Site t w)) i = α x i (J.restrict q) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun i => ?_
    filter_upwards [hY x i, hα x i] with q h1 h2
    rw [← h1, h2]
  have b1 := WaveLayer.partial_fibre hn0 β J (hμ.2 J) (I : Set (Site t w)) φ Y hφ
  have b2 := slice_adjoint J hn0 (hμ.2 J) (adjoint_enlarge hIJ.1 hmask hadj)
  have b3 := ConditionalWave.ae_glue hn0 J (hμ.2 J) hH
  have b4 := ConditionalWave.ae_glue hn0 J (hμ.2 J) hYα
  have b5 := ConditionalWave.ae_glue hn0 J (hμ.2 J) hYoff
  have b6 := ae_all_iff.2 fun x => ae_all_iff.2 fun i =>
    ae_base_slice hn0 J (hμ.2 J) (I : Set (Site t w))ᶜ (a x i) (da x i) (α x i) (hα x i) (hda x i)
  obtain ⟨η₀, c1, c2, c3, c4, c5, c6⟩ := (b1.and (b2.and (b3.and (b4.and (b5.and b6))))).exists
  clear b1 b2 b3 b4 b5 b6
  have hh₀ := conditional_function hn0 hμ hHm hH η₀
  have hrestrict (q : Config J n) : J.restrict (glue J q η₀) = q := by
    funext x
    exact glue_of_mem q η₀ x.property
  obtain ⟨-, hyc, hφy⟩ := c1
  have hy := hyc.trans ((slice_components c4 c5).mono fun q hq => congrArg arr hq)
  have hh : IsClass (cls (condLaw β J η₀) fun q => funArr (H q)) fun q => funArr (h (glue J q η₀)) := by
    refine hh₀.trans (c3.mono fun q hq => ?_)
    simp only [hrestrict] at hq
    simp only [hq]
  have hadj₀ := c2 _ _ hyc hh
  clear c2 c3 c4 c5 hyc hh hmask hY hα hαm hHm hφ hadj hda
  refine limit_of_base hn hμ hIJ α H η₀ hYα hYoff hdoff hH (fun x hx => ?_) (fun x hx => ?_) hφy hy hh₀
    hadj₀ c6
  · simp [hx]
  · simp [hx]

end SigmaModel.RangeLocal
