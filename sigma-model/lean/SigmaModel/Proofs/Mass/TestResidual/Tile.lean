module

public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.Dual
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing
public import SigmaModel.Proofs.Screen.Interior.Energy
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres

/-! Conditional tile pairings for MassTestResidualBound, L6326–L6335. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.MassTestResidual

open FormCalc Bg

noncomputable section

variable {n R : ℕ} [NeZero R]

/-- The degree-one array norm is the sum of squared site components. -/
theorem one_norm_sq {ι : Type*} [Fintype ι] (D : Arr ℝ ι n 1) :
    ‖D‖ ^ 2 = ∑ x : ι, ∑ i : Fin n, (D (fun _ => (x, i))) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  let e : (ι × Fin n) ≃ Idx ι n 1 :=
    ⟨fun p _ => p, fun I => I 0, fun _ => rfl,
      fun I => funext fun k => congrArg I (Subsingleton.elim 0 k)⟩
  rw [← e.sum_comp]
  simp [e, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

/-- The ordinary Euclidean pairing in degree one. -/
theorem one_inner {ι : Type*} [Fintype ι] (U D : Arr ℝ ι n 1) :
    ⟪U, D⟫_ℝ = ∑ x : ι, ∑ i : Fin n, U (fun _ => (x, i)) * D (fun _ => (x, i)) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  let e : (ι × Fin n) ≃ Idx ι n 1 :=
    ⟨fun p _ => p, fun I => I 0, fun _ => rfl,
      fun I => funext fun k => congrArg I (Subsingleton.elim 0 k)⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [e, mul_comm]

theorem one_arr_apply {ι : Type*} [Fintype ι] (W : Idx ι n 1 → ℝ) (I : Idx ι n 1) :
    arr W I = W I := by simp [arr]

private theorem smooth_gradient_closed {ι : Type} [Fintype ι]
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (b : Smooth ℝ ι n 0) (c : ℝ) :
    WithLp.toLp 2 (cls ν (b.ext (fun _ => 1)), (0 : FormSp ℝ ν 2)) ∈
      extGraph ℝ ν (fun _ => c) 1 := by
  have h := (Bg.SmoothFormClass.proof ℝ ι n 1 (b.d (fun _ => 1)) (fun _ => c)).2.2 ν
  have he : (b.d (fun _ => 1)).ext (fun _ => c) = 0 := by
    funext q J
    have hz := congrFun (congrFun (b.ext_d (fun _ => 1)) q) J
    simp only [Smooth.ext, RCLike.ofReal_real_eq_id, id_eq, mul_one, Pi.zero_apply] at hz ⊢
    calc
      _ = c * (∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) *
          fderiv ℝ (b.d (fun _ => 1)).toFun (ambient q) (frame q (J k))
            (fun l => frame q (J (k.succAbove l)))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [hz, mul_zero]
  rw [b.val_d, he] at h
  have hz : cls ν (0 : Config ι n → Idx ι n 2 → ℝ) = 0 := by
    have he' : (fun q : Config ι n => arr ((0 : Config ι n → Idx ι n 2 → ℝ) q)) =
        (0 : Config ι n → Arr ℝ ι n 2) := by
      funext q
      apply PiLp.ext
      intro I
      simp [arr]
    rw [cls, he']
    simp
  rw [hz] at h
  exact h.2.2

/-- The pointwise rotation pairing and the local gradient energy on a set of sites. -/
@[expose] def tileAction (Q : Finset (Site R R)) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (q : Config (Site R R) n) : ℝ :=
  ∑ x ∈ Q, ∑ i : Fin n, rotField A q x i * W q (fun _ => (x, i))

@[expose] def tileEnergy (Q : Finset (Site R R))
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (q : Config (Site R R) n) : ℝ :=
  ∑ x ∈ Q, ∑ i : Fin n, (W q (fun _ => (x, i))) ^ 2

private theorem rotation_cost_nonneg {ι : Type} [Fintype ι]
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 < h) (p : Fin n × Fin n) :
    0 ≤ rotCost ν (β / h ^ 2) (planeGen p.1 p.2) := by
  have hc' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  apply (mul_nonneg_iff_of_pos_left hc').mp
  rw [FormCalc.Cost.rotation_cost_pair ν hc β h hβ hh _ (CostSmooth.plane_skew p.1 p.2)]
  exact sq_nonneg _

private theorem rotation_cost_trace_le {ι : Type} [Fintype ι]
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι)
    (β h : ℝ) (hβ : 0 < β) (hh : 0 < h) (a : Fin n × Fin n) (ha : a ∈ planes n) :
    rotCost ν (β / h ^ 2) (planeGen a.1 a.2) ≤ traceCost ν (β / h ^ 2) := by
  let f (p : Fin n × Fin n) : ℝ := rotCost ν (β / h ^ 2) (planeGen p.1 p.2)
  change f a ≤ ∑ p ∈ planes n, f p
  have hf : ∀ p ∈ planes n, 0 ≤ f p := fun p _ => rotation_cost_nonneg ν hc β h hβ hh p
  exact Finset.single_le_sum hf ha

theorem rotation_pair_trace {ι : Type} [Fintype ι] (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (hc : 0 < Fintype.card ι) (β h : ℝ) (hβ : 0 < β) (hh : 0 < h)
    (a : Fin n × Fin n) (ha : a ∈ planes n) :
    ‖minPair (extGraph ℝ ν (fun _ => h / √β) 1)
      (oneCls ℝ ν (rotField (planeGen a.1 a.2)))‖ ≤
        √(Fintype.card ι * traceCost ν (β / h ^ 2)) := by
  have hcost := FormCalc.Cost.rotation_cost_pair ν hc β h hβ hh
    (planeGen a.1 a.2) (CostSmooth.plane_skew a.1 a.2)
  calc
    _ = √(minCost (fun _ => h / √β) (oneCls ℝ ν (rotField (planeGen a.1 a.2)))) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(Fintype.card ι * rotCost ν (β / h ^ 2) (planeGen a.1 a.2)) :=
      congrArg Real.sqrt hcost.symm
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (rotation_cost_trace_le ν hc β h hβ hh a ha) (by positivity))

theorem continuous_rot_component {ι : Type*} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : ι) (i : Fin n) : Continuous fun q : Config ι n => rotField A q x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) |>.toFun A).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x)))

omit [NeZero R] in
private theorem fibre_norm {β : ℝ} (Q : Finset (Site R R)) (η : Config (Site R R) n)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (T : FormSp ℝ (condLaw β Q η) 1) (hT : IsClass T (boxArr Q W η)) :
    ‖T‖ = √(∫ q, tileEnergy Q W (glue Q q η) ∂condLaw β Q η) := by
  rw [← Real.sqrt_sq (norm_nonneg T), Subdivision.class_norm_sq hT]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with q
  rw [one_norm_sq]
  simp only [one_arr_apply, boxArr, tileEnergy]
  exact Finset.sum_coe_sort Q (fun x => ∑ i : Fin n, (W (glue Q q η) (fun _ => (x, i))) ^ 2)

private theorem fibre_inner {β : ℝ} (hn : 0 < n) (Q : Finset (Site R R))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (T : FormSp ℝ (condLaw β Q η) 1) (hT : IsClass T (boxArr Q W η)) :
    ⟪oneCls ℝ (condLaw β Q η) (rotField A), T⟫_ℝ =
      ∫ q, tileAction Q A W (glue Q q η) ∂condLaw β Q η := by
  let := isProbabilityMeasure_condLaw hn β Q η
  have hu : MemLp (fun q => arr (oneArr fun x i => rotField A q x i)) 2 (condLaw β Q η) := by
    apply Continuous.memLp_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact FibreFields.continuous_arr.comp
      (continuous_pi fun I => continuous_rot_component A (I 0).1 (I 0).2)
  unfold oneCls
  rw [FibreFields.inner_cls_of_class _ _ _ hT]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ite_eq_left hu]
  apply integral_congr_ae
  filter_upwards [] with q
  rw [one_inner]
  simp only [one_arr_apply, oneArr, boxArr, tileAction]
  rw [← Finset.sum_coe_sort Q]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  unfold rotField
  rw [glue_of_mem q η x.property]

private theorem fibre_pair (hn : 0 < n) (β h : ℝ) (hβ : 0 < β) (hh : 0 < h)
    (Q : Finset (Site R R)) (hQ : Q.Nonempty) (a : Fin n × Fin n) (ha : a ∈ planes n)
    (η : Config (Site R R) n) (v : Smooth ℝ (Site R R) n 0) :
    let W := v.ext (fun _ => 1)
    let ν := condLaw β Q η
    |∫ q, tileAction Q (planeGen a.1 a.2) W (glue Q q η) ∂ν| ≤
      Real.sqrt (Q.card * traceCost ν (β / h ^ 2)) *
        Real.sqrt (∫ q, tileEnergy Q W (glue Q q η) ∂ν) := by
  intro W ν
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  obtain ⟨b, _, hb⟩ := SmoothFormFix.proof ℝ (Site R R) Q n 0 Subtype.val
    Subtype.val_injective η (fun q => glue Q q η)
    (fun q x => glue_of_mem q η x.property)
    (fun q x hx => glue_of_notMem q η (fun hx' => hx ⟨⟨x, hx'⟩, rfl⟩)) v
  have hb' : b.ext (fun _ => 1) = boxArr Q W η := by
    funext q I
    exact hb (fun _ => 1) q I
  let T := cls ν (b.ext (fun _ => 1))
  let A := planeGen a.1 a.2
  let U := oneCls ℝ ν (rotField A)
  let G := extGraph ℝ ν (fun _ => h / √β) 1
  have hT : IsClass T (boxArr Q W η) := by
    rw [← hb']
    exact ((SmoothFormClass.proof ℝ Q n 0 b (fun _ => 1)).2.2 ν).2.1
  have hG := smooth_gradient_closed ν b (h / √β)
  have hp := ScreenInterior.residual_pair_bound G U (WithLp.toLp 2 (T, 0)) hG
  change |⟪U, T⟫_ℝ| ≤ ‖minPair G U‖ * ‖WithLp.toLp 2 (T, (0 : FormSp ℝ ν 2))‖ at hp
  rw [WithLp.norm_toLp_fst, fibre_inner hn Q η A W T hT, fibre_norm Q η W T hT] at hp
  have hc : 0 < Fintype.card Q := by simpa using hQ.card_pos
  have hm := rotation_pair_trace ν hc β h hβ hh a ha
  rw [Fintype.card_coe] at hm
  exact hp.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))

/-- Cauchy--Schwarz for nonnegative integrable densities. -/
theorem sqrt_product_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P Q : Ω → ℝ} (hP : Integrable P μ) (hQ : Integrable Q μ)
    (hP₀ : ∀ q, 0 ≤ P q) (hQ₀ : ∀ q, 0 ≤ Q q) :
    Integrable (fun q => √(P q) * √(Q q)) μ ∧
      (∫ q, √(P q) * √(Q q) ∂μ) ≤ √(∫ q, P q ∂μ) * √(∫ q, Q q ∂μ) := by
  have hm (F : Ω → ℝ) (hF : Integrable F μ) (hF₀ : ∀ q, 0 ≤ F q) :
      MemLp (fun q => √(F q)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable)).mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hF₀ _)] using hF
  have hp := hm P hP hP₀
  have hq := hm Q hQ hQ₀
  refine ⟨hp.integrable_mul hq, ?_⟩
  have hh : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (Filter.Eventually.of_forall fun q => Real.sqrt_nonneg (P q))
    (Filter.Eventually.of_forall fun q => Real.sqrt_nonneg (Q q))
    (by simpa using hp) (by simpa using hq)
  simp only [Real.rpow_two, Real.sq_sqrt (hP₀ _), Real.sq_sqrt (hQ₀ _)] at h
  simpa only [Real.sqrt_eq_rpow] using h

omit [NeZero R] in
private theorem continuous_tileAction (Q : Finset (Site R R))
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W) :
    Continuous (tileAction Q A W) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
    (continuous_rot_component A x i).mul ((continuous_apply _).comp hW)

omit [NeZero R] in
private theorem continuous_tileEnergy (Q : Finset (Site R R))
    (W : Config (Site R R) n → Idx (Site R R) n 1 → ℝ) (hW : Continuous W) :
    Continuous (tileEnergy Q W) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply (fun _ => (x, i))).comp hW).pow 2

/-- Integrating the conditional projection estimate with a bounded exterior weight. -/
theorem tile_pair (hn : 0 < n) (β h : ℝ) (hβ : 0 < β) (hh : 0 < h)
    (Q : Finset (Site R R)) (hQ : Q.Nonempty) (a : Fin n × Fin n) (ha : a ∈ planes n)
    (χ : Config (Site R R) n → ℝ) (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1)
    (hχQ : DependsOn χ (↑Q : Set (Site R R))ᶜ)
    (v : Smooth ℝ (Site R R) n 0) (C : ℝ)
    (htrace : Integrable (fun η => traceCost (condLaw β Q η) (β / h ^ 2))
      (torusLaw β R R n))
    (hmean : (∫ η, traceCost (condLaw β Q η) (β / h ^ 2) ∂torusLaw β R R n) ≤ C) :
    let W := v.ext (fun _ => 1)
    let μ := torusLaw β R R n
    Integrable (fun q => χ q * tileAction Q (planeGen a.1 a.2) W q) μ ∧
      |∫ q, χ q * tileAction Q (planeGen a.1 a.2) W q ∂μ| ≤
        √(Q.card * C) * √(∫ q, tileEnergy Q W q ∂μ) := by
  intro W μ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let S := tileAction Q (planeGen a.1 a.2) W
  let E := tileEnergy Q W
  have hW : Continuous W := by
    rw [show W = (v.d (fun _ => 1)).val from (v.val_d _).symm]
    exact (SmoothFormClass.proof ℝ (Site R R) n 1 (v.d (fun _ => 1)) (fun _ => 1)).2.1
  have hS : Integrable S μ :=
    Tools.integrable_continuous_config (continuous_tileAction Q _ W hW)
  have hE : Integrable E μ :=
    Tools.integrable_continuous_config (continuous_tileEnergy Q W hW)
  have hweighted : Integrable (fun q => χ q * S q) μ :=
    hS.bdd_mul hχ.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
      simpa only [Real.norm_eq_abs] using hχ₁ q)
  refine ⟨hweighted, ?_⟩
  have hinv := (TorusDisintegration.proof n hn β R R).2 Q
  obtain ⟨_, hF, he⟩ := CondLawFubini.proof n R R hn β μ Q hinv ℝ _ hweighted
  obtain ⟨_, hG, hg⟩ := CondLawFubini.proof n R R hn β μ Q hinv ℝ E hE
  let P (η : Config (Site R R) n) : ℝ := Q.card * traceCost (condLaw β Q η) (β / h ^ 2)
  let D (η : Config (Site R R) n) := ∫ q, E (glue Q q η) ∂condLaw β Q η
  let F (η : Config (Site R R) n) :=
    ∫ q, χ (glue Q q η) * S (glue Q q η) ∂condLaw β Q η
  have hP : Integrable P μ := htrace.const_mul _
  have hP₀ (η : Config (Site R R) n) : 0 ≤ P η := by
    let := isProbabilityMeasure_condLaw hn β Q η
    have hc : 0 < Fintype.card Q := by simpa using hQ.card_pos
    unfold P traceCost
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun p _ => rotation_cost_nonneg _ hc β h hβ hh p)
  have hD₀ (η : Config (Site R R) n) : 0 ≤ D η := by
    apply integral_nonneg
    intro q
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb (η : Config (Site R R) n) : |F η| ≤ √(P η) * √(D η) := by
    have hfix (q : Config Q n) : χ (glue Q q η) = χ η :=
      hχQ fun x hx => glue_of_notMem q η hx
    unfold F
    simp_rw [hfix, integral_const_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ η)).trans
      (fibre_pair hn β h hβ hh Q hQ a ha η v)
  obtain ⟨hI, hCS⟩ := sqrt_product_integral hP hG hP₀ hD₀
  rw [← he]
  calc
    |∫ η, F η ∂μ| ≤ ∫ η, |F η| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ η, √(P η) * √(D η) ∂μ :=
      integral_mono_ae hF.abs hI (Filter.Eventually.of_forall hb)
    _ ≤ √(∫ η, P η ∂μ) * √(∫ η, D η ∂μ) := hCS
    _ ≤ _ := by
      rw [show (∫ η, D η ∂μ) = ∫ q, E q ∂μ from hg]
      apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
      unfold P
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmean (by positivity)

end

end SigmaModel.MassTestResidual
