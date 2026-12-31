module

public import SigmaModel.Statements.Cost.Copied
public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Cost.LabelTwo.Averages
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools

/-! Measurability and moments of the primitive's lifted fields, L4936–L4940. -/

public section

open MeasureTheory
open scoped Matrix ENNReal
namespace SigmaModel.CostCopied
open FormCalc

theorem pinSmooth_continuous {X : TorusChain} {n J : ℕ}
    {f : X.LocHistory J n → ℝ} (h : PinSmooth (fun q => f (X.pinHistory q))) :
    Continuous f := by
  obtain ⟨F, hF, he⟩ := h
  have hc : Continuous (fun q : X.LocHistory J n => Bg.ambientConfig (X.pinConfig q)) := by
    unfold Bg.ambientConfig TorusChain.pinConfig
    fun_prop
  have h := hF.continuous.comp hc
  have hf : f = F ∘ (fun q => Bg.ambientConfig (X.pinConfig q)) := by
    funext q
    exact (he (X.pinConfig q)).symm
  rwa [← hf] at h

private theorem product_continuous {X : TorusChain} {n L J : ℕ} [NeZero L]
    (U : ℕ → LiftStepData n L) (k : ℕ)
    (h : ∀ i < k, ∀ a b, Continuous (fun q : X.LocHistory J n =>
      X.liftHistoryStep U q i a b))
    (l m : ℕ) (hlm : l + m ≤ k) (a : LiftLabel (X.Grp l) n)
    (b : LiftLabel (X.Grp (l + m)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryProduct U l m q a b) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply]
    exact continuous_finsetSum _ fun c _ => (ih (by omega) c).mul (h _ (by omega) c b)

theorem pinProduct_continuous {X : TorusChain} {n L J : ℕ} [NeZero L]
    (U : ℕ → LiftStepData n L) (k : ℕ)
    (h : ∀ i < k, ∀ a b, Continuous (fun q : X.LocHistory J n =>
      X.liftHistoryStep U q i a b))
    (i : ℕ) (hi : i ≤ k) (a : LiftLabel (X.Grp 0) n)
    (b : LiftLabel (X.Grp i) n) :
    Continuous (fun q : X.LocHistory J n => X.pinProduct U 0 i q a b) := by
  classical
  by_cases he : 0 = i
  · subst i
    exact continuous_const
  · simp only [TorusChain.pinProduct, he, dite_false, Nat.zero_le, dite_true,
      Matrix.submatrix_apply, id_eq]
    apply product_continuous U k h
    omega

private theorem mul_continuous_memLp {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {f g : Ω → ℝ} (hf : Continuous f) (hg : MemLp g p μ) :
    MemLp (fun q => f q * g q) p μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply (hg.const_mul (max C 0)).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [] with q
  change ‖f q * g q‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right ((hC q trivial).trans (le_max_left C 0)) (norm_nonneg _)

private theorem arr_memLp {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {p : ℝ≥0∞} (f : Ω → I → ℝ)
    (hf : ∀ i, MemLp (fun q => f q i) p μ) :
    MemLp (fun q => WithLp.toLp 2 (f q)) p μ := by
  exact memLp_piLp_iff.mpr hf

section Moments

variable {X : TorusChain} {n L J : ℕ} [NeZero L]
variable (U : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ)
variable (Ag : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
variable (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)

local notation "μ" => X.locHistoryLaw (n := n) g b β J
local notation "ν" => X.locMarginal (n := n) g b β 0

include Ag hn hr in
theorem one_moments (i : ℕ) (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (hU : ∀ a c, Continuous (fun q : X.LocHistory J n => X.pinProduct U 0 i q a c))
    (p : ℝ) (hp : 1 ≤ p) (hA : ∀ a, Measurable (fun q => A q a) ∧
      MemLp (fun q => A q a) (ENNReal.ofReal p) μ) :
    Measurable (X.pinHatOne U g b i A) ∧
      MemLp (fun q => arr (X.pinHatOne U g b i A q)) (ENNReal.ofReal p) ν := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (a : LiftLabel (X.Grp 0) n) (q : X.LocHistory J n) :=
    (X.pinProduct U 0 i q *ᵥ A q) a
  have hF a : Measurable (F a) ∧ MemLp (F a) (ENNReal.ofReal p) μ := by
    unfold F Matrix.mulVec dotProduct
    exact ⟨Finset.measurable_fun_sum _ (fun c _ => (hU a c).measurable.mul (hA c).1),
      memLp_finsetSum _ fun c _ => mul_continuous_memLp (hU a c) (hA c).2⟩
  let f (I : Idx (X.Grp 0) n 1) (q : X.LocHistory J n) :=
    pinOne (fun a => F a q) (q 0) I
  have hf (I : Idx (X.Grp 0) n 1) : Measurable (f I) ∧
      MemLp (f I) (ENNReal.ofReal p) μ := by
    have hc (τ : Bg.RotPlane n) : Continuous (fun q : X.LocHistory J n =>
        (Bg.planeGenerator τ (q 0 (I 0).1 : Amb n)) (I 0).2) := by fun_prop
    have he : f I = fun q => ∑ τ : Bg.RotPlane n,
        (Bg.planeGenerator τ (q 0 (I 0).1 : Amb n)) (I 0).2 * F ((I 0).1, τ) q := by
      funext q
      simp [f, pinOne, oneArr, liftGenerator, mul_comm]
    rw [he]
    exact ⟨Finset.measurable_fun_sum _ fun τ _ =>
        (hc τ).measurable.mul (hF ((I 0).1, τ)).1,
      memLp_finsetSum _ fun τ _ => mul_continuous_memLp (hc τ) (hF ((I 0).1, τ)).2⟩
  refine ⟨Measurable.of_eval fun I => ?_, ?_⟩
  · exact CostLabelTwo.liftHat_measurable Ag hn β hr (hf I).1
  · unfold arr
    apply arr_memLp
    intro I
    exact ((Tools.liftHat_memLp X g b Ag hn β hr p hp (f I) (hf I).2).1.const_mul _)

include Ag hn hr in
theorem two_moments (i : ℕ)
    (C : X.LocHistory J n → Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (hU : ∀ a c, Continuous (fun q : X.LocHistory J n => X.pinProduct U 0 i q a c))
    (p : ℝ) (hp : 1 ≤ p) (hC : ∀ a c, Measurable (fun q => C q a c) ∧
      MemLp (fun q => C q a c) (ENNReal.ofReal p) μ) :
    Measurable (X.pinHatTwo U g b i C) ∧
      MemLp (fun q => arr (X.pinHatTwo U g b i C q)) (ENNReal.ofReal p) ν := by
  classical
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (a a' : LiftLabel (X.Grp 0) n) (q : X.LocHistory J n) :=
    liftTensor (X.pinProduct U 0 i q) (C q) a a'
  have hF a a' : Measurable (F a a') ∧ MemLp (F a a') (ENNReal.ofReal p) μ := by
    have hG (c : LiftLabel (X.Grp i) n) :
        Measurable (fun q => ∑ d, X.pinProduct U 0 i q a d * C q d c) ∧
        MemLp (fun q => ∑ d, X.pinProduct U 0 i q a d * C q d c) (ENNReal.ofReal p) μ :=
      ⟨Finset.measurable_fun_sum _ (fun d _ => (hU a d).measurable.mul (hC d c).1),
        memLp_finsetSum _ fun d _ => mul_continuous_memLp (hU a d) (hC d c).2⟩
    simp only [F, liftTensor, Matrix.mul_apply, Matrix.transpose_apply]
    refine ⟨Finset.measurable_fun_sum _ fun c _ => (hG c).1.mul (hU a' c).measurable,
      memLp_finsetSum _ fun c _ => ?_⟩
    simpa only [mul_comm] using mul_continuous_memLp (hU a' c) (hG c).2
  let f (I : Idx (X.Grp 0) n 2) (q : X.LocHistory J n) :=
    pinTwo (fun a c => F a c q) (q 0) I
  have hf (I : Idx (X.Grp 0) n 2) : Measurable (f I) ∧
      MemLp (f I) (ENNReal.ofReal p) μ := by
    let Y (a : LiftLabel (X.Grp 0) n) (q : X.LocHistory J n) (x : X.Grp 0 × Fin n) :=
      liftGenerator (pinBasis a) x.1 (q 0 x.1) x.2
    have hc (a c : LiftLabel (X.Grp 0) n) : Continuous (fun q : X.LocHistory J n =>
        wedgeArr (Y a q) (Y c q) I) := by
      unfold wedgeArr Bg.wedgeCoeffs Y
      fun_prop
    have he : f I = fun q => (∑ a, ∑ c, wedgeArr (Y a q) (Y c q) I * F a c q) / 2 := by
      funext q
      simp only [f, pinTwo, rotWedge, Y, mul_comm]
    rw [he]
    refine ⟨(Finset.measurable_fun_sum _ fun a _ =>
      Finset.measurable_fun_sum _ fun c _ => (hc a c).measurable.mul (hF a c).1).div_const _,
      ?_⟩
    have hm : MemLp (fun q => ∑ a, ∑ c, wedgeArr (Y a q) (Y c q) I * F a c q)
        (ENNReal.ofReal p) μ :=
      memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun c _ =>
        mul_continuous_memLp (hc a c) (hF a c).2
    simpa only [div_eq_mul_inv, mul_comm] using hm.const_mul (2 : ℝ)⁻¹
  refine ⟨Measurable.of_eval fun I => ?_, ?_⟩
  · exact CostLabelTwo.liftHat_measurable Ag hn β hr (hf I).1
  · unfold arr
    apply arr_memLp
    intro I
    exact ((Tools.liftHat_memLp X g b Ag hn β hr p hp (f I) (hf I).2).1.const_mul _)

end Moments

/-- Evaluation of a future coefficient at a label preserves future measurability. -/
theorem future_eval {X : TorusChain} {n J i : ℕ} {I : Type*}
    (A : X.LocHistory J n → I → ℝ) (hA : X.IsLocFuture i A) (a : I) :
    X.IsLocFuture i (fun q => A q a) :=
  ⟨(measurable_pi_apply a).comp hA.1, fun _ _ h => congrFun (hA.2 h) a⟩

/-- Grouping the plane coefficients into a Euclidean vector dominates every individual
coordinate in the mixed counting norm, up to the fixed number of planes. -/
theorem squareNorm_labels {Ω G : Type*} [MeasurableSpace Ω] [Fintype G] {n : ℕ}
    (μ : Measure Ω) (p : ℝ) (A : Ω → LiftLabel G n → ℝ)
    (hA : ∀ a, MemLp (fun q => A q a) (ENNReal.ofReal p) μ) :
    Bg.MixedNorm.squareNorm μ p (fun a q => A q a) ≤
      Real.sqrt (Fintype.card (Bg.RotPlane n)) *
        Bg.MixedNorm.squareNorm μ p (fun x q => liftAtSite (A q) x) := by
  classical
  have hm x : MemLp (fun q => liftAtSite (A q) x) (ENNReal.ofReal p) μ :=
    arr_memLp _ fun τ => hA (x, τ)
  have he (x : G) (τ : Bg.RotPlane n) :
      lpNorm (fun q => A q (x, τ)) (ENNReal.ofReal p) μ ≤
        lpNorm (fun q => liftAtSite (A q) x) (ENNReal.ofReal p) μ := by
    rw [← lpNorm_norm (hm x).aestronglyMeasurable]
    exact lpNorm_mono_real (hm x).norm (fun q => PiLp.norm_apply_le (liftAtSite (A q) x) τ)
  unfold Bg.MixedNorm.squareNorm
  rw [Fintype.sum_prod_type]
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ ≤ ∑ _τ : Bg.RotPlane n, lpNorm (fun q => liftAtSite (A q) x)
        (ENNReal.ofReal p) μ ^ 2 :=
      Finset.sum_le_sum fun τ _ => pow_le_pow_left₀ lpNorm_nonneg (he x τ) 2
    _ = _ := by simp

/-- The primitive identity on a sum splits into the sum of the individual
conditional classes, when the microscopic fields have square moments. -/
theorem boxCls_sum_ae {n R d : ℕ} [NeZero R] {β : ℝ}
    (hn : 0 < n) (Q : Finset (Site R R)) {I : Type} [Fintype I]
    (F : I → Config (Site R R) n → Idx (Site R R) n d → ℝ)
    (hF : ∀ i, MemLp (fun q => arr (F i q)) 2 (torusLaw β R R n)) :
    ∀ᵐ η ∂torusLaw β R R n,
      boxCls β Q (fun q I => ∑ i, F i q I) η = ∑ i, boxCls β Q (F i) η := by
  have hm (i : I) : ∀ᵐ η ∂torusLaw β R R n,
      MemLp (fun q => arr (boxArr Q (F i) η q)) 2 (condLaw β Q η) :=
    CostBudget.boxArr_memLp_ae (Q := Q) hn (F i) (hF i)
  have hAll : ∀ᵐ η ∂torusLaw β R R n, ∀ i : I,
      MemLp (fun q => arr (boxArr Q (F i) η q)) 2 (condLaw β Q η) :=
    ae_all_iff.mpr hm
  filter_upwards [hAll] with η hη
  change cls (condLaw β Q η) (boxArr Q (fun q I => ∑ i, F i q I) η) =
    ∑ i, cls (condLaw β Q η) (boxArr Q (F i) η)
  have he : boxArr Q (fun q I => ∑ i, F i q I) η =
      fun q I => ∑ i, boxArr Q (F i) η q I := by
    funext q I
    rfl
  rw [he]
  exact CostBudget.cls_finsetSum (ν := condLaw β Q η) Finset.univ
    (fun i => boxArr Q (F i) η) (fun i _ => hη i)

end SigmaModel.CostCopied
