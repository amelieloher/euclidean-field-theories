module

public import SigmaModel.Statements.Grad.InitialAssembly
public import SigmaModel.Statements.Grad.Projection
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tools for the gradient estimate of l.grad.initial (P2:L3659–3674)
Derivatives of smooth tests on sphere products, the counting dual norm, measurability of the
dual square for the initial pair weight, summability on tori and two elementary inequalities.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff
open scoped ContDiff ENNReal

namespace SigmaModel

noncomputable section

/-! ## Derivatives, the counting norm and the dual norm -/

section Dual

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem gradAmbient_mem (q : Config X n) :
    Bg.ambientConfig q ∈ ambientChart (Set.univ : Set (Config X n)) := by
  refine ⟨fun x h => ?_,trivial⟩
  have h1 : ‖(q x : Amb n)‖ = 1 := by simp
  rw [show (q x : Amb n) = 0 from h, norm_zero] at h1
  exact zero_ne_one h1

omit [DecidableEq X] in
theorem gradAmbient_open : IsOpen (ambientChart (Set.univ : Set (Config X n))) := by
  have h : ambientChart (Set.univ : Set (Config X n)) = ⋂ x, {v : X → Amb n | v x ≠ 0} := by
    ext v
    simp [ambientChart]
  rw [h]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

omit [Fintype X] [DecidableEq X] in
theorem gradAmbient_continuous : Continuous (Bg.ambientConfig : Config X n → X → Amb n) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

omit [DecidableEq X] in
/-- A real part of a smooth complex test has the real part of its derivative. -/
theorem gradFderiv_comp (L : ℂ →L[ℝ] ℝ) (f : Config X n → ℂ)
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    (q : Config X n) (v : X → Amb n) :
    derivative (fun q => L (f q)) q v =
      L (fderiv ℝ (normalizedExtension f) (Bg.ambientConfig q) v) := by
  have he : normalizedExtension (fun q => L (f q)) = L ∘ normalizedExtension f := by
    funext w
    simp only [Function.comp, normalizedExtension]
    split
    · rfl
    · exact (map_zero L).symm
  have hd : DifferentiableAt ℝ (normalizedExtension f) (Bg.ambientConfig q) :=
    (hf.contDiffAt (gradAmbient_open.mem_nhds (gradAmbient_mem q))).differentiableAt
      (by simp)
  unfold derivative
  rw [he, (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
  rfl

omit [DecidableEq X] in
theorem gradDeriv_continuous (L : ℂ →L[ℝ] ℝ) (f : Config X n → ℂ)
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    {Z : Type*} [TopologicalSpace Z] {q : Z → Config X n} {v : Z → X → Amb n}
    (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z => derivative (fun q => L (f q)) (q z) (v z)) := by
  have h1 : Continuous (fun z => fderiv ℝ (normalizedExtension f) (Bg.ambientConfig (q z))) :=
    (hf.continuousOn_fderiv_of_isOpen gradAmbient_open (by simp)).comp_continuous
      (gradAmbient_continuous.comp hq) fun z => gradAmbient_mem (q z)
  simp only [gradFderiv_comp L f hf]
  exact L.continuous.comp (h1.clm_apply hv)

theorem gradSiteSq_continuous (f : Config X n → ℂ)
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) (x : X) :
    Continuous (fun q => complexSiteSq f q x) := by
  have h : ∀ L : ℂ →L[ℝ] ℝ,
      Continuous (fun q => siteDerivativeSq (fun q => L (f q)) q x) := by
    intro L
    refine continuous_finsetSum _ fun j _ => Continuous.pow ?_ 2
    refine gradDeriv_continuous L f hf continuous_id ?_
    refine (continuous_single x).comp ?_
    have hc : Continuous (fun q : Config X n => (q x : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    unfold Bg.spinProj
    fun_prop
  exact (h Complex.reCLM).add (h Complex.imCLM)

theorem gradSite_apply (f : Config X n → ℝ) (q : Config X n) (x : X) (w : Amb n)
    (hw : inner ℝ (q x : Amb n) w = 0) :
    |derivative f q (Pi.single x w)| ≤ Real.sqrt (siteDerivativeSq f q x) * ‖w‖ := by
  set e : Fin n → Amb n := fun j => Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)
    with he
  have hexp : w = ∑ j, w j • e j := by
    have h1 : w = ∑ j, w j • (EuclideanSpace.single j (1:ℝ) : Amb n) := by
      refine PiLp.ext fun i => ?_
      simp [Pi.single_apply, Finset.sum_apply]
    have h2 : (∑ j, w j * inner ℝ (q x : Amb n) (EuclideanSpace.single j (1:ℝ))) = 0 := by
      have h3 := congrArg (fun v => inner ℝ (q x : Amb n) v) h1
      simp only [hw, inner_sum, real_inner_smul_right] at h3
      exact h3.symm
    simp only [he, Bg.spinProj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h2, zero_smul, sub_zero]
    exact h1
  have hlin : derivative f q (Pi.single x w) =
      ∑ j, w j * derivative f q (Pi.single x (e j)) := by
    have h4 : (Pi.single x w : X → Amb n) = ∑ j, w j • Pi.single x (e j) := by
      conv_lhs => rw [hexp]
      funext y
      rw [Finset.sum_apply]
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    rw [h4, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => derivative f q (Pi.single x (e j))) (fun j => w j)
  have hn : (∑ j, (w j)^2) = ‖w‖^2 := (EuclideanSpace.real_norm_sq_eq w).symm
  have hS : siteDerivativeSq f q x = ∑ j, (derivative f q (Pi.single x (e j)))^2 := rfl
  have hS0 : 0 ≤ siteDerivativeSq f q x := by rw [hS]; positivity
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hS0, hS, ← hn, hlin]
  refine le_trans (le_of_eq ?_) hcs
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The counting dual norm is at most the sum of the site squares. -/
theorem gradDeriv_sq_le (f : Config X n → ℝ) (q : Config X n) (v : X → Amb n)
    (hv : Tangent q v) :
    (derivative f q v)^2 ≤ (∑ x, siteDerivativeSq f q x) * countSq v := by
  have h1 : derivative f q v = ∑ x, derivative f q (Pi.single x (v x)) := by
    rw [← map_sum, Finset.univ_sum_single]
  have h0 : ∀ x, 0 ≤ siteDerivativeSq f q x := fun x => by
    unfold siteDerivativeSq
    positivity
  have h2 : |derivative f q v| ≤ ∑ x, Real.sqrt (siteDerivativeSq f q x) * ‖v x‖ := by
    rw [h1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => gradSite_apply f q x _ (hv x))
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (siteDerivativeSq f q x)) (fun x => ‖v x‖)
  simp only [Real.sq_sqrt (h0 _)] at h3
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h3

end Dual

section Metric

variable {R n : ℕ} [NeZero R]

theorem gradCount_le_metric {Kvel : ℝ} (hK : 0 ≤ Kvel) (q : Config (Site R R) n)
    (v : Site R R → Amb n) : countSq v ≤ metric Kvel 1 q v := by
  have hrow : ∀ x : Site R R, rowMass (1 : Matrix (Site R R) (Site R R) ℝ) x = 1 := by
    intro x
    simp [rowMass, Matrix.one_apply]
  have hpair : pairForm (1 : Matrix (Site R R) (Site R R) ℝ) q v = 0 := by
    unfold pairForm
    rw [Finset.sum_eq_zero, zero_div]
    intro x _
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : x = y
    · subst h
      simp [area]
    · rw [Matrix.one_apply_ne h, zero_mul]
  have hedge : 0 ≤ edgeForm q v := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hchord : 0 ≤ chordForm q v := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)
  unfold metric countSq
  simp only [hrow, one_mul, hpair, add_zero]
  have := mul_nonneg hK hedge
  linarith

section Continuity

variable {Z : Type*} [TopologicalSpace Z] {q : Z → Config (Site R R) n}
  {v : Z → Site R R → Amb n}

omit [NeZero R] in
theorem gradSpin_continuous (hq : Continuous q) (x : Site R R) :
    Continuous (fun z => (q z x : Amb n)) :=
  continuous_subtype_val.comp ((continuous_apply x).comp hq)

theorem gradMass_continuous (W : Matrix (Site R R) (Site R R) ℝ) (hv : Continuous v) :
    Continuous (fun z => ∑ x, rowMass W x * ‖v z x‖^2) := by
  refine continuous_finsetSum _ fun x _ => ?_
  have hvx : Continuous (fun z => v z x) := (continuous_apply x).comp hv
  exact continuous_const.mul (hvx.norm.pow 2)

theorem gradPair_continuous (W : Matrix (Site R R) (Site R R) ℝ) (hq : Continuous q)
    (hv : Continuous v) : Continuous (fun z => pairForm W (q z) (v z)) := by
  unfold pairForm
  refine Continuous.div_const (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => ?_) _
  have hvx : Continuous (fun z => v z x) := (continuous_apply x).comp hv
  have hd : Continuous (fun z => (q z y : Amb n) - (q z x : Amb n)) :=
    (gradSpin_continuous hq y).sub (gradSpin_continuous hq x)
  unfold area
  exact continuous_const.mul (((hvx.norm.pow 2).mul (hd.norm.pow 2)).sub
    ((hvx.inner hd).pow 2))

theorem gradEdge_continuous (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z => edgeForm (q z) (v z)) := by
  have h : ∀ x y : Site R R, Continuous (fun z => if siteDist x y = 1
      then ‖Bg.spinProj (q z x : Amb n) (v z y - v z x)‖^2 else 0) := by
    intro x y
    by_cases hxy : siteDist x y = 1
    · simp only [ite_eq_left hxy]
      have hqx : Continuous (fun z => (q z x : Amb n)) := gradSpin_continuous hq x
      have hd : Continuous (fun z => v z y - v z x) :=
        ((continuous_apply y).comp hv).sub ((continuous_apply x).comp hv)
      have hi : Continuous (fun z => inner ℝ (q z x : Amb n) (v z y - v z x)) := hqx.inner hd
      exact (hd.sub (hi.smul hqx)).norm.pow 2
    · simp only [ite_eq_right hxy]
      exact continuous_const
  exact continuous_finsetSum Finset.univ fun x _ =>
    continuous_finsetSum Finset.univ fun y _ => h x y

theorem gradChord_continuous (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z => chordForm (q z) (v z)) := by
  unfold chordForm edgeVariation Bg.ambientConfig
  refine continuous_finsetSum _ fun x _ => ?_
  have hvx : Continuous (fun z => v z x) := (continuous_apply x).comp hv
  refine Continuous.mul (Continuous.rpow_const (Continuous.sqrt
    (continuous_finsetSum _ fun y _ => ?_)) fun _ => Or.inr (by norm_num [Compact.p]))
    (hvx.norm.pow 2)
  split_ifs
  · exact ((gradSpin_continuous hq y).sub (gradSpin_continuous hq x)).norm.pow 2
  · exact continuous_const

theorem gradMetric_continuous (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (hq : Continuous q) (hv : Continuous v) :
    Continuous (fun z => metric Kvel W (q z) (v z)) :=
  (((gradMass_continuous W hv).add (gradPair_continuous W hq hv)).add
    (continuous_const.mul (gradEdge_continuous hq hv))).add (gradChord_continuous hq hv)

end Continuity

theorem gradMetric_smul (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (v : Site R R → Amb n) (c : ℝ) :
    metric Kvel W q (c • v) = c^2 * metric Kvel W q v := by
  have hsq : ∀ w : Amb n, ‖c • w‖^2 = c^2 * ‖w‖^2 := fun w => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hproj : ∀ e w w' : Amb n,
      Bg.spinProj e (c • w - c • w') = c • Bg.spinProj e (w - w') := fun e w w' => by
    unfold Bg.spinProj
    rw [← smul_sub c w w', real_inner_smul_right, mul_smul, ← smul_sub]
  have harea : ∀ w s : Amb n, area (c • w) s = c^2 * area w s := fun w s => by
    unfold area
    rw [hsq, real_inner_smul_left]
    ring
  unfold metric pairForm edgeForm projectedEdge chordForm
  simp only [Pi.smul_apply, hsq, hproj, harea]
  have e1 : (∑ x, rowMass W x * (c^2 * ‖v x‖^2)) = c^2 * ∑ x, rowMass W x * ‖v x‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (∑ x, ∑ y, W x y * (c^2 * area (v x) ((q y : Amb n) - (q x : Amb n)))) =
      c^2 * ∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - (q x : Amb n)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e3 : (∑ x : Site R R, ∑ y, if siteDist x y = 1
        then c^2 * ‖Bg.spinProj (q x : Amb n) (v y - v x)‖^2 else 0) =
      c^2 * ∑ x : Site R R, ∑ y, if siteDist x y = 1
        then ‖Bg.spinProj (q x : Amb n) (v y - v x)‖^2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_ite, mul_zero]
  have e4 : (∑ x, edgeVariation (Bg.ambientConfig q) x ^ Compact.p * (c^2 * ‖v x‖^2)) =
      c^2 * ∑ x, edgeVariation (Bg.ambientConfig q) x ^ Compact.p * ‖v x‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2, e3, e4]
  ring

/-- The dual square is lower semicontinuous, hence measurable, in the base point. -/
theorem gradDualSq_measurable {Kvel : ℝ} (hK : 0 ≤ Kvel) (L : ℂ →L[ℝ] ℝ)
    (f : Config (Site R R) n → ℂ)
    (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ)) :
    Measurable (fun q => dualSq q (metric Kvel 1 q)
      (derivative (fun q => L (f q)) q).toLinearMap) := by
  let P := fun (q : Config (Site R R) n) (w : Site R R → Amb n) (x : Site R R) =>
    Bg.spinProj (q x : Amb n) (w x)
  let N := fun q w => max 1 (Real.sqrt (metric Kvel 1 q (P q w)))
  let V := fun q w => (N q w)⁻¹ • P q w
  let φ := fun w q => (derivative (fun q => L (f q)) q (V q w))^2
  have hP : ∀ w, Continuous (fun q => P q w) := by
    intro w
    refine continuous_pi fun x => ?_
    have hc : Continuous (fun q : Config (Site R R) n => (q x : Amb n)) :=
      continuous_subtype_val.comp (continuous_apply x)
    change Continuous (fun q : Config (Site R R) n =>
      w x - inner ℝ (q x : Amb n) (w x) • (q x : Amb n))
    fun_prop
  have hN1 : ∀ q w, (1:ℝ) ≤ N q w := fun q w => le_max_left _ _
  have hN0 : ∀ q w, (N q w) ≠ 0 := fun q w => (zero_lt_one.trans_le (hN1 q w)).ne'
  have hV : ∀ w, Continuous (fun q => V q w) := by
    intro w
    refine Continuous.smul (Continuous.inv₀ ?_ fun q => hN0 q w) (hP w)
    exact continuous_const.max (gradMetric_continuous Kvel 1 continuous_id (hP w)).sqrt
  have hφ : ∀ w, Continuous (φ w) := fun w =>
    (gradDeriv_continuous L f hf continuous_id (hV w)).pow 2
  have htan : ∀ q w, Tangent q (V q w) := by
    intro q w x
    have h1 : ‖(q x : Amb n)‖ = 1 := by simp
    change inner ℝ (q x : Amb n) ((N q w)⁻¹ • (w x - inner ℝ (q x : Amb n) (w x) •
      (q x : Amb n))) = 0
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h1]
    ring
  have hM : ∀ q w, metric Kvel 1 q (V q w) ≤ 1 := by
    intro q w
    have h0 : 0 ≤ metric Kvel 1 q (P q w) :=
      (Finset.sum_nonneg fun x _ => sq_nonneg _).trans (gradCount_le_metric hK q _)
    change metric Kvel 1 q ((N q w)⁻¹ • P q w) ≤ 1
    rw [gradMetric_smul, inv_pow, inv_mul_le_one₀ (pow_pos (zero_lt_one.trans_le (hN1 q w)) 2)]
    calc metric Kvel 1 q (P q w) = (Real.sqrt (metric Kvel 1 q (P q w)))^2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ (N q w)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hbdd : ∀ q, BddAbove (dualSet q (metric Kvel 1 q)
      (derivative (fun q => L (f q)) q).toLinearMap) := by
    intro q
    refine ⟨∑ x, siteDerivativeSq (fun q => L (f q)) q x,?_⟩
    rintro a ⟨v,hv,hm,rfl⟩
    refine (gradDeriv_sq_le _ q v hv).trans (mul_le_of_le_one_right ?_
      ((gradCount_le_metric hK q v).trans hm))
    refine Finset.sum_nonneg fun x _ => ?_
    unfold siteDerivativeSq
    positivity
  have heq : (fun q => dualSq q (metric Kvel 1 q)
      (derivative (fun q => L (f q)) q).toLinearMap) = fun q => ⨆ w, φ w q := by
    funext q
    have hsub : Set.range (fun w => φ w q) = dualSet q (metric Kvel 1 q)
        (derivative (fun q => L (f q)) q).toLinearMap := by
      apply Set.Subset.antisymm
      · rintro a ⟨w,rfl⟩
        exact ⟨V q w,htan q w,hM q w,rfl⟩
      · rintro a ⟨v,hv,hm,rfl⟩
        refine ⟨v,?_⟩
        have hPv : P q v = v := by
          funext x
          change v x - inner ℝ (q x : Amb n) (v x) • (q x : Amb n) = v x
          rw [hv x, zero_smul, sub_zero]
        have hNv : N q v = 1 := by
          change max 1 (Real.sqrt (metric Kvel 1 q (P q v))) = 1
          rw [hPv]
          exact max_eq_left ((Real.sqrt_le_sqrt hm).trans_eq Real.sqrt_one)
        change (derivative (fun q => L (f q)) q ((N q v)⁻¹ • P q v))^2 = _
        rw [hPv, hNv, inv_one, one_smul]
        rfl
    unfold dualSq
    rw [← hsub, sSup_range]
  rw [heq]
  refine (lowerSemicontinuous_ciSup (fun q => ?_) fun w =>
    (hφ w).lowerSemicontinuous).measurable
  have h := hbdd q
  refine h.mono ?_
  rintro a ⟨w,rfl⟩
  exact ⟨V q w,htan q w,hM q w,rfl⟩

/-- Uniform summability of the exponential weights on all tori. -/
theorem gradTorusExpSum {u : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) [NeZero R] (y : Site R R),
      (∑ x : Site R R, Real.exp (-u * siteDist x y)) ≤ K := by
  let f := fun z : ℤ => Real.exp (-u * z.natAbs)
  have hf : Summable f := by
    have hn : Summable (fun m : ℕ => Real.exp (-u) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-u)] using hn
  set S := ∑' z, f z with hS
  have hS0 : 0 < S := hf.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨S*S,mul_pos hS0 hS0,?_⟩
  intro R _ y
  have h1 : (∑ a : ZMod R, f a.valMinAbs) ≤ S := by
    have hinj : Function.Injective (ZMod.valMinAbs : ZMod R → ℤ) := fun a b h => by
      rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b, h]
    rw [← Finset.sum_image fun a _ b _ h => hinj h]
    exact hf.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
  have h2 : (∑ x : Site R R, Real.exp (-u * siteDist x y)) =
      ∑ z : Site R R, f z.1.valMinAbs * f z.2.valMinAbs := by
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
    change Real.exp (-u * siteDist x y) =
      Real.exp (-u * (x.1-y.1).valMinAbs.natAbs) * Real.exp (-u * (x.2-y.2).valMinAbs.natAbs)
    rw [← Real.exp_add]
    unfold siteDist
    push_cast
    ring_nf
  rw [h2, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hS0.le

end Metric

/-! ## Two elementary inequalities -/

theorem gradSq_of_forall {A a k : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (h : ∀ t > 0, 2*t*A ≤ a+t^2*k^2) : A^2 ≤ a*k^2 := by
  have h1 : ∀ t : ℝ, 0 ≤ k^2*(t*t) + (-2*A)*t + a := by
    intro t
    by_cases ht : 0 < t
    · have := h t ht
      nlinarith
    · have h2 : 0 ≤ (-2*A)*t := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have h3 : 0 ≤ k^2*(t*t) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      linarith
  have := discrim_le_zero h1
  unfold discrim at this
  nlinarith

/-- One velocity block: the derivative along the restored velocity against the
site square of the test and the mean square of the displacement. -/
theorem gradBlockIntegral {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (H M E : S → ℝ) (ν ε t : ℝ) (hε : 0 < ε)
    (ht : 0 < t) (hM : Integrable M μ) (hE : Integrable E μ) (hM0 : ∀ s, 0 ≤ M s)
    (hE0 : ∀ s, 0 ≤ E s) (hEb : (∫ s, E s ∂μ) ≤ ε*ν^2)
    (hH : ∀ᵐ s ∂μ, |H s| ≤ Real.sqrt (M s) * (ν + Real.sqrt (E s))) :
    2*t*(∫ s, |H s| ∂μ) ≤ (∫ s, M s ∂μ) + t^2*(ν*(1+Real.sqrt ε))^2 := by
  set δ := Real.sqrt ε with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hε
  have hδ2 : δ^2 = ε := Real.sq_sqrt hε.le
  let c := t^2*(ν^2 + ν^2*δ)
  let d := t^2*(1 + ν/δ*1)
  let G := fun s => M s + c + (t^2*(1+1/δ))*E s
  have hG : Integrable G μ := (hM.add (integrable_const c)).add (hE.const_mul _)
  have hpt : ∀ᵐ s ∂μ, 2*t*|H s| ≤ G s := by
    filter_upwards [hH] with s hs
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*t)
    have h2 : 2*t*(Real.sqrt (M s) * (ν + Real.sqrt (E s))) ≤
        M s + t^2*(ν + Real.sqrt (E s))^2 := by
      have := sq_nonneg (Real.sqrt (M s) - t*(ν + Real.sqrt (E s)))
      nlinarith [Real.sq_sqrt (hM0 s)]
    have h3 : (ν + Real.sqrt (E s))^2 ≤ (ν^2 + ν^2*δ) + (1+1/δ)*E s := by
      have h4 : 2*ν*Real.sqrt (E s) ≤ ν^2*δ + E s/δ := by
        rw [← sub_nonneg]
        have h5 : ν^2*δ + E s/δ - 2*ν*Real.sqrt (E s) =
            (ν*δ - Real.sqrt (E s))^2/δ := by
          rw [sub_sq, mul_pow, Real.sq_sqrt (hE0 s)]
          field_simp
          ring
        rw [h5]
        positivity
      have h6 : (1+1/δ)*E s = E s + E s/δ := by ring
      rw [add_sq, Real.sq_sqrt (hE0 s), h6]
      linarith
    have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    refine h1.trans (h2.trans ?_)
    change _ ≤ M s + c + (t^2*(1+1/δ))*E s
    refine (add_le_add le_rfl h7).trans_eq ?_
    simp only [c]
    ring
  have hint : (∫ s, 2*t*|H s| ∂μ) ≤ ∫ s, G s ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => by positivity) hG hpt
  rw [integral_const_mul] at hint
  refine hint.trans ?_
  have hGi : (∫ s, G s ∂μ) = (∫ s, M s ∂μ) + c + (t^2*(1+1/δ))*∫ s, E s ∂μ := by
    change (∫ s, (M s + c + (t^2*(1+1/δ))*E s) ∂μ) = _
    have h8 : Integrable (fun s => M s + c) μ := hM.add (integrable_const c)
    rw [integral_add h8 (hE.const_mul _), integral_add hM (integrable_const c),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hGi]
  have h9 := mul_le_mul_of_nonneg_left hEb (by positivity : 0 ≤ t^2*(1+1/δ))
  have h10 : c + t^2*(1+1/δ)*(ε*ν^2) = t^2*(ν*(1+δ))^2 := by
    simp only [c]
    rw [← hδ2]
    field_simp
    ring
  linarith

end
end SigmaModel
