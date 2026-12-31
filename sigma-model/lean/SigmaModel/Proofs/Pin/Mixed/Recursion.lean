module

public import SigmaModel.Proofs.Pin.Mixed.Continuity
public import SigmaModel.Proofs.Pin.Mixed.Moments
public import SigmaModel.Proofs.Pin.Mixed.TensorGradient
public import SigmaModel.Proofs.Pin.Transport.Transport
public import SigmaModel.Proofs.Pin.Inputs.LocalAlgebra
public import SigmaModel.Proofs.Cost.Copied.Fields

/-! Moment estimates and alternation for the recursion of L4601–L4652. -/

@[expose] public section

namespace SigmaModel.PinMixed

open MeasureTheory Bg
open scoped ENNReal Matrix Matrix.Norms.Elementwise

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}

/-- Smooth and alternating one-step inputs on the admitted prefix. -/
structure StepInputs (X : TorusChain) (R : PinRun n L) (k : Fin (J+1)) : Prop where
  transport_pos : 0 < R.transport
  large : ∀ i < k.val, Real.exp 1 < (R.lift i).strength
  coeff : ∀ i < k.val, PinPatchCoefficients (R.lift i) R.order X i
  smooth : ∀ i < k.val, LiftSmoothKernel ((R.lift i).kernel X i)
  action : ∀ i < k.val,
    ∃ F : ((X.Grp i → Amb n) × (X.Grp (i+1) → Amb n)) → ℝ,
      ContDiff ℝ (⊤ : ENat) F ∧ ∀ q V,
        F (ambientConfig q, ambientConfig V) =
          X.pinConditionalAction R.grid R.strength R.beta i V q

private theorem recursion_step_cont (h : StepInputs X R k) (i : Fin J) (hi : i.val < k.val)
    (hc : Continuous (R.atLevel X k A (i.val+1))) :
    Continuous (R.atLevel X k A i.val) := by
  have hq : Continuous (fun q : X.LocHistory J n => q i.castSucc) := continuous_apply _
  have hV : Continuous (fun q : X.LocHistory J n => q i.succ) := continuous_apply _
  have heq : R.atLevel X k A i.val = fun q =>
      (R.lift i).pinStep R.order R.transport X i
        (X.pinConditionalAction R.grid R.strength R.beta i (q i.succ))
        (q i.castSucc) (q i.succ) (R.atLevel X k A (i.val+1) q) :=
    funext (PinRun.atLevel_step X R k A i hi)
  rw [heq]
  have hs := step_continuous (D := R.lift i) (X := X) (i := i.val) (order := R.order)
    (q := fun q : X.LocHistory J n => q i.castSucc)
    (V := fun q : X.LocHistory J n => q i.succ)
    (hT := R.atLevel X k A (i.val+1))
    (U := fun r V => X.pinConditionalAction R.grid R.strength R.beta i V r)
    hq hV hc R.transport h.transport_pos (h.large i hi) (h.coeff i hi)
    (h.smooth i hi) (h.action i hi)
  exact hs

private theorem recursion_step_alt (h : StepInputs X R k) (i : Fin J) (hi : i.val < k.val)
    (ha : ∀ q, PinAlternating (R.atLevel X k A (i.val+1) q).2) (q : X.LocHistory J n) :
    PinAlternating (R.atLevel X k A i q).2 := by
  rw [PinRun.atLevel_step X R k A i hi q]
  let C := (R.lift i).pinLocal R.order X i (q i.castSucc) (q i.succ)
    (R.atLevel X k A (i.val+1) q).1 (R.atLevel X k A (i.val+1) q).2
  let U := (R.lift i).kernel X i (q i.castSucc) (q i.succ)
  let T := R.atLevel X k A (i.val+1) q |>.2
  have hC : PinAlternating C := PinInputs.pinLocal_alternating (h.coeff i hi) _ _ _ _
  have hT := CostLiftTwo.tensor_alternating U T (ha q)
  intro a b
  change C a b + liftTensor U T a b = -(C b a + liftTensor U T b a)
  rw [hC a b, hT a b]
  ring

/-- The two components of the recursive field are continuous and the tensor is alternating. -/
theorem recursion_regular (h : StepInputs X R k) {S : Set (X.Grp k)}
    (hA : PinStart X k S A) :
    ∀ i ≤ k.val, Continuous (R.atLevel X k A i) ∧
      ∀ q, PinAlternating (R.atLevel X k A i q).2 := by
  have aux : ∀ d i, i+d = k.val → Continuous (R.atLevel X k A i) ∧
      ∀ q, PinAlternating (R.atLevel X k A i q).2 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have he : i = k.val := by omega
      subst i
      have heq : R.atLevel X k A k.val = fun q => (A q, 0) :=
        funext (PinRun.atLevel_top X R k A)
      rw [heq]
      refine ⟨Continuous.prodMk ?_ continuous_const, ?_⟩
      · exact continuous_pi fun a => CostCopied.pinSmooth_continuous (hA.2.1 a)
      · intro q a b
        simp
    | succ d ih =>
      intro i hi
      have hik : i < k.val := by omega
      let j : Fin J := ⟨i, by omega⟩
      obtain ⟨hc, ha⟩ := ih (i+1) (by omega)
      exact ⟨recursion_step_cont h j hik hc, recursion_step_alt h j hik ha⟩
  intro i hi
  exact aux (k.val-i) i (by omega)

section Moments

variable (μ : Measure (X.LocHistory J n)) (p : ℝ)

noncomputable def rot (i : ℕ) : ℝ :=
  supReal μ p (fun x q => liftAtSite (R.atLevel X k A i q).1 x)

noncomputable def total (i : ℕ) : ℝ :=
  supReal μ p (fun (xy : X.Grp i × X.Grp i) q => pinBlock (R.atLevel X k A i q).2 xy.1 xy.2)

noncomputable def grad (i : ℕ) : ℝ :=
  supReal μ p (fun (ef : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) q =>
    pinMixedGrad (X.per i) (R.atLevel X k A i q).2 ef.1 ef.2)

noncomputable def newTensor (i : ℕ) (q : X.LocHistory J n) :
    Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ :=
  if hi : i < J then R.tensor X k A ⟨i,hi⟩ q else 0

noncomputable def created (i : ℕ) : ℝ :=
  supReal μ p (fun (xy : X.Grp i × X.Grp i) q =>
    pinBlock (newTensor (R := R) (k := k) (A := A) i q) xy.1 xy.2)

noncomputable def later (i : ℕ) : ℝ :=
  (max 1 ((Finset.Icc i k.val).sup fun l =>
    pinSup μ p (fun x q => liftAtSite (R.atLevel X k A l q).1 x))).toReal

variable {μ p}

theorem later_nonneg (i : ℕ) : 0 ≤ later (R := R) (k := k) (A := A) μ p i :=
  ENNReal.toReal_nonneg

private theorem scalar_mem {f : X.LocHistory J n → ℝ} [IsFiniteMeasure μ]
    (hf : Continuous f) : MemLp f (ENNReal.ofReal p) μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- All the blocks and gradients in the mixed recurrence have finite moments. -/
structure MomentInputs (X : TorusChain) (R : PinRun n L) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) : Prop where
  rot : ∀ i ≤ k.val, ∀ x, MemLp (fun q => liftAtSite (R.atLevel X k A i q).1 x)
    (ENNReal.ofReal p) μ
  total : ∀ i ≤ k.val, ∀ x y, MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y)
    (ENNReal.ofReal p) μ
  grad : ∀ i ≤ k.val, ∀ e f, MemLp (fun q => pinMixedGrad (X.per i)
    (R.atLevel X k A i q).2 e f) (ENNReal.ofReal p) μ
  created : ∀ i < k.val, ∀ x y, MemLp (fun q => pinBlock (newTensor
    (R := R) (k := k) (A := A) i q) x y) (ENNReal.ofReal p) μ

theorem moment_inputs [IsFiniteMeasure μ] (h : StepInputs X R k)
    {S : Set (X.Grp k)} (hA : PinStart X k S A) : MomentInputs X R k A μ p := by
  have hreg := recursion_regular h hA
  have hrot (i : ℕ) (hi : i ≤ k.val) (x : X.Grp i) :
      MemLp (fun q => liftAtSite (R.atLevel X k A i q).1 x) (ENNReal.ofReal p) μ := by
    apply memLp_piLp_iff.mpr
    intro τ
    exact scalar_mem ((continuous_apply (x,τ)).comp (continuous_fst.comp (hreg i hi).1))
  have htotal (i : ℕ) (hi : i ≤ k.val) (x y : X.Grp i) :
      MemLp (fun q => pinBlock (R.atLevel X k A i q).2 x y) (ENNReal.ofReal p) μ := by
    apply memLp_piLp_iff.mpr
    intro ab
    exact scalar_mem ((continuous_apply (y,ab.2)).comp ((continuous_apply (x,ab.1)).comp
      (continuous_snd.comp (hreg i hi).1)))
  refine ⟨hrot, htotal, ?_, ?_⟩
  · intro i hi e f
    exact (((htotal i hi _ _).sub (htotal i hi _ _)).sub (htotal i hi _ _)).add
      (htotal i hi _ _)
  · intro i hi x y
    let j : Fin J := ⟨i, by omega⟩
    have hc := local_continuous (D := R.lift i) (X := X) (i := i) (order := R.order)
      (q := fun q : X.LocHistory J n => q j.castSucc)
      (V := fun q : X.LocHistory J n => q j.succ)
      (hT := R.atLevel X k A (i+1))
      (continuous_apply _) (continuous_apply _) (hreg (i+1) (by omega)).1 (h.coeff i hi)
    have he : newTensor (R := R) (k := k) (A := A) i =
        fun q => (R.lift i).pinLocal R.order X i (q j.castSucc) (q j.succ)
          (R.atLevel X k A (i+1) q).1 (R.atLevel X k A (i+1) q).2 := by
      funext q
      have hJ : i < J := by omega
      simp only [newTensor, dite_eq_left hJ, PinRun.tensor, TorusChain.pinLocalAt]
      rfl
    rw [he]
    apply memLp_piLp_iff.mpr
    intro ab
    exact scalar_mem ((continuous_apply (y,ab.2)).comp ((continuous_apply (x,ab.1)).comp hc))

theorem later_ne_top (h : MomentInputs X R k A μ p) (i : ℕ) :
    max 1 ((Finset.Icc i k.val).sup fun l =>
      pinSup μ p (fun x q => liftAtSite (R.atLevel X k A l q).1 x)) ≠ ⊤ := by
  apply ne_of_lt
  rw [max_lt_iff]
  refine ⟨ENNReal.one_lt_top, (Finset.sup_lt_iff (by simp)).mpr ?_⟩
  intro j hj
  exact lt_top_iff_ne_top.mpr (pinSup_ne_top (h.rot j (Finset.mem_Icc.mp hj).2))

theorem later_anti (h : MomentInputs X R k A μ p) {i j : ℕ} (hij : i ≤ j) :
    later (R := R) (k := k) (A := A) μ p j ≤ later (R := R) (k := k) (A := A) μ p i := by
  apply ENNReal.toReal_mono (later_ne_top h i)
  exact max_le_max le_rfl (Finset.sup_mono fun l hl =>
    Finset.mem_Icc.mpr ⟨hij.trans (Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2⟩)

theorem rot_le_later (h : MomentInputs X R k A μ p) {i : ℕ} (hi : i ≤ k.val) :
    rot (R := R) (k := k) (A := A) μ p i ≤ later (R := R) (k := k) (A := A) μ p i := by
  unfold rot later
  have he := congrArg ENNReal.toReal (ofReal_supReal (h.rot i hi))
  rw [ENNReal.toReal_ofReal (supReal_nonneg _)] at he
  rw [he]
  exact ENNReal.toReal_mono (later_ne_top h i)
    ((Finset.le_sup (f := fun l => pinSup μ p (fun x q =>
      liftAtSite (R.atLevel X k A l q).1 x))
      (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)).trans (le_max_right _ _))

theorem tensor_step (i : ℕ) (hi : i < k.val) (q : X.LocHistory J n) :
    (R.atLevel X k A i q).2 =
      newTensor (R := R) (k := k) (A := A) i q +
        liftTensor (X.liftHistoryStep R.lift q i) (R.atLevel X k A (i+1) q).2 := by
  let j : Fin J := ⟨i, by omega⟩
  have hJ : i < J := j.isLt
  change (R.atLevel X k A j q).2 = _
  rw [PinRun.atLevel_step X R k A j hi q]
  simp only [newTensor, dite_eq_left hJ, PinRun.tensor, TorusChain.pinLocalAt,
    TorusChain.liftHistoryStep, LiftStepData.pinStep]
  rfl

theorem grad_top : grad (R := R) (k := k) (A := A) μ p k.val = 0 := by
  unfold grad
  have he : (fun (ef : EdgeOf (X.Grp k.val) × EdgeOf (X.Grp k.val)) (q : X.LocHistory J n) =>
      pinMixedGrad (X.per k.val) (R.atLevel X k A k.val q).2 ef.1 ef.2) =
      fun _ _ => 0 := by
    funext ef q
    rw [PinRun.atLevel_top X R k A q]
    have hz (x y : X.Grp k.val) : pinBlock (0 : Matrix (LiftLabel (X.Grp k.val) n)
        (LiftLabel (X.Grp k.val) n) ℝ) x y = 0 := by ext ab; rfl
    simp [pinMixedGrad, hz]
  rw [he]
  let F : EdgeOf (X.Grp k.val) × EdgeOf (X.Grp k.val) →
      X.LocHistory J n → EuclideanSpace ℝ (Bg.RotPlane n × Bg.RotPlane n) := fun _ _ => 0
  change supReal μ p F = 0
  exact le_antisymm (supReal_le (F := F) (fun _ => MemLp.zero) le_rfl
    (fun _ => by simp [F])) (supReal_nonneg F)

theorem created_bound (hm : MomentInputs X R k A μ p) (hp : 1 ≤ p)
    {K : ℝ} (hK : 0 ≤ K) {i : ℕ}
    (hAlt : ∀ q, PinAlternating (R.atLevel X k A (i+1) q).2)
    (hi : i < k.val) (hb : 0 < R.strength i)
    (hb' : (R.lift i).strength = R.strength i)
    (hlocal : PinLocalMajorized (R.lift i) R.order X i K) :
    created (R := R) (k := k) (A := A) μ p i ≤
      K / R.strength i * (later (R := R) (k := k) (A := A) μ p (i+1) +
        grad (R := R) (k := k) (A := A) μ p (i+1)) := by
  classical
  let j : Fin J := ⟨i, by omega⟩
  have hi' : i+1 ≤ k.val := by omega
  obtain ⟨W, W₂, hW, hW₂, hloc⟩ := hlocal
  let g (Y : X.Grp (i+1)) (q : X.LocHistory J n) :=
    liftAtSite (R.atLevel X k A (i+1) q).1 Y
  let d (ef : EdgeOf (X.Grp (i+1)) × EdgeOf (X.Grp (i+1))) (q : X.LocHistory J n) :=
    pinMixedGrad (X.per (i+1)) (R.atLevel X k A (i+1) q).2 ef.1 ef.2
  let H := later (R := R) (k := k) (A := A) μ p (i+1)
  let D := grad (R := R) (k := k) (A := A) μ p (i+1)
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := supReal_nonneg _
  have hg : ∀ Y, MemLp (g Y) (ENNReal.ofReal p) μ := hm.rot (i+1) hi'
  have hd : ∀ ef, MemLp (d ef) (ENNReal.ofReal p) μ :=
    fun ef => hm.grad (i+1) hi' ef.1 ef.2
  have h₁ (Y) : (eLpNorm (g Y) (ENNReal.ofReal p) μ).toReal ≤ H :=
    (norm_le_supReal hg Y).trans (rot_le_later hm hi')
  have h₂ (ef) : (eLpNorm (d ef) (ENNReal.ofReal p) μ).toReal ≤ D := norm_le_supReal hd ef
  have hnoise : spinNoise (R.lift i).strength ^ 2 = (R.strength i)⁻¹ := by
    rw [hb', spinNoise, inv_pow, Real.sq_sqrt hb.le]
  unfold created
  apply supReal_le (fun (xy : X.Grp i × X.Grp i) => hm.created i hi xy.1 xy.2)
    (mul_nonneg (div_nonneg hK hb.le) (add_nonneg hH hD))
  intro xy
  let a (Y : X.Grp (i+1)) := (R.strength i)⁻¹ * (W xy.1 Y : ℝ)
  let b (ef : EdgeOf (X.Grp (i+1)) × EdgeOf (X.Grp (i+1))) :=
    (R.strength i)⁻¹ * (W₂ xy.1 ef.1 ef.2 : ℝ)
  have ha (Y) : 0 ≤ a Y := by dsimp [a]; positivity
  have hbb (ef) : 0 ≤ b ef := by dsimp [b]; positivity
  refine (majorant_two hp (hm.created i hi xy.1 xy.2) hg hd a b ha hbb H D h₁ h₂ ?_).trans ?_
  · intro q
    have h := (hloc (q j.castSucc) (q j.succ) (R.atLevel X k A (i+1) q)
      (hAlt q) xy.1).1
    have hJ : i < J := j.isLt
    simp only [newTensor, dite_eq_left hJ, PinRun.tensor, TorusChain.pinLocalAt]
    refine (Finset.single_le_sum (fun y _ => norm_nonneg _) (Finset.mem_univ xy.2)).trans ?_
    rw [hnoise] at h
    refine h.trans_eq ?_
    dsimp [a,b,g,d]
    simp only [Fintype.sum_prod_type, mul_add, Finset.mul_sum, mul_assoc]
  · have hsa : ∑ Y, a Y ≤ K / R.strength i := by
      dsimp [a]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hW xy.1) (inv_nonneg.mpr hb.le)
    have hsb : ∑ ef, b ef ≤ K / R.strength i := by
      dsimp [b]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [div_eq_mul_inv, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hW₂ xy.1) (inv_nonneg.mpr hb.le)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hsa hH) (mul_le_mul_of_nonneg_right hsb hD)

private theorem mixed_add {G : Type} [AddCommGroup G] {n : ℕ}
    (P : Periods G) (T C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (e f : EdgeOf G) :
    pinMixedGrad P (T+C) e f = pinMixedGrad P T e f + pinMixedGrad P C e f := by
  ext ab
  simp only [pinMixedGrad, pinBlock, PiLp.add_apply, PiLp.sub_apply, Matrix.add_apply]
  ring

private theorem mixed_triangle {G : Type} [AddCommGroup G] {n : ℕ}
    (P : Periods G) (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (e f : EdgeOf G) :
    ‖pinMixedGrad P C e f‖ ≤ ∑ ab : Bool × Bool,
      ‖pinBlock C (if ab.1 then P.tip e else e.1) (if ab.2 then P.tip f else f.1)‖ := by
  unfold pinMixedGrad

  let a := pinBlock C (P.tip e) (P.tip f)
  let b := pinBlock C (P.tip e) f.1
  let c := pinBlock C e.1 (P.tip f)
  let d := pinBlock C e.1 f.1
  calc
    ‖a-b-c+d‖ ≤ ‖a-b-c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ (‖a-b‖+‖c‖)+‖d‖ := by linarith [norm_sub_le (a-b) c]
    _ ≤ (‖a‖+‖b‖)+‖c‖+‖d‖ := by linarith [norm_sub_le a b]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
      dsimp [a,b,c,d]
      ring

theorem grad_bound (hm : MomentInputs X R k A μ p) (hp : 1 ≤ p)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {i : ℕ} (hi : i < k.val)

    {H : ℝ} (hmajor : LiftStepMajorized X (R.lift i).grid i ((R.lift i).kernel X i) ρ H) :
    grad (R := R) (k := k) (A := A) μ p i ≤
      ρ ^ 2 * grad (R := R) (k := k) (A := A) μ p (i+1) +
        4 * created (R := R) (k := k) (A := A) μ p i := by
  classical
  obtain ⟨W, _, hW, _, hrow, _, _, _, hU⟩ := hmajor
  let j : Fin J := ⟨i, by omega⟩
  have hi' : i+1 ≤ k.val := by omega
  let C := created (R := R) (k := k) (A := A) μ p i
  let D := grad (R := R) (k := k) (A := A) μ p (i+1)
  have hC : 0 ≤ C := supReal_nonneg _
  have hD : 0 ≤ D := supReal_nonneg _
  let d (ef : EdgeOf (X.Grp (i+1)) × EdgeOf (X.Grp (i+1))) (q : X.LocHistory J n) :=
    pinMixedGrad (X.per (i+1)) (R.atLevel X k A (i+1) q).2 ef.1 ef.2
  have hd (ef) : MemLp (d ef) (ENNReal.ofReal p) μ := hm.grad (i+1) hi' ef.1 ef.2
  have hb (ef) : (eLpNorm (d ef) (ENNReal.ofReal p) μ).toReal ≤ D := norm_le_supReal hd ef
  unfold grad
  apply supReal_le (fun (ef : EdgeOf (X.Grp i) × EdgeOf (X.Grp i)) =>
    hm.grad i hi.le ef.1 ef.2) (by positivity)
  intro ef
  let x (b : Bool) := if b then (X.per i).tip ef.1 else ef.1.1
  let y (b : Bool) := if b then (X.per i).tip ef.2 else ef.2.1
  let g (ab : Bool × Bool) (q : X.LocHistory J n) :=
    pinBlock (newTensor (R := R) (k := k) (A := A) i q) (x ab.1) (y ab.2)
  have hg (ab) : MemLp (g ab) (ENNReal.ofReal p) μ := hm.created i hi (x ab.1) (y ab.2)
  have ha (ab) : (eLpNorm (g ab) (ENNReal.ofReal p) μ).toReal ≤ C :=
    norm_le_supReal (fun (xy : X.Grp i × X.Grp i) => hm.created i hi xy.1 xy.2)
      (x ab.1,y ab.2)
  let w (EF : EdgeOf (X.Grp (i+1)) × EdgeOf (X.Grp (i+1))) := W ef.1 EF.1 * W ef.2 EF.2
  have hw (EF) : 0 ≤ w EF := mul_nonneg (hW _ _) (hW _ _)
  refine (majorant_two hp (hm.grad i hi.le ef.1 ef.2) hg hd (fun _ => 1) w
    (fun _ => zero_le_one) hw C D ha hb ?_).trans ?_
  · intro q
    rw [tensor_step i hi q, mixed_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [one_mul] using mixed_triangle (X.per i)
        (newTensor (R := R) (k := k) (A := A) i q) ef.1 ef.2
    · have he : X.liftHistoryStep R.lift q i = (R.lift i).kernel X i
          (q j.castSucc) (q j.succ) := by
        unfold TorusChain.liftHistoryStep
        rw [dite_eq_left (show i < J by omega)]
      rw [he]
      have h := mixed_gradient_le (X.per i) (X.per (i+1))
        ((R.lift i).kernel X i (q j.castSucc) (q j.succ)) W hW
        (fun v e => (hU (q j.castSucc) (q j.succ) v).1 e)
        (R.atLevel X k A (i+1) q).2 ef.1 ef.2
      exact h.trans_eq ((Fintype.sum_prod_type (fun EF : EdgeOf (X.Grp (i+1)) ×
        EdgeOf (X.Grp (i+1)) => w EF * ‖d EF q‖)).symm)
  · have hrow' : ∑ EF, w EF ≤ ρ ^ 2 := by
      unfold w
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
      exact mul_le_mul (hrow _) (hrow _) (Finset.sum_nonneg fun _ _ => hW _ _) hρ
    change (∑ _ : Bool × Bool, (1 : ℝ)) * C + (∑ k, w k) * D ≤ ρ^2 * D + 4*C
    norm_num [Fintype.card_prod, Fintype.card_bool]
    linarith [mul_le_mul_of_nonneg_right hrow' hD]

end Moments

end SigmaModel.PinMixed
