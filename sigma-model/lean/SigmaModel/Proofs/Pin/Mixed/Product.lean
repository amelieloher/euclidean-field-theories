module

public import SigmaModel.Proofs.Pin.Mixed.Recursion
public import SigmaModel.Proofs.Lift.CopyMatrices.Entries
public import SigmaModel.Proofs.Lift.Edge.Euclidean

/-! The transported two-form is the sum of all later new tensors (L4648–L4652). -/

public section

namespace SigmaModel.PinMixed

open MeasureTheory Bg
open scoped ENNReal Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}

/-- Uniform absolute row majorants for all products on the prefix, including the identity. -/
theorem product_rows {φ : ℝ → ℝ} {ρ H₀ : ℝ} (hL : 0 < L)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 0 ≤ H₀)
    (hcomp : X.IsCompatible (fun _ => ordinaryGrid φ L) k.val)
    (hmajor : ∀ i < k.val,
      LiftStepMajorized X (ordinaryGrid φ L) i ((R.lift i).kernel X i) ρ H₀)
    (i l : ℕ) (hil : i ≤ l) (hl : l ≤ k.val) :
    ∃ W : LiftLabel (X.Grp i) n → LiftLabel (X.Grp l) n → ℝ,
      (∀ a b, 0 ≤ W a b) ∧
      (∀ a, ∑ b, W a b ≤ (Fintype.card (RotPlane n) + 1) * (1+2*H₀/(1-ρ))) ∧
      ∀ (q : X.LocHistory J n) a b, |X.pinProduct R.lift i l q a b| ≤ W a b := by
  classical
  let r : ℝ := (Fintype.card (RotPlane n) + 1) * (1+2*H₀/(1-ρ))
  have hr : 1 ≤ r := by
    dsimp [r]
    apply one_le_mul_of_one_le_of_one_le
    · linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (RotPlane n))]
    · have : 0 ≤ 2*H₀/(1-ρ) := by positivity
      linarith
  rcases eq_or_lt_of_le hil with rfl | hil
  · refine ⟨fun a b => (1 : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ) a b,
      ?_, ?_, ?_⟩
    · intro a b
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    · intro a
      simpa [Matrix.one_apply] using hr
    · intro q a b
      have he : X.pinProduct R.lift i i q = 1 := by
        rw [TorusChain.pinProduct, dite_eq_left rfl]
        rfl
      rw [he]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  · obtain ⟨m,rfl⟩ : ∃ m, l = i+(m+1) := ⟨l-i-1, by omega⟩
    let U (j : ℕ) : LiftKernel (X.Grp j) (X.Grp (j+1)) n :=
      if j < J then (R.lift j).kernel X j else 0
    let q (j : ℕ) (ω : X.LocHistory J n) : Config (X.Grp j) n :=
      if hj : j < J+1 then ω ⟨j,hj⟩ else fun _ => ω 0 0
    have hc : X.IsCompatible (fun _ => ordinaryGrid φ L) (i+(m+1)) :=
      fun j hj => hcomp j (hj.trans_le hl)
    have hu (j : ℕ) (hj : j ∈ Finset.Ico i (i+(m+1))) :
        LiftStepMajorized X (ordinaryGrid φ L) j (U j) ρ H₀ := by
      have hj' := (Finset.mem_Ico.mp hj).2.trans_le hl
      have hjJ : j < J := by omega
      simpa only [U, ite_eq_left hjJ] using hmajor j hj'
    obtain ⟨W, D, hW, _, hle⟩ :=
      LiftCopyProof.entry_bounds hL hρ hρ' hH hc U hu q
    refine ⟨W,hW.nonneg,hW.row, ?_⟩
    intro ω a b
    have hstep : (fun j => U j (q j ω) (q (j+1) ω)) = X.liftHistoryStep R.lift ω := by
      funext j
      by_cases hj : j < J
      · simp [U,q,TorusChain.liftHistoryStep,hj,hj.le]
      · simp [U,TorusChain.liftHistoryStep,hj]
    rw [CostLiftTwo.pinProduct_depth]
    unfold TorusChain.liftHistoryProduct
    rw [← hstep]
    exact (hle ω a b).1

/-- Expanding the backward transport recursion into absolute-level products. -/
theorem tensor_expansion (i : ℕ) (hi : i ≤ k.val) (q : X.LocHistory J n) :
    (R.atLevel X k A i q).2 = ∑ l ∈ Finset.Ico i k.val,
      liftTensor (X.pinProduct R.lift i l q) (newTensor (R := R) (k := k) (A := A) l q) := by
  classical
  have aux : ∀ d i, i+d = k.val → (R.atLevel X k A i q).2 =
      ∑ l ∈ Finset.Ico i k.val, liftTensor (X.pinProduct R.lift i l q)
        (newTensor (R := R) (k := k) (A := A) l q) := by
    intro d
    induction d with
    | zero =>
      intro i he
      have h : i = k.val := by omega
      subst i
      rw [PinRun.atLevel_top X R k A q]
      simp
    | succ d ih =>
      intro i he
      have hik : i < k.val := by omega
      rw [tensor_step i hik q, ih (i+1) (by omega)]
      have heq : insert i (Finset.Ico (i+1) k.val) = Finset.Ico i k.val := by
        ext l
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [← heq, Finset.sum_insert (by simp)]
      have hdiag : X.pinProduct R.lift i i q = 1 := by
        rw [TorusChain.pinProduct, dite_eq_left rfl]
        rfl
      rw [hdiag]
      simp only [liftTensor, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      have hil : i < l := by have := Finset.mem_Ico.mp hl; omega
      rw [CostLiftTwo.pinProduct_first R.lift q hil, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
  exact aux (k.val-i) i (by omega)

private theorem product_cont (h : StepInputs X R k) (i m : ℕ) (him : i+m ≤ k.val)
    (a : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+m)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryProduct R.lift i m q a b) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply]
    have hj : i+m < k.val := by omega
    let j : Fin J := ⟨i+m, by omega⟩
    have hq : Continuous (fun q : X.LocHistory J n => (q j.castSucc, q j.succ)) :=
      (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
    have hu := (Tools.smoothKernel_continuous (h.smooth (i+m) hj)).comp hq
    apply continuous_finsetSum
    intro c _
    have he : (fun q : X.LocHistory J n => X.liftHistoryStep R.lift q (i+m) c b) =
        fun q => (R.lift (i+m)).kernel X (i+m) (q j.castSucc) (q j.succ) c b := by
      funext q
      unfold TorusChain.liftHistoryStep
      rw [dite_eq_left (show i+m < J by omega)]
    have hstepcont : Continuous (fun q : X.LocHistory J n =>
        X.liftHistoryStep R.lift q (i+m) c b) := by
      rw [he]
      exact (continuous_apply b).comp ((continuous_apply c).comp hu)
    exact (ih (by omega) c).mul hstepcont

theorem pinProduct_cont (h : StepInputs X R k) (i l : ℕ) (hil : i ≤ l) (hl : l ≤ k.val)
    (a : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp l) n) :
    Continuous (fun q : X.LocHistory J n => X.pinProduct R.lift i l q a b) := by
  obtain ⟨m,rfl⟩ : ∃ m, l = i+m := ⟨l-i, by omega⟩
  simp_rw [CostLiftTwo.pinProduct_depth]
  exact product_cont h i m hl a b

private theorem coeff_mem {μ : Measure (X.LocHistory J n)} {p : ℝ}
    (hm : MomentInputs X R k A μ p) {l : ℕ} (hl : l < k.val)
    (a b : LiftLabel (X.Grp l) n) :
    MemLp (fun q => newTensor (R := R) (k := k) (A := A) l q a b) (ENNReal.ofReal p) μ :=
  (memLp_piLp_iff.mp (hm.created l hl a.1 b.1)) (a.2,b.2)

private theorem coeff_le {μ : Measure (X.LocHistory J n)} {p : ℝ}
    (hm : MomentInputs X R k A μ p) {l : ℕ} (hl : l < k.val)
    (a b : LiftLabel (X.Grp l) n) :
    (eLpNorm (fun q => newTensor (R := R) (k := k) (A := A) l q a b)
      (ENNReal.ofReal p) μ).toReal ≤ created (R := R) (k := k) (A := A) μ p l := by
  have h := eLpNorm_mono_real (μ := μ) (p := ENNReal.ofReal p)
    (f := fun q => newTensor (R := R) (k := k) (A := A) l q a b)
    (g := fun q => ‖pinBlock (newTensor (R := R) (k := k) (A := A) l q) a.1 b.1‖)
    (coeff_mem hm hl a b).aestronglyMeasurable
    (fun q => PiLp.norm_apply_le (pinBlock (newTensor (R := R) (k := k) (A := A) l q)
      a.1 b.1) (a.2,b.2))
  rw [eLpNorm_norm _ (hm.created l hl a.1 b.1).aestronglyMeasurable] at h
  exact (ENNReal.toReal_mono (hm.created l hl a.1 b.1).eLpNorm_ne_top h).trans
    (norm_le_supReal (fun (xy : X.Grp l × X.Grp l) => hm.created l hl xy.1 xy.2) (a.1,b.1))

/-- A transported coefficient is bounded by the square of the product row budget. -/
theorem transported_coeff {μ : Measure (X.LocHistory J n)} {p r : ℝ}
    (hm : MomentInputs X R k A μ p) (h : StepInputs X R k) (hp : 1 ≤ p) (hr : 0 ≤ r)
    {i l : ℕ} (hil : i ≤ l) (hl : l < k.val)
    (W : LiftLabel (X.Grp i) n → LiftLabel (X.Grp l) n → ℝ)
    (hW : ∀ a b, 0 ≤ W a b) (hrow : ∀ a, ∑ b, W a b ≤ r)
    (hle : ∀ (q : X.LocHistory J n) a b, |X.pinProduct R.lift i l q a b| ≤ W a b)
    (a b : LiftLabel (X.Grp i) n) :
    let f := fun q => liftTensor (X.pinProduct R.lift i l q)
      (newTensor (R := R) (k := k) (A := A) l q) a b
    MemLp f (ENNReal.ofReal p) μ ∧ (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      r^2 * created (R := R) (k := k) (A := A) μ p l := by
  dsimp only
  let U := fun q : X.LocHistory J n => X.pinProduct R.lift i l q
  let F := newTensor (R := R) (k := k) (A := A) l
  let f := fun q => liftTensor (U q) (F q) a b
  let g (cd : LiftLabel (X.Grp l) n × LiftLabel (X.Grp l) n) := fun q => F q cd.1 cd.2
  let w (cd : LiftLabel (X.Grp l) n × LiftLabel (X.Grp l) n) := W a cd.1 * W b cd.2
  have hg (cd) : MemLp (g cd) (ENNReal.ofReal p) μ := coeff_mem hm hl cd.1 cd.2
  have hw (cd) : 0 ≤ w cd := mul_nonneg (hW _ _) (hW _ _)
  have hpoint (q) : ‖f q‖ ≤ ∑ cd, w cd * ‖g cd q‖ := by
    unfold f
    rw [CostLiftTwo.tensor_entry, Fintype.sum_prod_type (fun cd :
      LiftLabel (X.Grp l) n × LiftLabel (X.Grp l) n => w cd * ‖g cd q‖)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hle q a c) (hle q b d)
      (abs_nonneg _) (hW _ _)) (abs_nonneg _)
  have hmeas : AEStronglyMeasurable f μ := by
    unfold f
    simp_rw [CostLiftTwo.tensor_entry]
    have he := Finset.aestronglyMeasurable_sum Finset.univ
      (fun c (_ : c ∈ Finset.univ) =>
        Finset.aestronglyMeasurable_sum Finset.univ fun d _ =>
          (((pinProduct_cont h i l hil hl.le a c).aestronglyMeasurable.mul
            (pinProduct_cont h i l hil hl.le b d).aestronglyMeasurable).mul
            (coeff_mem hm hl c d).aestronglyMeasurable))
    convert he using 1
    ext q
    simp [U,F,Finset.sum_apply,Pi.mul_apply]
  have hsum : MemLp (fun q => ∑ cd, w cd * ‖g cd q‖) (ENNReal.ofReal p) μ :=
    memLp_finsetSum _ fun cd _ => (hg cd).norm.const_mul (w cd)
  have hf : MemLp f (ENNReal.ofReal p) μ := hsum.mono hmeas (ae_of_all _ fun q =>
    (hpoint q).trans (le_abs_self _))
  refine ⟨hf,(moment_majorant hp hf hg w hw hpoint).trans ?_⟩
  let C := created (R := R) (k := k) (A := A) μ p l
  calc
    _ ≤ ∑ cd, w cd * C := Finset.sum_le_sum fun cd _ =>
      mul_le_mul_of_nonneg_left (coeff_le hm hl cd.1 cd.2) (hw cd)
    _ = (∑ cd, w cd) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ r^2 * C := by
      apply mul_le_mul_of_nonneg_right _ (supReal_nonneg _)
      unfold w
      rw [Fintype.sum_prod_type (fun cd : LiftLabel (X.Grp l) n × LiftLabel (X.Grp l) n =>
        W a cd.1 * W b cd.2)]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
      exact mul_le_mul (hrow _) (hrow _) (Finset.sum_nonneg fun d _ => hW _ _) hr

/-- Summing the transported tensors over all later levels retains a uniform row factor. -/
theorem total_bound {μ : Measure (X.LocHistory J n)} {p r : ℝ}
    (hm : MomentInputs X R k A μ p) (h : StepInputs X R k) (hp : 1 ≤ p) (hr : 0 ≤ r)
    {i : ℕ} (hi : i < k.val)
    (hrows : ∀ l ∈ Finset.Ico i k.val,
      ∃ W : LiftLabel (X.Grp i) n → LiftLabel (X.Grp l) n → ℝ,
      (∀ a b, 0 ≤ W a b) ∧ (∀ a, ∑ b, W a b ≤ r) ∧
        ∀ (q : X.LocHistory J n) a b, |X.pinProduct R.lift i l q a b| ≤ W a b) :
    total (R := R) (k := k) (A := A) μ p i ≤
      (Fintype.card (RotPlane n × RotPlane n) : ℝ) * r^2 *
        ∑ l ∈ Finset.Ico i k.val, created (R := R) (k := k) (A := A) μ p l := by
  classical
  let I := {l // l ∈ Finset.Ico i k.val}
  let P := RotPlane n × RotPlane n
  choose W hW hrW hle using fun l : I => hrows l.val l.property
  have hC (l : ℕ) : 0 ≤ created (R := R) (k := k) (A := A) μ p l :=
    supReal_nonneg _
  unfold total
  apply supReal_le (fun (xy : X.Grp i × X.Grp i) => hm.total i hi.le xy.1 xy.2)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => hC l))
  intro xy
  let g (al : P × I) (q : X.LocHistory J n) :=
    liftTensor (X.pinProduct R.lift i al.2.val q)
      (newTensor (R := R) (k := k) (A := A) al.2.val q) (xy.1,al.1.1) (xy.2,al.1.2)
  have hg (al : P × I) := transported_coeff hm h hp hr
    (Finset.mem_Ico.mp al.2.property).1 (Finset.mem_Ico.mp al.2.property).2
    (W al.2) (hW al.2) (hrW al.2) (hle al.2) (xy.1,al.1.1) (xy.2,al.1.2)
  have hpoint (q : X.LocHistory J n) :
      ‖pinBlock (R.atLevel X k A i q).2 xy.1 xy.2‖ ≤ ∑ al : P × I, (1:ℝ) * ‖g al q‖ := by
    refine (LiftEdge.norm_le_sum_abs _).trans ?_
    rw [Fintype.sum_prod_type (fun al : P × I => (1:ℝ) * ‖g al q‖)]
    apply Finset.sum_le_sum
    intro ab _
    change |(R.atLevel X k A i q).2 (xy.1,ab.1) (xy.2,ab.2)| ≤ _
    rw [tensor_expansion i hi.le q]
    have he : (∑ l ∈ Finset.Ico i k.val,
        liftTensor (X.pinProduct R.lift i l q) (newTensor (R := R) (k := k) (A := A) l q))
        (xy.1,ab.1) (xy.2,ab.2) = ∑ l : I, g (ab,l) q := by
      rw [Matrix.sum_apply, ← Finset.sum_attach]
      change (∑ x ∈ (Finset.Ico i k.val).attach, g (ab,x) q) = ∑ x : I, g (ab,x) q
      rfl
    rw [he]
    simpa only [one_mul, Real.norm_eq_abs] using norm_sum_le Finset.univ (fun l : I => g (ab,l) q)
  refine (moment_majorant hp (hm.total i hi.le xy.1 xy.2) (fun al => (hg al).1)
    (fun _ => 1) (fun _ => zero_le_one) hpoint).trans ?_
  calc
    _ ≤ ∑ al : P × I, r^2 * created (R := R) (k := k) (A := A) μ p al.2.val := by
      simp only [one_mul]
      exact Finset.sum_le_sum fun al _ => (hg al).2
    _ = _ := by
      rw [Fintype.sum_prod_type (fun al : P × I =>
        r^2 * created (R := R) (k := k) (A := A) μ p al.2.val)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1
      exact Finset.sum_attach _ _

end SigmaModel.PinMixed
