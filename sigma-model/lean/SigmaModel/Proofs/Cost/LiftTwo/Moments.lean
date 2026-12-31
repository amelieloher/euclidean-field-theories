module

public import SigmaModel.Proofs.Cost.LiftTwo.Algebra
public import SigmaModel.Proofs.Lift.Products.Norms
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! Future measurability and the degree-two moment loss in L4915 and L4141–L4148. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostLiftTwo

open FormCalc

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}

def readLevel (q : X.LocHistory J n) (i : ℕ) : Config (X.Grp i) n :=
  if h : i ≤ J then q ⟨i, by omega⟩ else fun _ => q 0 0

theorem readLevel_measurable (i : ℕ) :
    Measurable (fun q : X.LocHistory J n => readLevel q i) := by
  unfold readLevel
  split
  · exact measurable_pi_apply _
  · exact Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

def kernelPrefix (D : ℕ → LiftStepData n L) (k i : ℕ) :
    LiftKernel (X.Grp i) (X.Grp (i+1)) n :=
  if i < k then (D i).kernel X i else 0

theorem kernelPrefix_measurable (D : ℕ → LiftStepData n L) (k : ℕ)
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)) :
    ∀ i a b, Measurable (fun q : X.LocHistory J n =>
        kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) a b) := by
  intro i a b
  by_cases hi : i < k
  · have he : (fun q : X.LocHistory J n =>
        kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) a b) =
        fun q => (D i).kernel X i (readLevel q i) (readLevel q (i+1)) a b := by
      funext q
      rw [kernelPrefix, ite_eq_left hi]
    rw [he]
    have hq : Measurable (fun q : X.LocHistory J n => readLevel q i) :=
      readLevel_measurable i
    have hq' : Measurable (fun q : X.LocHistory J n => readLevel q (i+1)) :=
      readLevel_measurable (i+1)
    have hme := Tools.smoothKernel_coeff_measurable (hs i hi) a b
    simpa only [Function.comp_def] using hme.comp (hq.prodMk hq')
  · have he : (fun q : X.LocHistory J n =>
        kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) a b) = fun _ => 0 := by
      funext q
      rw [kernelPrefix, ite_eq_right hi]
      rfl
    rw [he]
    exact measurable_const

theorem kernelPrefix_eq (D : ℕ → LiftStepData n L) {k i : ℕ} (hk : k ≤ J)
    (hi : i < k) (q : X.LocHistory J n) :
    kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) =
      X.liftHistoryStep D q i := by
  simp [kernelPrefix, readLevel, TorusChain.liftHistoryStep, hi,
    show i ≤ J by omega, show i+1 ≤ J by omega, show i < J by omega]

theorem product_congr
    (U V : ∀ j, Matrix (LiftLabel (X.Grp j) n) (LiftLabel (X.Grp (j+1)) n) ℝ)
    (i m : ℕ) (h : ∀ j ∈ Finset.Ico i (i+m), U j = V j) :
    X.liftProduct U i m = X.liftProduct V i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [TorusChain.liftProduct]
    rw [ih (fun j hj => h j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)),
      h (i+m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]

theorem lifted_step (D : ℕ → LiftStepData n L) {k i : ℕ} (hi : i < k)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (q : X.LocHistory J n) :
    lifted D k i F q = liftTensor (X.liftHistoryStep D q i) (lifted D k (i+1) F q) := by
  unfold lifted
  rw [pinProduct_first D q hi, tensor_comp]

theorem lifted_future (D : ℕ → LiftStepData n L) {k : ℕ} (hk : k ≤ J)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (hf : ∀ a b, X.IsLocFuture k (fun q => F q a b))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)) :
    ∀ i ≤ k, ∀ a b, X.IsLocFuture i (fun q => lifted D k i F q a b) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => simpa only [lifted_diag] using hf
  | of_succ i hi ih =>
    intro a b
    simp only [lifted_step D hi, tensor_entry]
    refine ⟨Finset.measurable_fun_sum _ fun c _ =>
      Finset.measurable_fun_sum _ fun d _ => ?_, ?_⟩
    · have hM (x y) : Measurable fun q : X.LocHistory J n =>
          X.liftHistoryStep D q i x y := by
        simpa only [kernelPrefix_eq D hk hi] using
          kernelPrefix_measurable (J := J) D k hs i x y
      exact ((hM a c).mul (hM b d)).mul (ih c d).1
    · intro q q' he
      have hM : X.liftHistoryStep D q i = X.liftHistoryStep D q' i := by
        simp only [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega)]
        let j : Fin J := ⟨i, by omega⟩
        change (D i).kernel X i (q j.castSucc) (q j.succ) =
          (D i).kernel X i (q' j.castSucc) (q' j.succ)
        rw [he j.castSucc (by simp [j]), he j.succ (by simp [j])]
      simp only [hM]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      exact congrArg (fun u => X.liftHistoryStep D q' i a c *
        X.liftHistoryStep D q' i b d * u)
        ((ih c d).2 (fun j hj => he j (Nat.le_trans (by omega : i ≤ i+1) hj)))

theorem difference_future (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    {k : ℕ} (hk : k ≤ J)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (hf : ∀ a b, X.IsLocFuture k (fun q => F q a b))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    {i : ℕ} (hi : i < k) (a b : LiftLabel (X.Grp i) n) :
    X.IsLocFuture i (fun q => difference D g k i F q a b) := by
  have h₁ := lifted_future D hk F hf hs i hi.le a b
  have h₂ := lifted_future D hk F hf hs (i+1) (by omega)
    (parentLabel g i a) (parentLabel g i b)
  exact ⟨h₁.1.sub h₂.1, fun q q' he => congrArg₂ (· - ·) (h₁.2 he)
    (h₂.2 (fun j hj => he j (Nat.le_trans (by omega : i ≤ i+1) hj)))⟩

theorem pairNorm_tuple {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (p : ℝ) (F : A → A → Ω → ℝ) :
    Bg.MixedNorm.squareNorm μ p (fun x : Fin 2 → A => F (x 0) (x 1)) =
      pairNorm μ p F * Real.sqrt 2 := by
  unfold pairNorm Bg.MixedNorm.squareNorm
  have h := Fintype.sum_equiv (finTwoArrowEquiv A)
    (fun x => lpNorm (F (x 0) (x 1)) (ENNReal.ofReal p) μ ^ 2)
    (fun x => lpNorm (F x.1 x.2) (ENNReal.ofReal p) μ ^ 2) (fun _ => rfl)
  rw [h]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]

theorem tupleAct {Ω A B : Type*} [Fintype B] (P Q : Matrix A B ℝ)
    (F : Ω → Matrix B B ℝ) (a : Fin 2 → A) (ω : Ω) :
    liftKernelAct (liftDegreeKernel 2 P - liftDegreeKernel 2 Q)
      (fun b : Fin 2 → B => fun ω => F ω (b 0) (b 1)) a ω =
      (liftTensor P (F ω) - liftTensor Q (F ω)) (a 0) (a 1) := by
  classical
  unfold liftKernelAct
  simp only [Pi.sub_apply, liftDegreeKernel, Fin.prod_univ_two, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Matrix.sub_apply, tensor_entry]
  have hs (R : Matrix A B ℝ) :
      (∑ x : Fin 2 → B, R (a 0) (x 0) * R (a 1) (x 1) * F ω (x 0) (x 1)) =
      ∑ b, ∑ b', R (a 0) b * R (a 1) b' * F ω b b' := by
    calc
      _ = ∑ x : B × B, R (a 0) x.1 * R (a 1) x.2 * F ω x.1 x.2 :=
        Fintype.sum_equiv (finTwoArrowEquiv B) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_prod_type _
  rw [hs P, hs Q]

open Classical in
theorem liftCopy_one (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1))) :
    X.liftCopy (n := n) g i 1 =
      Matrix.of fun a b => if parentLabel g i a = b then 1 else 0 := by
  classical
  ext a b
  rcases b with ⟨y, τ⟩
  have h := Tools.liftAncestor_succ X g i 0 hg hc a.1
  simp only [Nat.add_zero, TorusChain.liftAncestor, ancestor, Periods.proj_lift] at h
  simp only [TorusChain.liftCopy, liftPlaneKernel, Matrix.of_apply, parentLabel, Prod.mk.injEq]
  rw [show X.liftAncestor g i 1 a.1 = (X.per i).blockOf (g i) (X.per (i+1)) a.1 from h]
  by_cases h₁ : a.2 = τ <;> simp [h₁]

theorem liftTailCopy_tensor (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    (i m : ℕ) (hg : (g i).IsLawful)
    (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (ω : X.LocHistory J n)
    (F : Matrix (LiftLabel (X.Grp (i+(m+1))) n) (LiftLabel (X.Grp (i+(m+1))) n) ℝ) :
    liftTensor (X.liftTailCopy g (X.liftHistoryStep D ω) i m) F =
      readTensor (parentLabel g i) (liftTensor (X.pinProduct D (i+1) (i+(m+1)) ω) F) := by
  classical
  have he : i+1+m = i+(m+1) := by omega
  have hp (j : ℕ) (h : i+1+m = j) :
      X.pinProduct D (i+1) j ω =
        (X.liftHistoryProduct D (i+1) m ω).submatrix id
          (cast (congrArg (fun j => LiftLabel (X.Grp j) n) h.symm)) := by
    subst j
    rw [pinProduct_depth]
    rfl
  have htail : X.liftTailCopy g (X.liftHistoryStep D ω) i m =
      X.liftCopy g i 1 * X.pinProduct D (i+1) (i+(m+1)) ω := by
    rw [hp _ he]
    rfl
  rw [htail, tensor_comp, liftCopy_one g i hg hc, tensor_read]

/-- Applying the degree-two copy estimate on ordered tuples gives the pair-norm estimate. -/
theorem difference_moments (φ : ℝ → ℝ) (hb : IsBump φ)
    (hL : 2 ≤ L) (ρ H₀ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hH : 0 < H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀
    (X : TorusChain) (J : ℕ) (D : ℕ → LiftStepData n L) (k : ℕ) (_hk : k ≤ J) (g : ℕ → StepGrid)
    (_hg : g = fun _ => ordinaryGrid φ L)
    (_hcompat : X.IsCompatible g k)
    (_hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (_hm : ∀ i < k, LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H₀)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) (_hp : 1 ≤ p)
    (F : X.LocHistory J n → Matrix (LiftLabel (X.Grp k) n) (LiftLabel (X.Grp k) n) ℝ)
    (_hF : ∀ a b, MemLp (fun q => F q a b) (ENNReal.ofReal p) μ)
    (i : ℕ) (_hi : i < k),
    (∀ a b, MemLp (fun q => difference D g k i F q a b) (ENNReal.ofReal p) μ) ∧
    pairNorm μ p (fun a b q => difference D g k i F q a b) ≤
      C * ρ ^ (k-i-1) * (L : ℝ) ^ (2 * (k-i)) *
      pairNorm μ p (fun a b q => F q a b) := by
  obtain ⟨C, hC, hNorm⟩ := LiftCopyNorms.proof n ρ H₀ hρ hρ' hH
  refine ⟨C, hC, ?_⟩
  intro X J D k hk g hg hcompat hs hm μ p hp F hF i hi
  obtain ⟨m, rfl⟩ : ∃ m, k = i+(m+1) := ⟨k-i-1, by omega⟩
  subst g
  let g := fun _ : ℕ => ordinaryGrid φ L
  let U := kernelPrefix (X := X) D (i+(m+1))
  let V (ω : X.LocHistory J n) j := U j (readLevel ω j) (readLevel ω (j+1))
  have hV (ω : X.LocHistory J n) (j : ℕ) (hj : j < i+(m+1)) :
      V ω j = X.liftHistoryStep D ω j := kernelPrefix_eq D hk hj ω
  have hmaj (j : ℕ) (hj : j ∈ Finset.Ico i (i+(m+1))) :
      LiftStepMajorized X (g j) j (U j) ρ H₀ := by
    have hj' := (Finset.mem_Ico.mp hj).2
    simpa [U, kernelPrefix, hj'] using hm j hj'
  let f (x : Fin 2 → LiftLabel (X.Grp (i+(m+1))) n) (ω : X.LocHistory J n) :=
    F ω (x 0) (x 1)
  have h := hNorm φ L hb hL X i m 2 (Or.inr rfl) hcompat U hmaj μ p
    (fun j ω => readLevel ω j) hp (kernelPrefix_measurable D _ hs) f
    (fun x => hF (x 0) (x 1))
  have hfull (ω : X.LocHistory J n) :
      X.liftProduct (V ω) i (m+1) = X.pinProduct D i (i+(m+1)) ω := by
    rw [pinProduct_depth]
    exact product_congr _ _ _ _ fun j hj => hV ω j (Finset.mem_Ico.mp hj).2
  have htail (ω : X.LocHistory J n) :
      X.liftTailCopy g (V ω) i m = X.liftTailCopy g (X.liftHistoryStep D ω) i m := by
    unfold TorusChain.liftTailCopy
    rw [product_congr _ (X.liftHistoryStep D ω) _ _ (by
      intro j hj
      exact hV ω j (by have := (Finset.mem_Ico.mp hj).2; omega))]
  have hEq (x : Fin 2 → LiftLabel (X.Grp i) n) (ω : X.LocHistory J n) :
      liftKernelAct (liftDegreeKernel 2 (X.liftProduct (V ω) i (m+1)) -
        liftDegreeKernel 2 (X.liftTailCopy g (V ω) i m)) f x ω =
          difference D g (i+(m+1)) i F ω (x 0) (x 1) := by
    rw [hfull, htail, tupleAct, liftTailCopy_tensor D g i m
      (ordinaryGrid_isLawful φ (by omega)) (hcompat i hi)]
    rfl
  let diff (x : Fin 2 → LiftLabel (X.Grp i) n) (ω : X.LocHistory J n) :=
    difference D g (i+(m+1)) i F ω (x 0) (x 1)
  have heq : (fun x ω => liftKernelAct
    (liftDegreeKernel 2 (X.liftProduct (V ω) i (m+1)) -
      liftDegreeKernel 2 (X.liftTailCopy g (V ω) i m)) f x ω) = diff :=
    funext fun x => funext fun ω => hEq x ω
  have h' : (∀ x, MemLp (diff x) (ENNReal.ofReal p) μ) ∧
      Bg.MixedNorm.squareNorm μ p diff ≤
        C * ρ ^ m * (L : ℝ) ^ (2*(m+1)) * Bg.MixedNorm.squareNorm μ p f := by
    rw [← heq]
    exact h
  clear h
  refine ⟨fun a b => ?_, ?_⟩
  · have hpair := h'.1 ((finTwoArrowEquiv _).symm (a,b))
    have he := (finTwoArrowEquiv (LiftLabel (X.Grp i) n)).apply_symm_apply (a,b)
    have h₀ : ((finTwoArrowEquiv _).symm (a,b)) 0 = a := congrArg Prod.fst he
    have h₁ : ((finTwoArrowEquiv _).symm (a,b)) 1 = b := congrArg Prod.snd he
    simpa only [diff, h₀, h₁] using hpair
  · have hn := h'.2
    dsimp only [diff, f] at hn
    have hl := pairNorm_tuple μ p (fun a b ω => difference D g (i+(m+1)) i F ω a b)
    have hr := pairNorm_tuple μ p (fun a b ω => F ω a b)
    rw [hl, hr] at hn
    rw [show i+(m+1)-i-1 = m by omega, show i+(m+1)-i = m+1 by omega]
    exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hn) (by positivity : 0 < Real.sqrt 2)

end
end SigmaModel.CostLiftTwo


