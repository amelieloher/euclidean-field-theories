module

public import SigmaModel.Proofs.Cost.LiftOne.Algebra
public import SigmaModel.Proofs.Lift.Products.Norms
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! The moments of one-label lift differences in L4915 and L4141–L4148. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.CostLiftOne

noncomputable section

variable {n J L : ℕ} [NeZero L] {X : TorusChain}

/-- Extend history readout to arbitrary level indices for the finite-kernel norm lemma. -/
def readLevel (q : X.LocHistory J n) (i : ℕ) : Config (X.Grp i) n :=
  if h : i ≤ J then q ⟨i, by omega⟩ else fun _ => q 0 0

theorem readLevel_measurable (i : ℕ) :
    Measurable (fun q : X.LocHistory J n => readLevel q i) := by
  unfold readLevel
  split
  · exact measurable_pi_apply _
  · exact Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- One-step kernels are needed only on the prefix ending at k. -/
def kernelPrefix (D : ℕ → LiftStepData n L) (k i : ℕ) :
    LiftKernel (X.Grp i) (X.Grp (i+1)) n :=
  if i < k then (D i).kernel X i else 0

theorem kernelPrefix_measurable (D : ℕ → LiftStepData n L) (k : ℕ)
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)) :
    ∀ i a b, Measurable (fun q : X.LocHistory J n =>
        kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) a b) := by
  intro i a b
  by_cases hi : i < k
  · simp only [kernelPrefix, ite_eq_left hi]
    have h := Tools.smoothKernel_coeff_measurable (hs i hi) a b
    have h₁ := readLevel_measurable (X := X) (n := n) (J := J) i
    have h₂ := readLevel_measurable (X := X) (n := n) (J := J) (i+1)
    change Measurable ((fun z : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      (D i).kernel X i z.1 z.2 a b) ∘
      (fun q : X.LocHistory J n => (readLevel q i, readLevel q (i+1))))
    exact h.comp (h₁.prodMk h₂)
  · simp only [kernelPrefix, ite_eq_right hi]
    exact measurable_const

theorem kernelPrefix_eq (D : ℕ → LiftStepData n L) {k i : ℕ} (hk : k ≤ J)
    (hi : i < k) (q : X.LocHistory J n) :
    kernelPrefix D k i (readLevel q i) (readLevel q (i+1)) =
      X.liftHistoryStep D q i := by
  simp [kernelPrefix, readLevel, TorusChain.liftHistoryStep, hi,
    show i ≤ J by omega, show i+1 ≤ J by omega, show i < J by omega]

theorem lifted_future (D : ℕ → LiftStepData n L) {k : ℕ} (hk : k ≤ J)
    (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (hf : ∀ a, X.IsLocFuture k (F a))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i)) :
    ∀ i ≤ k, ∀ a, X.IsLocFuture i (lifted D k F i a) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro a
    have h : lifted D k F k a = F a := funext fun q =>
      congrFun (lifted_top D k F q) a
    rw [h]
    exact hf a
  | of_succ i hi ih =>
    intro a
    have h : lifted D k F i a = fun q =>
        ∑ b, X.liftHistoryStep D q i a b * lifted D k F (i+1) b q :=
      funext fun q => lifted_step D hi F q a
    rw [h]
    refine ⟨Finset.measurable_fun_sum _ fun b _ => ?_, ?_⟩
    · exact (by
        have hm := kernelPrefix_measurable (J := J) D k hs i a b
        simpa only [kernelPrefix_eq D hk hi] using hm :
        Measurable fun q => X.liftHistoryStep D q i a b).mul (ih b).1
    · intro q q' he
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      · simp only [TorusChain.liftHistoryStep, dite_eq_left (show i < J by omega)]
        let j : Fin J := ⟨i, by omega⟩
        change (D i).kernel X i (q j.castSucc) (q j.succ) a b =
          (D i).kernel X i (q' j.castSucc) (q' j.succ) a b
        rw [he j.castSucc (by simp [j]), he j.succ (by simp [j])]
      · exact (ih b).2 (fun j hj => he j (by exact Nat.le_trans (by omega) hj))

theorem delta_future (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid)
    {k : ℕ} (hk : k ≤ J) (F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ)
    (hf : ∀ a, X.IsLocFuture k (F a))
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    {i : ℕ} (hi : i < k) (a : LiftLabel (X.Grp i) n) :
    X.IsLocFuture i (delta D g k F i a) := by
  have h₁ := lifted_future D hk F hf hs i hi.le a
  have h₂ := lifted_future D hk F hf hs (i+1) (by omega)
    ((X.per i).blockOf (g i) (X.per (i+1)) a.1, a.2)
  change X.IsLocFuture i (fun q => lifted D k F i a q -
    lifted D k F (i+1) ((X.per i).blockOf (g i) (X.per (i+1)) a.1, a.2) q)
  unfold TorusChain.IsLocFuture
  exact ⟨h₁.1.sub h₂.1, fun q q' he => congrArg₂ (· - ·) (h₁.2 he)
    (h₂.2 (fun j hj => he j (Nat.le_trans (by omega) hj)))⟩

/-- Changing finite label coordinates by an equivalence leaves the mixed norm unchanged. -/
theorem squareNorm_equiv {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] (μ : Measure Ω) (p : ℝ) (e : A ≃ B)
    (f : B → Ω → ℝ) :
    Bg.MixedNorm.squareNorm μ p (fun a => f (e a)) = Bg.MixedNorm.squareNorm μ p f := by
  unfold Bg.MixedNorm.squareNorm
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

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

theorem parent_copy_mulVec (g : ℕ → StepGrid) (i : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (A : LiftLabel (X.Grp (i+1)) n → ℝ) :
    X.liftCopy g i 1 *ᵥ A = readParent g i A := by
  classical
  have he (x : X.Grp i) :
      X.liftAncestor g i 1 x = (X.per i).blockOf (g i) (X.per (i+1)) x := by
    rw [Tools.liftAncestor_succ X g i 0 hg hc]
    simp [TorusChain.liftAncestor, ancestor, Periods.proj_lift]
  ext x
  simp only [Matrix.mulVec, dotProduct, TorusChain.liftCopy, liftPlaneKernel, Matrix.of_apply, he]
  rw [Finset.sum_eq_single ((X.per i).blockOf (g i) (X.per (i+1)) x.1, x.2)]
  · simp [readParent]
  · rintro ⟨y, τ⟩ _ hn
    by_cases ht : x.2 = τ
    · subst τ
      have h : (X.per i).blockOf (g i) (X.per (i+1)) x.1 ≠ y := fun h => hn (by rw [h])
      simp [h]
    · simp [ht]
  · simp

theorem delta_depth (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (i m : ℕ)
    (hg : (g i).IsLawful) (hc : (X.per i).IsCoarse (g i) (X.per (i+1)))
    (F : LiftLabel (X.Grp (i+(m+1))) n → X.LocHistory J n → ℝ)
    (a : LiftLabel (X.Grp i) n) (q : X.LocHistory J n) :
    delta D g (i+(m+1)) F i a q =
      ((X.liftHistoryProduct D i (m+1) q -
        X.liftTailCopy g (X.liftHistoryStep D q) i m) *ᵥ (fun b => F b q)) a := by
  classical
  have hmain := pinProduct_depth D q i (m+1)
  have htail (k' : ℕ) (e : i+1+m = k') :
      X.pinProduct D (i+1) k' q =
        (X.liftHistoryProduct D (i+1) m q).submatrix id
          (cast (congrArg (fun j => LiftLabel (X.Grp j) n) e.symm)) := by
    subst k'
    exact pinProduct_depth D q (i+1) m
  have htail' : X.liftTailCopy g (X.liftHistoryStep D q) i m =
      X.liftCopy g i 1 * X.pinProduct D (i+1) (i+(m+1)) q := by
    rw [htail _ (by omega)]
    ext x y
    simp [TorusChain.liftTailCopy, TorusChain.liftHistoryProduct,
      Matrix.mul_apply, Matrix.submatrix_apply]
  unfold delta lifted
  rw [Matrix.sub_mulVec, htail', ← Matrix.mulVec_mulVec, parent_copy_mulVec g i hg hc, hmain]
  rfl

/-- The one-label version of the copy defect norm, in absolute indices. -/
theorem delta_norm (n : ℕ) (ρ H₀ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hH : 0 < H₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (φ : ℝ → ℝ), IsBump φ → 2 ≤ L →
    ∀ (X : TorusChain) (J k : ℕ), k ≤ J →
    let g := fun _ : ℕ => ordinaryGrid φ L
    X.IsCompatible g k → ∀ D : ℕ → LiftStepData n L,
    (∀ i < k, LiftSmoothKernel ((D i).kernel X i)) →
    (∀ i < k, LiftStepMajorized X (g i) i ((D i).kernel X i) ρ H₀) →
    ∀ (μ : Measure (X.LocHistory J n)) (p : ℝ), 1 ≤ p →
    ∀ F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ,
    (∀ a, MemLp (F a) (ENNReal.ofReal p) μ) →
    ∀ i < k, (∀ a, MemLp (delta D g k F i a) (ENNReal.ofReal p) μ) ∧
      Bg.MixedNorm.squareNorm μ p (delta D g k F i) ≤
        C * ρ ^ (k-i-1) * (L : ℝ) ^ (k-i) * Bg.MixedNorm.squareNorm μ p F := by
  obtain ⟨C, hC, hnorm⟩ := LiftCopyNorms.proof n ρ H₀ hρ hρ' hH
  refine ⟨C, hC, ?_⟩
  intro L instL φ hφ hL X J k hk g hc D hs hm μ p hp F hf i hi
  obtain ⟨m, rfl⟩ : ∃ m, k = i+(m+1) := ⟨k-i-1, by omega⟩
  let U := kernelPrefix (X := X) D (i+(m+1))
  let V := fun q : X.LocHistory J n => X.liftHistoryStep D q
  let V' := fun q : X.LocHistory J n => fun j => U j (readLevel q j) (readLevel q (j+1))
  let e := Equiv.funUnique (Fin 1) (LiftLabel (X.Grp (i+(m+1))) n)
  let e' := Equiv.funUnique (Fin 1) (LiftLabel (X.Grp i) n)
  have hm' : ∀ j ∈ Finset.Ico i (i+(m+1)), LiftStepMajorized X (g j) j (U j) ρ H₀ := by
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    simpa [U, kernelPrefix, hj'] using hm j hj'
  obtain ⟨hlp, hbound⟩ := hnorm φ L hφ hL X i m 1 (Or.inl rfl) hc U hm'
    μ p (fun j q => readLevel q j) hp (kernelPrefix_measurable D _ hs)
      (fun b => F (e b)) fun b => hf (e b)
  have hfull (q : X.LocHistory J n) :
      X.liftProduct (V' q) i (m+1) = X.liftProduct (V q) i (m+1) :=
    product_congr _ _ i (m+1) fun j hj =>
      kernelPrefix_eq D hk (Finset.mem_Ico.mp hj).2 q
  have htail (q : X.LocHistory J n) :
      X.liftTailCopy g (V' q) i m = X.liftTailCopy g (V q) i m := by
    unfold TorusChain.liftTailCopy
    rw [product_congr (V' q) (V q) (i+1) m (fun j hj =>
      kernelPrefix_eq D hk (by have := (Finset.mem_Ico.mp hj).2; omega) q)]
  have he (a : Fin 1 → LiftLabel (X.Grp i) n) (q : X.LocHistory J n) :
      liftKernelAct (liftDegreeKernel 1 (X.liftProduct (V' q) i (m+1)) -
        liftDegreeKernel 1 (X.liftTailCopy g (V' q) i m)) (fun b => F (e b)) a q =
      delta D g (i+(m+1)) F i (e' a) q := by
    rw [hfull, htail, delta_depth D g i m (ordinaryGrid_isLawful φ (by omega))
      (hc i (by omega))]
    simp only [liftKernelAct, liftDegreeKernel, Fin.prod_univ_one, Pi.sub_apply,
      smul_eq_mul, TorusChain.liftHistoryProduct, Matrix.mulVec, dotProduct]
    apply Fintype.sum_equiv e
    intro b
    rfl
  have he' (a : Fin 1 → LiftLabel (X.Grp i) n) :
      (fun q => liftKernelAct (liftDegreeKernel 1 (X.liftProduct (V' q) i (m+1)) -
        liftDegreeKernel 1 (X.liftTailCopy g (V' q) i m)) (fun b => F (e b)) a q) =
      delta D g (i+(m+1)) F i (e' a) := funext (he a)
  change (∀ a, MemLp (fun q => liftKernelAct
    (liftDegreeKernel 1 (X.liftProduct (V' q) i (m+1)) -
      liftDegreeKernel 1 (X.liftTailCopy g (V' q) i m)) (fun b => F (e b)) a q)
      (ENNReal.ofReal p) μ) at hlp
  simp_rw [he'] at hlp
  change Bg.MixedNorm.squareNorm μ p (fun a q => liftKernelAct
    (liftDegreeKernel 1 (X.liftProduct (V' q) i (m+1)) -
      liftDegreeKernel 1 (X.liftTailCopy g (V' q) i m)) (fun b => F (e b)) a q) ≤ _ at hbound
  rw [funext he', squareNorm_equiv μ p e'] at hbound
  change _ ≤ C * ρ ^ m * (L : ℝ) ^ (1 * (m+1)) *
    Bg.MixedNorm.squareNorm μ p (fun b => F (e b)) at hbound
  rw [squareNorm_equiv μ p e, one_mul] at hbound
  rw [show i+(m+1)-i-1 = m by omega, show i+(m+1)-i = m+1 by omega]
  exact ⟨fun a => by simpa using hlp (e'.symm a), hbound⟩

end

end SigmaModel.CostLiftOne
