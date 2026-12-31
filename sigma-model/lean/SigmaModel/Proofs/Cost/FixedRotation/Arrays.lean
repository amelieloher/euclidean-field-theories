module

public import SigmaModel.Proofs.Cost.FixedRotation.Telescope
public import SigmaModel.Proofs.Cost.LiftOne.Support
public import SigmaModel.Proofs.Cost.Copied.Fields
public import SigmaModel.Proofs.Cost.PathLength.Energy

/-! Smooth future arrays and their projections for L4953–L4961. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal Matrix.Norms.Elementwise
namespace SigmaModel.CostFixedRotation

open Bg FormCalc CostLiftOne
variable {X : TorusChain} {n J L : ℕ} [NeZero L]

/-- Smooth ambient representatives and future dependence of an array on a finite history. -/
structure FutureArray (X : TorusChain) (n J i : ℕ) where
  coeff : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ
  future : X.IsLocFuture i coeff
  smooth : ∀ a, PinSmooth (fun q => coeff (X.pinHistory q) a)

omit [NeZero L] in
theorem FutureArray.continuous_coeff {i : ℕ} (F : FutureArray X n J i) (a) :
    Continuous (fun q => F.coeff q a) :=
  CostCopied.pinSmooth_continuous (F.smooth a)

omit [NeZero L] in
theorem FutureArray.continuous {i : ℕ} (F : FutureArray X n J i) :
    Continuous F.coeff :=
  continuous_pi fun a => F.continuous_coeff a

omit [NeZero L] in
theorem FutureArray.memLp {i : ℕ} (F : FutureArray X n J i)
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ] (p : ℝ) (a) :
    MemLp (fun q => F.coeff q a) (ENNReal.ofReal p) μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (F.continuous_coeff a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero L] in
theorem FutureArray.size_continuous {i : ℕ} (F : FutureArray X n J i) (x) :
    Continuous (fun q => liftAtSite (F.coeff q) x) := by
  unfold liftAtSite
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun τ => F.continuous_coeff (x,τ)

omit [NeZero L] in
theorem FutureArray.size_memLp {i : ℕ} (F : FutureArray X n J i)
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ] (p : ℝ) (x) :
    MemLp (fun q => liftAtSite (F.coeff q) x) (ENNReal.ofReal p) μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (F.size_continuous x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NeZero L] in
theorem FutureArray.pinStart {i : Fin (J+1)} (F : FutureArray X n J i)
    (S : Set (X.Grp i)) (hS : ∀ q a, a.1 ∉ S → F.coeff q a = 0)
    (hF : ∀ q x, ‖liftAtSite (F.coeff q) x‖ ≤ 1 ∧
      liftGenerator (F.coeff q) x (q i x) = 0) :
    PinStart X i S F.coeff :=
  ⟨F.future, F.smooth, hF, hS⟩

omit [NeZero L] in
theorem FutureArray.of_ambient {i : ℕ}
    (F : LiftLabel (X.Grp i) n → X.LocHistory J n → ℝ)
    (hf : ∀ a, X.IsLocFuture i (F a))
    (G : (∀ j : Fin (J+1), X.Grp j → Amb n) → LiftLabel (X.Grp i) n → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (he : ∀ q a, G (fun j => Bg.ambientConfig (q j)) a = F a q) :
    ∃ A : FutureArray X n J i, A.coeff = fun q a => F a q := by
  refine ⟨⟨fun q a => F a q, ⟨Measurable.of_eval fun a => (hf a).1, ?_⟩, ?_⟩, rfl⟩
  · intro q q' h
    funext a
    exact (hf a).2 h
  · intro a
    let read (q : X.PinSite J → Amb n) (j : Fin (J+1)) (x : X.Grp j) := q ⟨j,x⟩
    have hread : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) read := by
      apply contDiff_pi.mpr
      intro j
      apply contDiff_pi.mpr
      intro x
      exact contDiff_apply ℝ _ (⟨j,x⟩ : X.PinSite J)
    refine ⟨fun q => G (read q) a, (contDiff_apply ℝ _ a).comp (hG.comp hread), ?_⟩
    intro q
    exact he (X.pinHistory q) a

omit [NeZero L] in
noncomputable def FutureArray.scale {i : ℕ} (F : FutureArray X n J i) (c : ℝ) :
    FutureArray X n J i where
  coeff q a := c * F.coeff q a
  future := ⟨Measurable.of_eval fun a => (F.continuous_coeff a).measurable.const_mul c,
    fun q q' h => by dsimp only; rw [F.future.2 h]⟩
  smooth a := by
    obtain ⟨G, hG, he⟩ := F.smooth a
    exact ⟨fun q => c * G q, contDiff_const.mul hG, fun q => congrArg (c * ·) (he q)⟩

omit [NeZero L] in
theorem FutureArray.smooth_matrix {i : ℕ} (F : FutureArray X n J i) (x : X.Grp i) :
    ∃ M : (X.PinSite J → Amb n) → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) M ∧ ∀ q, M (Bg.ambientConfig q) =
        spinMatrix (liftGenerator (F.coeff (X.pinHistory q)) x) := by
  classical
  choose G hG he using F.smooth
  let M (q : X.PinSite J → Amb n) := spinMatrix (liftGenerator (fun a => G a q) x)
  refine ⟨M, contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_, ?_⟩
  · have hM (q : X.PinSite J → Amb n) :
        M q i j = ∑ τ : Bg.RotPlane n,
          G (x,τ) q * spinMatrix (planeGenerator τ) i j := by
      unfold M spinMatrix liftGenerator
      change (EuclideanSpace.proj i) ((∑ τ : Bg.RotPlane n,
        G (x,τ) q • planeGenerator τ) (EuclideanSpace.single j 1)) = _
      simp [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
    simp_rw [hM]
    exact ContDiff.sum fun τ _ => (hG (x,τ)).mul contDiff_const
  · intro q
    simp [M, he]

omit [NeZero L] in
noncomputable def FutureArray.vertical {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J) :
    FutureArray X n J i where
  coeff q := pinVertical (q ⟨i, by omega⟩) (F.coeff q)
  smooth a := by
    obtain ⟨M, hM, he⟩ := F.smooth_matrix a.1
    let f (q : X.PinSite J → Amb n) :=
      verticalPart (q ⟨⟨i, by omega⟩, a.1⟩) (M q)
    have hspin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : X.PinSite J → Amb n => q ⟨⟨i, by omega⟩, a.1⟩) :=
      contDiff_apply ℝ _ _
    have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
      hM.sub (CostPathLength.HistoryPath.horizontal_smooth _ _ hspin hM)
    exact ⟨fun q => f q a.2.1.2 a.2.1.1,
      (contDiff_pi.mp (contDiff_pi.mp hf _) _), fun q => by simp [f, he, pinVertical,
        TorusChain.pinHistory, Bg.ambientConfig]⟩
  future := by
    constructor
    · apply Measurable.of_eval
      intro a
      have hF := F.continuous
      have h : Continuous (fun q : X.LocHistory J n =>
          spinMatrix (liftGenerator (F.coeff q) a.1)) := by
        apply continuous_pi
        intro j
        apply continuous_pi
        intro k
        unfold spinMatrix liftGenerator
        fun_prop
      have he : Continuous (fun q : X.LocHistory J n => q ⟨i, by omega⟩ a.1) := by fun_prop
      have hh := CostPathLength.HistoryPath.continuous_horizontal
        (fun q : X.LocHistory J n => q ⟨i, by omega⟩ a.1) _ he h
      exact ((continuous_apply _).comp ((continuous_apply _).comp (h.sub hh))).measurable
    · intro q q' h
      dsimp only
      rw [F.future.2 h, h ⟨i, by omega⟩ (show i ≤ i from le_rfl)]

omit [NeZero L] in
noncomputable def FutureArray.sub {i : ℕ} (F G : FutureArray X n J i) :
    FutureArray X n J i where
  coeff q := F.coeff q - G.coeff q
  future := ⟨F.future.1.sub G.future.1, fun q q' h => by
    dsimp only
    rw [F.future.2 h, G.future.2 h]⟩
  smooth a := by
    obtain ⟨f, hf, he⟩ := F.smooth a
    obtain ⟨g, hg, hg'⟩ := G.smooth a
    exact ⟨f-g, hf.sub hg, fun q => by simp [he q, hg' q]⟩

omit [NeZero L] in
noncomputable def FutureArray.horizontal {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J) :
    FutureArray X n J i := F.sub (F.vertical hi)

omit [NeZero L] in
theorem FutureArray.horizontal_eq {i : ℕ} (F : FutureArray X n J i) (hi : i ≤ J)
    (q : X.LocHistory J n) :
    (F.horizontal hi).coeff q = horizontalCoeffs (q ⟨i, by omega⟩) (F.coeff q) := by
  have h := split_coeffs (q ⟨i, by omega⟩) (F.coeff q)
  change F.coeff q - pinVertical _ _ = _
  rw [← add_sub_cancel_right (horizontalCoeffs _ _) (pinVertical _ _)]
  rw [h]

omit [NeZero L] in
noncomputable def FutureArray.copy {k i : ℕ} (F : FutureArray X n J k)
    (g : ℕ → StepGrid) (hi : i ≤ k) : FutureArray X n J i where
  coeff q := copyAt g k (F.coeff q) i
  future := by
    let index (a : LiftLabel (X.Grp i) n) : LiftLabel (X.Grp k) n :=
      (cast (congrArg X.Grp (Nat.add_sub_of_le hi)) (X.liftAncestor g i (k-i) a.1), a.2)
    refine ⟨Measurable.of_eval fun a => ?_, ?_⟩
    · simpa only [copyAt, dite_eq_left hi] using (F.continuous_coeff (index a)).measurable
    · intro q q' he
      dsimp only
      rw [F.future.2 (fun j hj => he j (hi.trans hj))]
  smooth a := by
    simpa only [copyAt, dite_eq_left hi] using
      F.smooth (cast (congrArg X.Grp (Nat.add_sub_of_le hi)) (X.liftAncestor g i (k-i) a.1), a.2)

theorem step_future {i : ℕ} (F : FutureArray X n J (i+1))
    (D : ℕ → LiftStepData n L) (hi : i < J)
    (hs : LiftSmoothKernel ((D i).kernel X i)) :
    let j : Fin J := ⟨i,hi⟩
    X.IsLocFuture i (fun q => (D i).kernel X i (q j.castSucc) (q j.succ) *ᵥ F.coeff q) := by
  intro j
  refine ⟨Measurable.of_eval fun a => ?_, ?_⟩
  · change Measurable (fun q : X.LocHistory J n =>
      ∑ b, (D i).kernel X i (q j.castSucc) (q j.succ) a b * F.coeff q b)
    apply Finset.measurable_fun_sum
    intro b _
    have hm := Tools.smoothKernel_coeff_measurable hs a b
    have hread : Measurable (fun q : X.LocHistory J n => (q j.castSucc, q j.succ)) :=
      (measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ)
    exact (hm.comp hread).mul (F.continuous_coeff b).measurable
  · intro q q' he
    change (D i).kernel X i (q j.castSucc) (q j.succ) *ᵥ F.coeff q =
      (D i).kernel X i (q' j.castSucc) (q' j.succ) *ᵥ F.coeff q'
    have h1 : q j.castSucc = q' j.castSucc := he j.castSucc (show i ≤ i from le_rfl)
    have h2 : q j.succ = q' j.succ := he j.succ (show i ≤ i+1 by omega)
    rw [h1, h2, F.future.2 (fun k hk => he k (by exact Nat.le_trans (by omega) hk))]

theorem step_smooth {i : ℕ} (F : FutureArray X n J (i+1))
    (D : ℕ → LiftStepData n L) (hi : i < J)
    (hs : LiftSmoothKernel ((D i).kernel X i)) (a : LiftLabel (X.Grp i) n) :
    let j : Fin J := ⟨i,hi⟩
    PinSmooth (fun q => ((D i).kernel X i (X.pinHistory q j.castSucc)
      (X.pinHistory q j.succ) *ᵥ F.coeff (X.pinHistory q)) a) := by
  intro j
  obtain ⟨G, hG, he⟩ := hs
  choose f hf hf' using F.smooth
  let input (q : X.PinSite J → Amb n) : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) :=
    (fun x => q ⟨j.castSucc,x⟩, fun x => q ⟨j.succ,x⟩)
  have hinput : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) input := by
    apply ContDiff.prodMk
    · exact contDiff_pi.mpr fun x => contDiff_apply ℝ _ (⟨j.castSucc,x⟩ : X.PinSite J)
    · exact contDiff_pi.mpr fun x => contDiff_apply ℝ _ (⟨j.succ,x⟩ : X.PinSite J)
  let f' (q : X.PinSite J → Amb n) := ∑ b, G (input q) a b * f b q
  refine ⟨f', ContDiff.sum fun b _ => ?_, ?_⟩
  · exact (contDiff_pi.mp (contDiff_pi.mp (hG.comp hinput) a) b).mul (hf b)
  · intro q
    have he' : G (input (Bg.ambientConfig q)) =
        (D i).kernel X i (X.pinHistory q j.castSucc) (X.pinHistory q j.succ) := he _ _
    simp only [f', he', hf', Matrix.mulVec, dotProduct]

/-- Apply one smooth history kernel to a future array. -/
noncomputable def FutureArray.liftStep {i : ℕ} (F : FutureArray X n J (i+1))
    (D : ℕ → LiftStepData n L) (hi : i < J)
    (hs : LiftSmoothKernel ((D i).kernel X i)) : FutureArray X n J i :=
  ⟨fun q => (D i).kernel X i (q (⟨i,hi⟩ : Fin J).castSucc)
    (q (⟨i,hi⟩ : Fin J).succ) *ᵥ F.coeff q, step_future F D hi hs, step_smooth F D hi hs⟩

noncomputable def FutureArray.defect {k i : ℕ} (F : FutureArray X n J k)
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (hk : k ≤ J)
    (hi : i < k) (hs : LiftSmoothKernel ((D i).kernel X i)) : FutureArray X n J i :=
  (F.copy g hi.le).sub ((F.copy g (show i+1 ≤ k by omega)).liftStep D (hi.trans_le hk) hs)

theorem FutureArray.defect_eq {k i : ℕ} (F : FutureArray X n J k)
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (hk : k ≤ J)
    (hi : i < k) (hs : LiftSmoothKernel ((D i).kernel X i)) (q : X.LocHistory J n) :
    (F.defect D g hk hi hs).coeff q = copyDefect D g k (fun a q => F.coeff q a) i q := by
  unfold FutureArray.defect FutureArray.sub FutureArray.copy FutureArray.liftStep copyDefect
  rw [TorusChain.liftHistoryStep, dite_eq_left (hi.trans_le hk)]

end SigmaModel.CostFixedRotation


