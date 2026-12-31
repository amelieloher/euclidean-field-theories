module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Cost.LiftOne.Geometry
public import SigmaModel.Proofs.Cost.LiftOne.Algebra
public import SigmaModel.Proofs.Tools.History.SmoothKernel

/-! # The microscopic lifted field in the return identity (L7561–L7564, L7582–L7587). -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointReturn

open FormCalc CostLiftOne

variable {n L J i : ℕ} [NeZero L] {X : TorusChain}

/-- Identify the depth-indexed product used in Point with the absolute-level product. -/
theorem liftedArray_eq (D : ℕ → LiftStepData n L) (q : X.LocHistory J n)
    {h : ℕ} (hh : h ≤ i) (A : LiftLabel (X.Grp i) n → ℝ) :
    X.pointLiftedArray D q h i hh A = X.pinProduct D h i q *ᵥ A := by
  obtain ⟨m, rfl⟩ : ∃ m, i = h+m := ⟨i-h, by omega⟩
  rw [pinProduct_depth]
  unfold TorusChain.pointLiftedArray
  have aux (k : ℕ) (e : m = k) :
      X.liftHistoryProduct D h k q *ᵥ
        cast (congrArg (fun z => LiftLabel (X.Grp z) n → ℝ)
          (congrArg (h+·) e)) A = X.liftHistoryProduct D h m q *ᵥ A := by
    subst k
    rfl
  exact aux _ (by omega)

/-- A change from absolute to depth-indexed rotation labels is just transport along zero-add. -/
@[expose] def inputArray (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ) :
    X.LocHistory J n → LiftLabel (X.Grp (0+i)) n → ℝ :=
  fun q a => A q (cast (congrArg (fun k => LiftLabel (X.Grp k) n) (Nat.zero_add i)) a)

theorem inputArray_future (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (hA : X.IsLocFuture i A) : X.IsLocFuture i (inputArray A) := by
  refine ⟨Measurable.of_eval fun a => (measurable_pi_apply _).comp hA.1, ?_⟩
  intro h h' he
  unfold inputArray
  rw [hA.2 he]

theorem inputArray_norm (A : X.LocHistory J n → LiftLabel (X.Grp i) n → ℝ)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) :
    Bg.MixedNorm.squareNorm μ p (fun a h => inputArray A h a) =
      Bg.MixedNorm.squareNorm μ p (fun a h => A h a) := by
  unfold Bg.MixedNorm.squareNorm
  congr 1
  let e : LiftLabel (X.Grp (0+i)) n ≃ LiftLabel (X.Grp i) n :=
    Equiv.cast (congrArg (fun k => LiftLabel (X.Grp k) n) (Nat.zero_add i))
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The actual lifted field used in the weak identity is the array of the projected estimate. -/
theorem field_eq {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (A : (rectChain t t).LocHistory J n → LiftLabel ((rectChain t t).Grp i) n → ℝ) :
    let X := rectChain t t
    (fun q => oneArr fun x k =>
      X.pointLifted g b (fun h => X.pointLiftedArray D h 0 i (Nat.zero_le _)) A q x k) =
    fun η I => X.liftHat g b
      (fun h => costOneAction (X.liftHistoryProduct D 0 i h) (inputArray A h) (h 0) I) η := by
  intro X
  funext q I
  unfold oneArr TorusChain.pointLifted costOneAction
  simp only [oneArr]
  congr 1
  funext h
  have he : X.pointLiftedArray D h 0 i (Nat.zero_le _) (A h) =
      X.liftHistoryProduct D 0 i h *ᵥ inputArray A h := by
    unfold TorusChain.pointLiftedArray
    simp only [Nat.sub_zero]
    congr 1
    funext a
    have aux (j k : ℕ) (e : j = k) (A : LiftLabel (X.Grp j) n → ℝ)
        (z : LiftLabel (X.Grp k) n) :
        cast (congrArg (fun l => LiftLabel (X.Grp l) n → ℝ) e) A z =
          A (cast (congrArg (fun l => LiftLabel (X.Grp l) n) e.symm) z) := by
      subst k
      rfl
    exact aux _ _ (Nat.zero_add i).symm _ _
  rw [he]

theorem field_measurable_memLp {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (A : (rectChain t t).LocHistory J n → LiftLabel ((rectChain t t).Grp i) n → ℝ)
    (U : Config (Site (t 0) (t 0)) n → Idx (Site (t 0) (t 0)) n 1 → ℝ)
    (hU : U = fun η I => (rectChain t t).liftHat g b
      (fun h => costOneAction ((rectChain t t).liftHistoryProduct D 0 i h)
        (inputArray A h) (h 0) I) η)
    (hm : Measurable U) (hL : MemLp U 2 (torusLaw β (t 0) (t 0) n)) :
    let X := rectChain t t
    let V := X.pointLifted g b (fun h => X.pointLiftedArray D h 0 i (Nat.zero_le _)) A
    Measurable V ∧ MemLp V 2 (torusLaw β (t 0) (t 0) n) := by
  intro X V
  have he : ∀ q x k, V q x k = U q (fun _ => (x,k)) := by
    intro q x k
    rw [hU, ← field_eq]
    rfl
  refine ⟨Measurable.of_eval fun x => (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun k => ?_), MemLp.of_eval fun x => MemLp.of_eval_piLp fun k => ?_⟩
  · change Measurable (fun q => V q x k)
    simp_rw [he]
    exact (measurable_pi_apply (fun _ : Fin 1 => (x,k))).comp hm
  · change MemLp (fun q => V q x k) 2 _
    simp_rw [he]
    exact (memLp_pi_iff.mp hL) (fun _ => (x,k))

/-- The field is identically zero off the comparison square if every descendant of every
active source label lies in the eroded square and the full lift range is at most the collar. -/
theorem field_support {t : ℕ → ℕ} [∀ k, NeZero (t k)] {φ : ℝ → ℝ}
    (D : ℕ → LiftStepData n L) (b : ℕ → ℝ)
    (hi : i ≤ J) (hL : 0 < L) (hc : (rectChain t t).IsCompatible
      (fun _ => ordinaryGrid φ L) J)
    (A : (rectChain t t).LocHistory J n → LiftLabel ((rectChain t t).Grp i) n → ℝ)
    (R : ℕ → ℝ)
    (hker : ∀ k < i, ∀ (q : (rectChain t t).LocHistory J n) a b',
      (rectChain t t).liftHistoryStep D q k a b' ≠ 0 →
      (rectChain t t).liftParentDist (ordinaryGrid φ L) k a.1 b'.1 ≤ R k)
    (S w : ℕ)
    (hroom : ∑ k ∈ Finset.range i, (L : ℝ)^k * (L+R k) ≤ w)
    (hA : ∀ a q, A q a ≠ 0 → ∀ x : Site (t 0) (t 0),
      owner (φ := φ) (L := L) i x = a.1 →
      x ∈ square ((w : ZMod (t 0)), (w : ZMod (t 0))) (S-2*w)) :
    let X := rectChain t t
    let V := X.pointLifted (fun _ => ordinaryGrid φ L) b
      (fun h => X.pointLiftedArray D h 0 i (Nat.zero_le _)) A
    ∀ q x, x ∉ square (0 : Site (t 0) (t 0)) S → V q x = 0 := by
  intro X V q x hx
  have hh (h : X.LocHistory J n) (a : LiftLabel (X.Grp 0) n) (ha : a.1 = x) :
      X.pointLiftedArray D h 0 i (Nat.zero_le _) (A h) a = 0 := by
    by_contra hn
    rw [liftedArray_eq] at hn
    have hne : lifted D i (fun a q => A q a) 0 a h ≠ 0 := hn
    obtain ⟨c, y, hca, hy, hd⟩ := lifted_support D hi hL hc (fun a q => A q a) R hker
      0 (Nat.zero_le _) h a x (by rw [owner_zero, ha]) hne
    have hy' := hA c h hca y hy
    apply hx
    have hdx : (Periods.square (t 0) (t 0)).dist y x + (0:ℕ) ≤ w := by
      rw [ObsEnergy.dist_symm]
      rw [Nat.Ico_zero_eq_range] at hd
      simpa using hd.trans hroom
    have h := square_collar (0 : Site (t 0) (t 0)) x y (by simpa using hy') hdx
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.sub_zero] at h
    exact h
  apply PiLp.ext
  intro k
  change X.liftHat (fun _ => ordinaryGrid φ L) b
    (fun h => liftGenerator (X.pointLiftedArray D h 0 i (Nat.zero_le _) (A h)) x (h 0 x) k)
      q = 0
  unfold TorusChain.liftHat
  apply integral_eq_zero_of_ae
  filter_upwards [] with st
  have hz : liftGenerator (X.pointLiftedArray D (Fin.cases q st) 0 i
      (Nat.zero_le _) (A (Fin.cases q st))) x = 0 := by
    unfold liftGenerator
    exact Finset.sum_eq_zero fun τ _ => by
      rw [hh _ (x,τ) rfl]
      exact zero_smul ℝ (Bg.planeGenerator τ)
  rw [hz]
  rfl

end SigmaModel.PointReturn
