module

public import SigmaModel.Statements.FieldLimit.LiftLocal
public import SigmaModel.Proofs.Point.Return.ErrorColumns
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Coefficients
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Moments

/-! FieldScoreTransport (L8051–L8055). The smooth lift permits expanding the
stopped defect in its columns. Bounded rotation amplitudes and Minkowski's
inequality sum the column moments first over the labels, then over levels. -/

public section

namespace SigmaModel

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace FieldScoreTransport

private theorem score_sum_moment {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : J → Ω → ℝ) (f : I → J → Ω → ℝ) (A : J → ℝ) (C : I → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hC : ∀ i, 0 ≤ C i)
    (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    (hb : ∀ j q, |a j q| ≤ A j)
    (hf : ∀ i j, MemLp (f i j) p μ ∧ eLpNorm (f i j) p μ ≤ ENNReal.ofReal (C i)) :
    MemLp (fun q => ∑ i, ∑ j, a j q * f i j q) p μ ∧
      eLpNorm (fun q => ∑ i, ∑ j, a j q * f i j q) p μ ≤
        ENNReal.ofReal ((∑ j, A j) * ∑ i, C i) := by
  let F (i : I) (q : Ω) := ∑ j, a j q * f i j q
  have hF (i : I) : MemLp (F i) p μ ∧
      eLpNorm (F i) p μ ≤ ENNReal.ofReal ((∑ j, A j) * C i) := by
    rw [Finset.sum_mul]
    exact Tools.bounded_coefficient_sum_moment hp Finset.univ a (f i) A (fun _ => C i)
      (fun j _ => hA j) (fun _ _ => hC i) (fun j _ => ha j)
      (fun j _ => ae_of_all μ (hb j)) (fun j _ => hf i j)
  have hsum := Tools.bounded_coefficient_sum_moment hp Finset.univ
    (fun (_ : I) (_ : Ω) => (1 : ℝ)) F (fun _ => 1) (fun i => (∑ j, A j) * C i)
    (fun _ _ => zero_le_one)
    (fun i _ => mul_nonneg (Finset.sum_nonneg fun j _ => hA j) (hC i))
    (fun _ _ => aestronglyMeasurable_const)
    (fun _ _ => ae_of_all μ fun _ => by simp) (fun i _ => hF i)
  simpa only [F, one_smul, one_mul, ← Finset.mul_sum] using hsum

open Classical in
private theorem transport_moment {n L k : ℕ} [NeZero L] (X : TorusChain)
    (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (ν : Measure (X.LocHistory k n)) (D : ℕ → LiftStepData n L)
    (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (hcol : ∀ (i : Fin k) (α : LiftLabel (X.Grp k) n),
      let v := fun q : X.LocHistory k n =>
        X.pointLiftedArray D q (i.val + 1) k (by omega) (Pi.single α 1)
      let e := X.liftHistoryError D g b β i v
      MemLp e (ENNReal.ofReal p) ν ∧
        eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * (B i)⁻¹ ^ 4))
    (o : Lattice) (w : Lattice →₀ ℝ) (u : Amb n) (hu : ‖u‖ ≤ 1) :
    let A := X.fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
    let e := X.pointLiftErrors g b β D k le_rfl A
    MemLp e (ENNReal.ofReal p) ν ∧
      eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal
        (2 * (n : ℝ)^2 * C * (∑ z ∈ w.support, |w z|) * ∑ i : Fin k, (B i)⁻¹ ^ 4) := by
  classical
  intro A e
  let c (i : Fin k) := C * (B i)⁻¹ ^ 4
  let m (a : LiftLabel (X.Grp k) n) := 2 * |X.fieldCoarseWeight k o w a.1|
  let f (i : Fin k) (a : LiftLabel (X.Grp k) n) (q : X.LocHistory k n) :=
    X.liftHistoryError D g b β i
      (fun z => X.pointLiftedArray D z (i.val + 1) k (by omega) (Pi.single a 1)) q
  have he : e = fun q => ∑ i : Fin k, ∑ a, A q a * f i a q :=
    funext (PointReturn.errors_columns D g b β le_rfl A hs)
  have ha (a : LiftLabel (X.Grp k) n) :
      AEStronglyMeasurable (fun q => A q a) ν :=
    ((measurable_pi_apply a).comp
      (X.fieldRotation_measurable (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u)).aestronglyMeasurable
  have hb (a : LiftLabel (X.Grp k) n) (q : X.LocHistory k n) : |A q a| ≤ m a :=
    X.fieldRotation_abs_le ⟨k, Nat.lt_succ_self k⟩ o w u hu q a
  have hc (i : Fin k) : 0 ≤ c i := by dsimp [c]; positivity
  have hm (a : LiftLabel (X.Grp k) n) : 0 ≤ m a := by dsimp [m]; positivity
  obtain ⟨hmem, hnorm⟩ := FieldScoreTransport.score_sum_moment
    (μ := ν) (ENNReal.one_le_ofReal.mpr hp)
    (fun a q => A q a) f m c hm hc ha hb hcol
  rw [he]
  refine ⟨hmem, hnorm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hmass : (∑ a, m a) ≤ 2 * (n : ℝ)^2 * ∑ z ∈ w.support, |w z| :=
    X.fieldRotation_label_budget n k o w
  calc
    _ ≤ (2 * (n : ℝ)^2 * ∑ z ∈ w.support, |w z|) * ∑ i, c i :=
      mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg fun i _ => hc i)
    _ = _ := by simp only [c, ← Finset.mul_sum]; ring

end FieldScoreTransport

private theorem single_eq_classical {I : Type*} (d : DecidableEq I) (i : I) (v : ℝ) :
    @Pi.single I (fun _ => ℝ) _ d i v =
      @Pi.single I (fun _ => ℝ) _ (Classical.decEq I) i v := by
  rw [Subsingleton.elim d (Classical.decEq I)]

theorem FieldScoreTransport.proof : FieldScoreTransport.Stmt := by
  unfold FieldScoreTransport.Stmt
  intro n L R k _ _ hn hR T _ hT g b B β p C hβ hp hC hB X ν D hs hcol o w u hu
  clear_value ν
  have hp' : 1 ≤ p := (by norm_num : (1 : ℝ) ≤ 2).trans hp.le
  apply FieldScoreTransport.transport_moment (n := n) (L := L) (k := k)
    X g b B β p C hp' hC ν D hs ?_ o w u hu
  intro i α
  simpa only [single_eq_classical] using hcol i α

end

end SigmaModel
