module

public import SigmaModel.Proofs.Cost.TraceLow.Conditional
public import SigmaModel.Proofs.Cost.TraceLow.Fields
public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.Model.Literal.SquareGeometry

/-! The trace of a supported rotation and subdivision over cells, L5115–L5118. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

/-- Rotation with support restricted to a specified set of sites. -/
@[expose] noncomputable def rotationOn {n R : ℕ} (S : Finset (Site R R))
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) :
    Idx (Site R R) n 1 → ℝ :=
  rotArr (fun x => if x ∈ S then 1 else 0) (fun _ => A) η

theorem rotationOn_continuous {n R : ℕ} (S : Finset (Site R R))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (rotationOn S A) := by
  apply continuous_pi
  intro I
  change Continuous fun q : Config (Site R R) n =>
    (if (I 0).1 ∈ S then 1 else 0) * (Matrix.toEuclideanLin A (q (I 0).1 : Amb n)) (I 0).2
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (I 0).2).comp
    (A.toEuclideanLin.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp (continuous_apply _))))

/-- Unnormalized trace of the supported array in the parent volume. -/
@[expose] noncomputable def tracePart {n R : ℕ} (β h : ℝ) (Q S : Finset (Site R R))
    (η : Config (Site R R) n) : ℝ :=
  ∑ q ∈ planes n, ‖boxPair β h Q (rotationOn S (planeGen q.1 q.2)) η‖ ^ 2

theorem tracePart_nonneg {n R : ℕ} (β h : ℝ) (Q S : Finset (Site R R))
    (η : Config (Site R R) n) : 0 ≤ tracePart β h Q S η :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tracePart_measurable {n R : ℕ} (hn : 0 < n) (β h : ℝ)
    (Q S : Finset (Site R R)) :
    Measurable (tracePart (n := n) β h Q S) :=
  Finset.measurable_sum _ fun q _ => ((boxPair_measurable hn β h Q
    (rotationOn S (planeGen q.1 q.2)) (rotationOn_continuous _ _).measurable).1).pow_const 2

private theorem plane_skew {n : ℕ} (q : Fin n × Fin n) :
    (planeGen q.1 q.2).transpose = -planeGen q.1 q.2 := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem tracePart_full (boxCost : BoxCost.Stmt) {n R ℓ : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hℓ : 0 < ℓ) (hR : ℓ ≤ R) {β h : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (a : Site R R) (η : Config (Site R R) n) :
    tracePart β h (square a ℓ) (square a ℓ) η =
      (ℓ : ℝ) ^ 2 * ((n : ℝ) - 1) * traceRatio β h a ℓ η := by
  let Q := square a ℓ
  have hc : Q.card = ℓ ^ 2 := (SquareGeometry.proof R ℓ a hR).1
  have hQ : Q.Nonempty := Finset.card_pos.mp (hc ▸ pow_pos hℓ _)
  have he (q : Fin n × Fin n) :
      boxArr Q (rotationOn Q (planeGen q.1 q.2)) η =
        boxArr Q (rotArr (fun _ => 1) fun _ => planeGen q.1 q.2) η := by
    funext v I
    simp [boxArr, rotationOn, rotArr, oneArr, (I 0).1.property]
  unfold tracePart
  have hsum :
      ∑ q ∈ planes n, ‖boxPair β h Q (rotationOn Q (planeGen q.1 q.2)) η‖ ^ 2 =
        (Q.card : ℝ) * traceCost (condLaw β Q η) (β / h ^ 2) := by
    rw [traceCost, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [boxPair, boxCls, he]
    exact (boxCost n R R (by omega) β h hβ hh Q hQ η _ (plane_skew q)).2.1.symm
  change _ = _
  rw [hsum, hc, Nat.cast_pow, traceRatio]
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  dsimp only [Q]
  field_simp

/-- Subdivision of a supported rotation over disjoint microscopic cells (L5115–L5118). -/
theorem tracePart_subdivision (costSub : CostSub.Stmt) {n R v : ℕ} [NeZero R]
    (hn : 3 ≤ n) (hv : 0 < v) (hR : v ≤ R)
    {β h r : ℝ} (hβ : 0 < β) (hr : 0 < r) (hh : r ≤ h)
    (Q S : Finset (Site R R)) (I : Type) [Fintype I] (c : I → Site R R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (square (c i) v) (square (c j) v))
    (hsub : ∀ i, square (c i) v ⊆ Q ∧ square (c i) v ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ square (c i) v)
    (η : Config (Site R R) n) :
    tracePart β h Q S η ≤
      (v : ℝ) ^ 2 * ((n : ℝ) - 1) *
        ∫ q, ∑ i : I, traceRatio β r (c i) v (glue Q q η) ∂condLaw β Q η := by
  classical
  let E := fun i => square (c i) v
  let ν := condLaw β Q η
  let K (i : I) (p : Fin n × Fin n) (q : Config Q n) :=
    rotCost (condLaw β (E i) (glue Q q η)) (β / r ^ 2) (planeGen p.1 p.2)
  have hEc (i : I) : ((E i).card : ℝ) = (v : ℝ) ^ 2 := by
    rw [(SquareGeometry.proof R v (c i) hR).1, Nat.cast_pow]
  have hEn (i : I) : (E i).Nonempty := Finset.card_pos.mp
    (by rw [(SquareGeometry.proof R v (c i) hR).1]; positivity)
  have hc (p : Fin n × Fin n) :
      (∀ i, Integrable (K i p) ν) ∧
        ‖boxPair β h Q (rotationOn S (planeGen p.1 p.2)) η‖ ^ 2 ≤
          ∑ i, (v : ℝ) ^ 2 * ∫ q, K i p q ∂ν := by
    have h := costSub n R R (by omega) β h hβ (hr.trans_le hh) Q η I E hdisj
      (fun i => ⟨(hsub i).1, hEn i⟩) (fun _ => r) (fun _ => 1)
      (fun _ => ⟨hr, hh⟩) (fun x => if x ∈ S then 1 else 0)
      (fun i x hx => ite_eq_left ((hsub i).2 hx))
      (fun x hx => ite_eq_right fun hS => (hcover x hS).elim fun i hi => hx i hi)
      (planeGen p.1 p.2) (plane_skew p)
    refine ⟨h.1, ?_⟩
    unfold rotationOn
    simpa only [K, ν, hEc, one_pow, one_mul] using h.2
  have hInt (i : I) : Integrable (fun q => ∑ p ∈ planes n, K i p q) ν :=
    integrable_finsetSum _ fun p _ => (hc p).1 i
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    _ ≤ ∑ p ∈ planes n, ∑ i, (v : ℝ) ^ 2 * ∫ q, K i p q ∂ν :=
      Finset.sum_le_sum fun p _ => (hc p).2
    _ = ∑ i, (v : ℝ) ^ 2 * ∫ q, ∑ p ∈ planes n, K i p q ∂ν := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ fun p _ => (hc p).1 i, Finset.mul_sum]
    _ = _ := by
      have he (i : I) (q : Config Q n) : (∑ p ∈ planes n, K i p q) =
          ((n : ℝ) - 1) * traceRatio β r (c i) v (glue Q q η) := by
        simp only [traceRatio, traceCost, K, E]
        field_simp
      simp_rw [he, integral_const_mul]
      rw [integral_finsetSum]
      · dsimp only [ν]
        rw [Finset.mul_sum]
        simp_rw [mul_assoc]
      · intro i _
        exact (hInt i).div_const _

/-- Subdivision followed by conditional Jensen bounds the trace of a union of cells
by its number of sites times the common child moment (L5117). -/
theorem tracePart_moment (costSub : CostSub.Stmt) (bounds : TraceRatioBounds.Stmt)
    {n R v : ℕ} [NeZero R] (hn : 3 ≤ n) (hv : 0 < v) (hR : v ≤ R)
    {β h r p A : ℝ} (hβ : 0 < β) (hr : 0 < r) (hh : r ≤ h)
    (hp : 1 ≤ p) (hA : 0 ≤ A)
    (Q S : Finset (Site R R)) (I : Type) [Fintype I] (c : I → Site R R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (square (c i) v) (square (c j) v))
    (hsub : ∀ i, square (c i) v ⊆ Q ∧ square (c i) v ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ square (c i) v)
    (hcard : S.card = Fintype.card I * v ^ 2)
    (hmom : ∀ i, eLpNorm (traceRatio (n := n) β r (c i) v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal A) :
    eLpNorm (tracePart (n := n) β h Q S) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (((n : ℝ) - 1) * S.card * A) := by
  let μ := torusLaw β R R n
  let f (η : Config (Site R R) n) := ∑ i, traceRatio β r (c i) v η
  have hbound (i : I) := (bounds n R R (by omega) β hβ (c i) v hv).1 r hr
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => (hbound i).1
  have hf0 (η : Config (Site R R) n) : 0 ≤ f η :=
    Finset.sum_nonneg fun i _ => ((hbound i).2.1 η).1
  have hfB : ∃ C, ∀ η, ‖f η‖ ≤ C := by
    refine ⟨Fintype.card I, fun η => ?_⟩
    rw [Real.norm_of_nonneg (hf0 η)]
    calc
      f η ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => ((hbound i).2.1 η).2
      _ = _ := by simp
  let F (η : Config (Site R R) n) := ∫ q, f (glue Q q η) ∂condLaw β Q η
  have hcond := conditional_moment (by omega : 0 < n) β Q p hp f hf hfB
  have hnorm : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * A) := by
    refine hcond.2.trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      finite_moment (μ := μ) (ENNReal.one_le_ofReal.mpr hp) Finset.univ
        (fun i => traceRatio β r (c i) v) (fun _ => A) (fun _ _ => hA) (fun i _ => hmom i)
  have hd : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let d := (v : ℝ) ^ 2 * ((n : ℝ) - 1)
  have hd0 : 0 ≤ d := mul_nonneg (sq_nonneg _) hd
  have hdom (η : Config (Site R R) n) : ‖tracePart β h Q S η‖ ≤ ‖d * F η‖ := by
    rw [Real.norm_of_nonneg (tracePart_nonneg β h Q S η)]
    exact (tracePart_subdivision costSub hn hv hR hβ hr hh Q S I c hdisj hsub hcover η).trans
      (le_abs_self _)
  refine (eLpNorm_mono (tracePart_measurable (by omega) β h Q S).aestronglyMeasurable hdom).trans ?_
  refine (scaled_moment hd0 hnorm).trans (le_of_eq ?_)
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  congr 1
  dsimp only [d]
  ring

end SigmaModel.CostTraceLow
