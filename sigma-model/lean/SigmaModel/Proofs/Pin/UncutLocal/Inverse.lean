module

public import SigmaModel.Proofs.Pin.UncutLocal.ColumnLocal
public import SigmaModel.Proofs.Pin.UncutLocal.VectorLocal
public import SigmaModel.Proofs.Pin.UncutLocal.ClippedJets
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! The local pin vector inverse and its sitewise pushforward, L4485 and L4517–L4522.
The chart parameters are compared directly in ambient parent coordinates. -/

public section

namespace SigmaModel.PinUncutLocal

open LiftRange LiftUncut Bg
open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

theorem source_jets (V : Config (Coarse D) n) (S : PinSource (Coarse D) n)
    (hs : 0 < Real.log D.strength)
    (h : ∀ i, ContDiff ℝ (⊤ : ENat) (fun z => D.pinChartSource V S z i)) :
    ∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i) := by
  classical
  intro i
  apply read_polynomialJets_of_smooth D.chart V hs _ (h i)
  intro z z' he
  unfold LiftStepData.pinChartSource
  rw [he]

private noncomputable def comparison (h : LocalData D) (Y : Coarse D) (cap : ℝ)
    (V V' : Config (Coarse D) n) (hV : Set.EqOn V V' (parentBall D Y (cap + inverseRadius D))) :
    InversePatch (coordRadius D.chart (blockRadius D Y)) (inverseRadius D) cap where
  P := cov D V
  Q := cov D V'
  m := mean D V
  m' := mean D V'
  W := D.chart.perturbation V
  W' := D.chart.perturbation V'
  pos := h.pos V
  pos' := h.pos V'
  jets := h.Wjets V
  jets' := h.Wjets V'
  nonneg := inverseRadius_nonneg D
  range := by
    intro i j hij
    have hh : 2 * (⌈Real.log D.strength ^ 2⌉₊ : ℝ) * baseRadius D <
        |coordRadius D.chart (blockRadius D Y) i -
          coordRadius D.chart (blockRadius D Y) j| := by
      unfold inverseRadius at hij
      linarith [le_abs_self (coordRadius D.chart (blockRadius D Y) i -
        coordRadius D.chart (blockRadius D Y) j), AuxGeometry.radius_nonneg (D := D)]
    exact ⟨(h.stencil Y).matrix.covariance_range _ D.upper V i j hh,
      (h.stencil Y).matrix.covariance_range _ D.upper V' i j hh⟩
  cov_eq := by
    intro i j hi _
    exact (h.stencil Y).matrix.covariance_row_eq _ D.upper i j
      (fun Z hZ => hV (by
        change blockRadius D Y Z ≤ cap + inverseRadius D
        unfold inverseRadius
        linarith))
  mean_eq := by
    intro i hi
    exact (h.stencil Y).matrix.mean_eq _ D.upper i
      (fun Z hZ => hV (by
        change blockRadius D Y Z ≤ cap + inverseRadius D
        unfold inverseRadius
        linarith))
  score_eq := by
    intro i hi z z' hz
    let H : ScoreContext D.chart (blockRadius D Y) (baseRadius D) i V V' z z' :=
      ⟨h.stencil Y, fun Z hZ => hV (by
        change blockRadius D Y Z ≤ cap + inverseRadius D
        linarith [base_le_inverseRadius D, inverseRadius_nonneg D]),
        fun j hj => hz (by
          change coordRadius D.chart (blockRadius D Y) j ≤
            coordRadius D.chart (blockRadius D Y) i + baseRadius D at hj
          change coordRadius D.chart (blockRadius D Y) j ≤
            coordRadius D.chart (blockRadius D Y) i + inverseRadius D
          linarith [base_le_inverseRadius D])⟩
    exact H.score_eq ((h.Wjets V).1.differentiable (by simp))
      ((h.Wjets V').1.differentiable (by simp))

theorem chartInverse_local (h : LocalData D) {S : PinSource (Coarse D) n} {r cap : ℝ}
    (hS : SourcePatch D S r) (J : ℕ)
    (hcap : r + (2 * (J : ℝ) + 1) * inverseRadius D ≤ cap)
    (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (hf : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i))
    (hg : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V' S z i))
    (hq : Set.EqOn q q' (fineBall D (sourceAnchor S) cap))
    (hV : Set.EqOn V V' (parentBall D (sourceAnchor S) (cap + inverseRadius D)))
    (i j : Coord D) :
    D.pinChartInverse J V S (D.chart.coordinates q V) i j =
      D.pinChartInverse J V' S (D.chart.coordinates q' V') i j ∧
    (cap < coordRadius D.chart (blockRadius D (sourceAnchor S)) i ∨
      cap < coordRadius D.chart (blockRadius D (sourceAnchor S)) j →
      D.pinChartInverse J V S (D.chart.coordinates q V) i j = 0) := by
  classical
  let ρ := coordRadius D.chart (blockRadius D (sourceAnchor S))
  let H := comparison h (sourceAnchor S) cap V V' hV
  have hcap' : r ≤ cap := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (J : ℝ) + 1) (inverseRadius_nonneg D)]
  have hV' : Set.EqOn V V' (parentBall D (sourceAnchor S) r) := by
    intro Y hY
    apply hV
    change blockRadius D (sourceAnchor S) Y ≤ r at hY
    change blockRadius D (sourceAnchor S) Y ≤ cap + inverseRadius D
    linarith [inverseRadius_nonneg D]
  have hfield : VectorPair ρ r (D.pinChartSource V S) (D.pinChartSource V' S) :=
    ⟨hf, hg, fun z i hi => ⟨chartSource_support hS V z i hi,
      chartSource_support hS V' z i hi⟩, fun z z' hz => chartSource_agree hS V V' z z' hV' hz⟩
  have hz : Set.EqOn (D.chart.coordinates q V) (D.chart.coordinates q' V') {i | ρ i ≤ cap} := by
    intro k hk
    apply coordinates_eq D.chart k (hq hk)
    apply hV
    change ρ k ≤ cap at hk
    change ρ k ≤ cap + inverseRadius D
    linarith [inverseRadius_nonneg D]
  exact H.vector_inverse_agree hfield J hcap _ _ hz i j

private theorem pushColumn_zero (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (x : LiftLabel (Fine D) n) (i : Coord D) (hi : x.1 ≠ i.1) :
    liftPlaneCoord x.2 (spinGenerator (q x.1)
      (fderiv ℝ (fun w => D.chart.openRead V w x.1) (D.chart.coordinates q V)
        (Pi.single i 1))) = 0 := by
  classical
  have hz (j : Fin n) : (Pi.single i (1 : ℝ) : Coord D → ℝ) (x.1,j) = 0 :=
    by
      simp only [Pi.single_apply, ite_eq_right (show (x.1,j) ≠ i from
        fun he => hi (congrArg Prod.fst he))]
  rw [openRead_fderiv_eq D.chart x.1 (V := V) (V' := V)
    (z := D.chart.coordinates q V) (z' := D.chart.coordinates q V)
    (w' := 0) rfl (fun _ => rfl) hz, map_zero]
  simp [spinGenerator, liftPlaneCoord, Bg.spinMatrix]

private theorem pushColumn_agree (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (x : LiftLabel (Fine D) n) (i : Coord D)
    (hq : q x.1 = q' x.1) (hV : V (D.chart.parent x.1) = V' (D.chart.parent x.1)) :
    liftPlaneCoord x.2 (spinGenerator (q x.1)
      (fderiv ℝ (fun w => D.chart.openRead V w x.1) (D.chart.coordinates q V)
        (Pi.single i 1))) =
    liftPlaneCoord x.2 (spinGenerator (q' x.1)
      (fderiv ℝ (fun w => D.chart.openRead V' w x.1) (D.chart.coordinates q' V')
        (Pi.single i 1))) := by
  rw [openRead_fderiv_eq D.chart x.1 hV (fun j => coordinates_eq D.chart (x.1,j) hq hV)
    (fun _ => rfl), hq]

private theorem tensor_zero_of_inverse_support (J : ℕ) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) (S : PinSource (Coarse D) n) (x y : LiftLabel (Fine D) n)
    (h : ∀ i j, i.1 = x.1 → j.1 = y.1 →
      D.pinChartInverse J V S (D.chart.coordinates q V) i j = 0) :
    D.pinUncutTensor J q V S x y = 0 := by
  classical
  unfold LiftStepData.pinUncutTensor
  simp only [CostLiftTwo.tensor_entry, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : i.1 = x.1
  · by_cases hj : j.1 = y.1
    · rw [h i j hi hj, mul_zero]
    · rw [pushColumn_zero q V y j (Ne.symm hj), mul_zero, zero_mul]
  · rw [pushColumn_zero q V x i (Ne.symm hi), zero_mul, zero_mul]

theorem tensor_range (h : LocalData D) {S : PinSource (Coarse D) n} {r cap : ℝ}
    (hS : SourcePatch D S r) (J : ℕ)
    (hcap : r + (2 * (J : ℝ) + 1) * inverseRadius D ≤ cap)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hf : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i))
    (x y : LiftLabel (Fine D) n)
    (hxy : cap < blockRadius D (sourceAnchor S) (D.chart.parent x.1) ∨
      cap < blockRadius D (sourceAnchor S) (D.chart.parent y.1)) :
    D.pinUncutTensor J q V S x y = 0 := by
  apply tensor_zero_of_inverse_support J q V S x y
  intro i j hi hj
  exact (chartInverse_local h hS J hcap q q V V hf hf
    (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) i j).2 (by simpa only [coordRadius, hi, hj] using hxy)

theorem tensor_agree (h : LocalData D) {S : PinSource (Coarse D) n} {r cap : ℝ}
    (hS : SourcePatch D S r) (J : ℕ)
    (hcap : r + (2 * (J : ℝ) + 1) * inverseRadius D ≤ cap)
    (q q' : Config (Fine D) n) (V V' : Config (Coarse D) n)
    (hf : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i))
    (hg : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V' S z i))
    (hq : Set.EqOn q q' (fineBall D (sourceAnchor S) cap))
    (hV : Set.EqOn V V' (parentBall D (sourceAnchor S) (cap + inverseRadius D)))
    (x y : LiftLabel (Fine D) n) :
    D.pinUncutTensor J q V S x y = D.pinUncutTensor J q' V' S x y := by
  classical
  by_cases hxy : cap < blockRadius D (sourceAnchor S) (D.chart.parent x.1) ∨
      cap < blockRadius D (sourceAnchor S) (D.chart.parent y.1)
  · rw [tensor_range h hS J hcap q V hf x y hxy,
      tensor_range h hS J hcap q' V' hg x y hxy]
  · push Not at hxy
    have he (x : LiftLabel (Fine D) n) (hx : x.1 ∈ fineBall D (sourceAnchor S) cap) :
        V (D.chart.parent x.1) = V' (D.chart.parent x.1) := by
      apply hV
      change blockRadius D (sourceAnchor S) (D.chart.parent x.1) ≤ cap at hx
      change blockRadius D (sourceAnchor S) (D.chart.parent x.1) ≤ cap + inverseRadius D
      linarith [inverseRadius_nonneg D]
    unfold LiftStepData.pinUncutTensor
    simp only [CostLiftTwo.tensor_entry, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pushColumn_agree q q' V V' x i (hq hxy.1) (he x hxy.1),
      pushColumn_agree q q' V V' y j (hq hxy.2) (he y hxy.2),
      (chartInverse_local h hS J hcap q q' V V' hf hg hq hV i j).1]

private theorem inverse_zero (P : Matrix (Coord D) (Coord D) ℝ)
    (m : Coord D → ℝ) (W : (Coord D → ℝ) → ℝ) (J : ℕ) (z : Coord D → ℝ) (i j : Coord D) :
    liftInverseVector P m W 0 J z i j = 0 := by
  classical
  have hg (z : Coord D → ℝ) (i j : Coord D) : gaussianG1 P m 0 z i j = 0 := by
    simp [gaussianG1, wedgeCoeffs]
  have hstep : liftInverseVectorStep P m W 0 = 0 := by
    funext z j
    simp [liftInverseVectorStep, hg]
  have hiter (k : ℕ) : ((liftInverseVectorStep P m W)^[k]) 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep]
  simp [liftInverseVector, hiter, hg]

theorem tensor_zero_of_source (S : PinSource (Coarse D) n)
    (h : ∀ q V, pinSource D.uncut q V S = 0) (J : ℕ)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) (x y : LiftLabel (Fine D) n) :
    D.pinUncutTensor J q V S x y = 0 := by
  apply tensor_zero_of_inverse_support J q V S x y
  intro i j _ _
  have he : D.pinChartSource V S = 0 := by
    funext z i
    simp [LiftStepData.pinChartSource, h, liftGenerator, Bg.spinProj]
  unfold LiftStepData.pinChartInverse
  dsimp only
  rw [he]
  exact inverse_zero _ _ _ _ _ _ _

end SigmaModel.PinUncutLocal



