module

public import SigmaModel.Proofs.Step.Orders.Grading

/-! The reduced alphabet and parity of the formal exponent (L1958–L1960). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type}

private theorem sqrt_grade {F : Formal X X'} (h : SeriesGrade 0 F) :
    SeriesGrade 0 (formalSqrt F) := by
  unfold formalSqrt
  exact seriesGrade_sub (seriesGrade_sub (seriesGrade_sub seriesGrade_one
    (seriesGrade_smul h _)) (seriesGrade_smul (seriesGrade_pow h 2) _))
    (seriesGrade_smul (seriesGrade_pow h 3) _)

private theorem invSqrt_grade {F : Formal X X'} (h : SeriesGrade 0 F) :
    SeriesGrade 0 (formalInvSqrt F) := by
  unfold formalInvSqrt
  exact seriesGrade_add (seriesGrade_add (seriesGrade_add seriesGrade_one
    (seriesGrade_smul h _)) (seriesGrade_smul (seriesGrade_pow h 2) _))
    (seriesGrade_smul (seriesGrade_pow h 3) _)

private theorem halfLog_grade {F : Formal X X'} (h : SeriesGrade 0 F) :
    SeriesGrade 0 (formalHalfLog F) := by
  unfold formalHalfLog
  exact seriesGrade_add (seriesGrade_add (seriesGrade_smul h _)
    (seriesGrade_smul (seriesGrade_pow h 2) _))
    (seriesGrade_smul (seriesGrade_pow h 3) _)

private theorem outSpin_grade (Y : X') : VectorGrade 0 (outSpin (X := X) Y) := by
  unfold outSpin
  apply vectorGrade_add
  · apply vectorGrade_smul _ (vectorGrade_leg (a := .pole))
    apply sqrt_grade
    exact seriesGrade_congr (seriesGrade_mul (seriesGrade_pow seriesGrade_g 2)
      (seriesGrade_C (gramGrade_letter (.out Y) (.out Y)))) (by simp [legCount])
  · have h := vectorGrade_smul (X := X) seriesGrade_g (vectorGrade_leg (a := Leg.out Y))
    intro a
    exact seriesGrade_congr (h a) (by simp [legCount])

variable [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem ref_grade (x : X) : VectorGrade 0 (I.ref x) := outSpin_grade _

private theorem dual_grade (f : RowOf X') : VectorGrade 0 (I.dual f) :=
  vectorGrade_kernel _ outSpin_grade f

private theorem carry_grade (h : RowOf X ⊕ X') : VectorGrade 0 (I.carry h) :=
  vectorGrade_kernel _ (dual_grade I) h

private theorem physicalAt_grade (q : X → FormalVec X X') (d : X' → FormalVec X X')
    (hq : ∀ x, VectorGrade 0 (q x)) (hd : ∀ Y, VectorGrade 0 (d Y))
    (h : RowOf X ⊕ X') : VectorGrade 0 (I.physicalAt q d h) := by
  unfold FormalInput.physicalAt
  apply vectorGrade_sub _ (carry_grade I h)
  cases h with
  | inl r => exact vectorGrade_kernel _ hq r
  | inr Y => exact vectorGrade_sub (outSpin_grade Y) (hd Y)

private theorem offset_grade (h : RowOf X ⊕ X') : VectorGrade 0 (I.offset h) :=
  physicalAt_grade I _ _ (ref_grade I) outSpin_grade h

private theorem mean_series_grade (x : X) : VectorGrade 0 (I.mean x) := by
  unfold FormalInput.mean
  apply vectorGrade_neg
  apply vectorGrade_tang (ref_grade I x)
  apply vectorGrade_kernel
  intro y
  exact vectorGrade_tang (ref_grade I y) (vectorGrade_kernel _ (offset_grade I) y)

private theorem residual_grade (h : RowOf X ⊕ X') : VectorGrade 0 (I.residual h) :=
  vectorGrade_add (vectorGrade_kernel _ (mean_series_grade I) h) (offset_grade I h)

private theorem chart_grade (x : X) : VectorGrade 0 (I.chart x) := by
  unfold FormalInput.chart
  apply vectorGrade_add (mean_series_grade I x)
  have h := vectorGrade_smul seriesGrade_g
    (vectorGrade_tang (ref_grade I x) (vectorGrade_leg (a := Leg.noise x)))
  intro a
  exact seriesGrade_congr (h a) (by simp [legCount])

private theorem fineSpin_grade (x : X) : VectorGrade 0 (I.fineSpin x) := by
  unfold FormalInput.fineSpin
  exact vectorGrade_add (vectorGrade_smul
    (sqrt_grade (seriesGrade_dot (chart_grade I x) (chart_grade I x))) (ref_grade I x))
    (chart_grade I x)

private theorem blockMean_grade (Y : X') : VectorGrade 0 (I.blockMean Y) :=
  vectorGrade_kernel _ (fineSpin_grade I) Y

private theorem blockDir_grade (Y : X') : VectorGrade 0 (I.blockDir Y) := by
  unfold FormalInput.blockDir
  exact vectorGrade_smul (invSqrt_grade (seriesGrade_sub seriesGrade_one
    (seriesGrade_dot (blockMean_grade I Y) (blockMean_grade I Y)))) (blockMean_grade I Y)

private theorem physical_grade (h : RowOf X ⊕ X') : VectorGrade 0 (I.physical h) :=
  physicalAt_grade I _ _ (fineSpin_grade I) (blockDir_grade I) h

private theorem cross_grade (f : RowOf X') : SeriesGrade 0 (I.crossTerm f) := by
  unfold FormalInput.crossTerm
  apply seriesGrade_dot (e := 0) (dual_grade I f)
  apply vectorGrade_sub _ (dual_grade I f)
  apply vectorGrade_kernel
  intro h
  cases h with
  | inl r => exact vectorGrade_kernel _ (fineSpin_grade I) r
  | inr Y => exact vectorGrade_sub (outSpin_grade Y) (blockDir_grade I Y)

private theorem normal_grade (h : RowOf X' ⊕ X') : SeriesGrade 0 (I.normalTerm h) :=
  seriesGrade_smul (seriesGrade_dot (vectorGrade_kernel _ (dual_grade I) h)
    (vectorGrade_kernel _ (dual_grade I) h)) _

private theorem defect_grade (f : RowOf X') : SeriesGrade 0 (I.defectTerm f) := by
  unfold FormalInput.defectTerm
  apply seriesGrade_smul
  exact seriesGrade_dot (dual_grade I f)
    (vectorGrade_sub (vectorGrade_sub (dual_grade I f)
      (vectorGrade_kernel _ (carry_grade I) f))
      (vectorGrade_kernel _ (vectorGrade_kernel _ (dual_grade I)) f))

private theorem rel_grade (o : X) (r : Site 0 0) : VectorGrade 0 (I.relative o r) :=
  vectorGrade_tang (fineSpin_grade I o) (fineSpin_grade I _)

private theorem square_grade (o : X) : SeriesGrade 0 (I.square o) := by
  unfold FormalInput.square
  apply seriesGrade_smul
  apply seriesGrade_sum
  intro i _
  exact seriesGrade_add (seriesGrade_dot (rel_grade I o _) (rel_grade I o _))
    (seriesGrade_dot (rel_grade I o _) (rel_grade I o _))

private theorem poly_grade (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    SeriesGrade 0 (I.polyAt o r) := by
  unfold FormalInput.polyAt
  apply seriesGrade_sub
  · apply seriesGrade_smul
    apply seriesGrade_sum
    intro γ _
    exact seriesGrade_prod _ fun i _ =>
      seriesGrade_dot (rel_grade I o _) (rel_grade I o _)
  · split_ifs
    · exact seriesGrade_smul (square_grade I o) _
    · exact seriesGrade_zero _

private theorem radial_grade (x y : X) : SeriesGrade 0 (I.radial x y) := by
  unfold FormalInput.radial
  have h := vectorGrade_sub (ref_grade I x) (ref_grade I y)
  exact seriesGrade_smul (seriesGrade_dot h h) _

private theorem covRadial_grade (x y : X) : SeriesGrade 0 (I.covRadial x y) :=
  seriesGrade_tsum fun z => seriesGrade_smul (radial_grade I z y) _

private theorem mixed_grade {U : X → FormalVec X X'} (hU : ∀ x, VectorGrade 0 (U x))
    (w : X) : SeriesGrade 0 (I.mixed U w) :=
  seriesGrade_tsum fun x => seriesGrade_smul (seriesGrade_dot (ref_grade I w) (hU x)) _

private theorem tangentForm_grade {U : X → FormalVec X X'}
    (hU : ∀ x, VectorGrade 0 (U x)) (x : X) : SeriesGrade 0 (I.tangentForm U x) := by
  unfold FormalInput.tangentForm
  apply seriesGrade_tsum
  intro w
  apply seriesGrade_mul_zero (seriesGrade_smul
    (seriesGrade_dot (ref_grade I w) (hU x)) _)
  apply seriesGrade_tsum
  intro z
  apply seriesGrade_sub (seriesGrade_smul (mixed_grade I hU z) _)
  exact seriesGrade_tsum fun w' =>
    seriesGrade_mul_zero (covRadial_grade I w w') (seriesGrade_smul (mixed_grade I hU z) _)

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem gpow_grade (k : ℕ) (hk : k % 2 = 0) :
    SeriesGrade 0 ((formalG : Formal X X') ^ k) :=
  seriesGrade_congr (seriesGrade_pow seriesGrade_g k) (by simpa using hk)

/-- The full exponent has the reduced Gram alphabet and the parity of its order,
for arbitrary kernels. -/
theorem exponent_grade (Y : X') : SeriesGrade 0 (I.exponentAt Y) := by
  unfold FormalInput.exponentAt
  apply seriesGrade_sub
  · apply seriesGrade_add
    · apply seriesGrade_sub
      · apply seriesGrade_sub
        · apply seriesGrade_sub
          · apply seriesGrade_sub
            · apply seriesGrade_mul_zero (gpow_grade 2 (by decide))
              exact seriesGrade_tsum fun x => seriesGrade_smul
                (halfLog_grade (seriesGrade_dot (chart_grade I x) (chart_grade I x))) _
            · exact seriesGrade_tsum fun f =>
                seriesGrade_smul (seriesGrade_add (cross_grade I f) (defect_grade I f)) _
          · exact seriesGrade_tsum fun h => seriesGrade_smul (normal_grade I h) _
        · apply seriesGrade_sum
          intro p hp
          apply seriesGrade_mul_zero (gpow_grade _ (by omega))
          exact seriesGrade_tsum fun o => seriesGrade_smul
            (seriesGrade_tsum fun r => seriesGrade_smul (poly_grade I o r) _) _
      · apply seriesGrade_smul
        apply seriesGrade_tsum
        intro h
        have hv := vectorGrade_add (vectorGrade_kernel I.full (chart_grade I) h)
          (offset_grade I h)
        exact seriesGrade_smul (seriesGrade_add (seriesGrade_sub
          (seriesGrade_dot (physical_grade I h) (physical_grade I h))
          (seriesGrade_dot hv hv)) (seriesGrade_dot (residual_grade I h)
          (residual_grade I h))) _
    · apply seriesGrade_smul
      apply seriesGrade_mul_zero (gpow_grade 2 (by decide))
      exact seriesGrade_tsum fun x => seriesGrade_smul
        (seriesGrade_sub (covRadial_grade I x x) (seriesGrade_smul
          (seriesGrade_tsum fun z => seriesGrade_mul_zero (covRadial_grade I x z)
            (covRadial_grade I z x)) _)) _
  · apply seriesGrade_smul
    exact seriesGrade_tsum fun y => seriesGrade_smul (seriesGrade_sub
      (tangentForm_grade I (chart_grade I) y) (tangentForm_grade I (mean_series_grade I) y)) _

end SigmaModel.FormalOrders



