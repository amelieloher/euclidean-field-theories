module

public import SigmaModel.Statements.Point.Prediction
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Field.Dual.Transport
public import SigmaModel.Proofs.Bg.Laws.Kernel.Transport
public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Spin.Grouped.Level

/-! Common finite patch for the conditional dual, L7656–L7660. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory CostTuples
open scoped ENNReal

noncomputable section

theorem middle_subset (m : ℕ) :
    pointMiddle (0 : Site 0 0) m ⊆ square (0 : Site 0 0) m := by
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  change squareCorner (squareCorner (0 : Site 0 0) (m / 4) (m / 4)) i j ∈ _
  rw [squareCorner_add]
  exact mem_square_coords.mpr ⟨_, by omega, _, by omega, rfl⟩

@[expose] def dualSource {n l m R : ℕ} (Z : ℝ)
    (P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l)
    (c : pointMiddle (0 : Site 0 0) m → ℝ) (o : Site R R)
    (q : Config (Site R R) n) : EuclideanSpace ℂ (Fin l → Fin n) :=
  WithLp.toLp 2 fun I => ((∑ x, c x *
    (Z⁻¹ * harmonic l (q (o + toTorus R x) : Amb n) I -
      P x (fun y => q (o + toTorus R y)) I) : ℝ) : ℂ)

theorem dualSource_measurable {n l m R : ℕ} (hn : 2 ≤ n) (Z : ℝ)
    {P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l}
    (hP : ∀ x, Measurable (P x))
    (c : pointMiddle (0 : Site 0 0) m → ℝ) (o : Site R R) :
    Measurable (dualSource Z P c o) := by
  unfold dualSource
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro I
  apply Complex.continuous_ofReal.measurable.comp
  apply Finset.measurable_sum
  intro x _
  apply measurable_const.mul
  apply Measurable.sub
  · exact measurable_const.mul ((PiLp.continuous_apply 2 _ I).measurable.comp
      ((SpinGrouped.harmonic_continuous_sphere (n := n) (l := l) hn).measurable.comp
        (measurable_pi_apply (o + toTorus R x))))
  · exact (PiLp.continuous_apply 2 _ I).measurable.comp
      ((hP x).comp (Measurable.of_eval fun y => measurable_pi_apply (o + toTorus R y)))

theorem dualSource_bound {n l m R : ℕ} (Z : ℝ)
    {P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l}
    (hP : ∀ x, ∃ Cx : ℝ, ∀ q, ‖P x q‖ ≤ Cx)
    (c : pointMiddle (0 : Site 0 0) m → ℝ) (o : Site R R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q, ‖dualSource Z P c o q‖ ≤ K := by
  classical
  choose C hC using hP
  let K := ∑ x, |c x| * (|Z⁻¹| + |C x|)
  refine ⟨(Fintype.card (Fin l → Fin n) : ℝ).sqrt * K, by positivity, ?_⟩
  intro q
  rw [EuclideanSpace.norm_eq]
  have hk : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ Real.sqrt (∑ _i : Fin l → Fin n, K ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro I _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simp only [dualSource, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have h1 : |harmonic l (q (o + toTorus R x) : Amb n) I| ≤ 1 :=
        (PiLp.norm_apply_le _ _).trans (norm_harmonic_le l _)
      have h2 : |P x (fun y => q (o + toTorus R y)) I| ≤ |C x| :=
        (PiLp.norm_apply_le _ _).trans ((hC x _).trans (le_abs_self _))
      calc
        _ ≤ |Z⁻¹| * 1 + |C x| := by gcongr
        _ = _ := by simp
    _ = _ := by simp [Real.sqrt_sq hk]

theorem collar_subset (m : ℕ) :
    ∀ x ∈ ((square (0 : Site 0 0) m : Finset _) : Set (Site 0 0)) ∪
      Bg.exteriorNeighbours (square (0 : Site 0 0) m),
      x ∈ square ((-1, -1) : Site 0 0) (m + 2) := by
  have hcoord (i j : ℕ) :
      squareCorner ((-1,-1) : Site 0 0) (i+1) (j+1) =
        squareCorner (0 : Site 0 0) i j := by
    simp [squareCorner]
  have hbase (x : Site 0 0) (hx : x ∈ square 0 m) :
      x ∈ square ((-1,-1) : Site 0 0) (m+2) := by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    exact mem_square_coords.mpr ⟨i+1, by omega, j+1, by omega, (hcoord i j).symm⟩
  intro x hx
  rcases hx with hx | ⟨_, y, hy, i, h | h⟩
  · exact hbase x hx
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_square_coords.mp hy
    rw [h]
    fin_cases i
    · refine mem_square_coords.mpr ⟨u+2, by omega, v+1, by omega, ?_⟩
      apply Prod.ext <;> simp [squareCorner, step]
      ring
    · refine mem_square_coords.mpr ⟨u+1, by omega, v+2, by omega, ?_⟩
      apply Prod.ext <;> simp [squareCorner, step]
      ring
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_square_coords.mp hy
    rw [← sub_eq_of_eq_add h]
    fin_cases i
    · refine mem_square_coords.mpr ⟨u, by omega, v+1, by omega, ?_⟩
      apply Prod.ext <;> simp [squareCorner, step]
      ring
    · refine mem_square_coords.mpr ⟨u+1, by omega, v, by omega, ?_⟩
      apply Prod.ext <;> simp [squareCorner, step]
      ring

private theorem square_read_image {R m : ℕ} (z : Site 0 0) (o : Site R R) :
    (square z m).image (fun x => o + toTorus R x) = square (o + toTorus R z) m := by
  classical
  unfold square
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  rw [Function.comp_apply, PointLimit.toTorus_add, ← add_assoc]
  congr 1
  apply Prod.ext
  · exact Int.cast_natCast x.1
  · exact Int.cast_natCast x.2

private theorem square_read_inj {R m : ℕ} (hR : R = 0 ∨ m ≤ R)
    (z : Site 0 0) (o : Site R R) :
    Set.InjOn (fun x => o + toTorus R x) (square z m : Set (Site 0 0)) := by
  rcases hR with rfl | hR
  · intro x hx y hy he
    exact add_left_cancel he
  · intro x hx y hy he
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_square_coords.mp hy
    have hcoord (i j : ℕ) :
        o + toTorus R (squareCorner z i j) = squareCorner (o + toTorus R z) i j := by
      rw [squareCorner, PointLimit.toTorus_add, ← add_assoc]
      congr 1
      apply Prod.ext
      · exact Int.cast_natCast i
      · exact Int.cast_natCast j
    dsimp only at he
    rw [hcoord, hcoord] at he
    have h := squareCorner_embedding (o + toTorus R z) hR
      (a₁ := (⟨i, hi⟩, ⟨j, hj⟩)) (a₂ := (⟨u, hu⟩, ⟨v, hv⟩)) he
    have h₁ := congrArg (fun p : Fin m × Fin m => p.1.val) h
    have h₂ := congrArg (fun p : Fin m × Fin m => p.2.val) h
    dsimp at h₁ h₂
    rw [h₁, h₂]

private def extend {n : ℕ} (s : Sph n) (A : Finset (Site 0 0)) (q : Config A n) :
    Config (Site 0 0) n := fun x => if hx : x ∈ A then q ⟨x, hx⟩ else s

private theorem measurable_extend {n : ℕ} (s : Sph n) (A : Finset (Site 0 0)) :
    Measurable (extend s A) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ A
  · simpa [extend, hx] using measurable_pi_apply (⟨x, hx⟩ : A)
  · simp [extend, hx]

theorem dual_read_eq {n l m R : ℕ} (hR : R = 0 ∨ m + 2 ≤ R)
    (β s Z : ℝ) (hβ : 0 < β) (hs : 0 < s)
    (P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l)
    (c : pointMiddle (0 : Site 0 0) m → ℝ) (o : Site R R)
    (η : Config (Site R R) n) (ξ : Config (Site 0 0) n)
    (hξ : ∀ x ∈ square ((-1,-1) : Site 0 0) (m+2), ξ x = η (o + toTorus R x)) :
    pointDual β s (square (0 : Site 0 0) m) (dualSource Z P c 0) ξ =
      pointDual β s (square o m) (dualSource Z P c o) η := by
  let Q := square (0 : Site 0 0) m
  let f (x : Site 0 0) := o + toTorus R x
  have hi : Set.InjOn f ((Q : Set (Site 0 0)) ∪ Bg.exteriorNeighbours Q) :=
    (square_read_inj hR (-1,-1) o).mono (fun x hx => collar_subset m x hx)
  have hzero : toTorus R 0 = 0 := by
    apply Prod.ext <;> exact Int.cast_zero
  have him : Q.image f = square o m := by
    simpa only [Q, f, hzero, add_zero] using (square_read_image (m := m) (0 : Site 0 0) o)
  let e : Q ≃ square o m := Equiv.ofBijective (fun x => ⟨f x, by
    rw [← him]; exact Finset.mem_image_of_mem f x.2⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (hi (Or.inl x.2) (Or.inl y.2) (congrArg Subtype.val h))
    · intro y
      have hy : (y : Site R R) ∈ Q.image f := by rw [him]; exact y.2
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  have he (x : Q) : (e x : Site R R) = f x := rfl
  have hstep (i : Fin 2) (x : Site 0 0) :
      f (x + step 0 0 i) = f x + step R R i := by
    simp [f, PointLimit.toTorus_add, PointLimit.toTorus_step, add_assoc]
  have hν := Bg.CondLawTransport.proof n 0 0 R R β Q (square o m) f e he hi
    (fun i x _ => hstep i x) ξ η (fun x hx => (hξ x (collar_subset m x (Or.inr hx))).symm)
  apply PointDualTransport.proof n 0 0 R R _ β s hβ hs Q (square o m) e ξ η hν
  intro q
  have hg (x : Q) : glue Q q ξ (x : Site 0 0) =
      glue (square o m) (fun y => q (e.symm y)) η (f x) := by
    rw [glue_of_mem _ _ x.2, ← he x, glue_of_mem _ _ (e x).2]
    simp
  have hP : (fun y : Q => glue Q q ξ (y : Site 0 0)) =
      fun y : Q => glue (square o m) (fun y => q (e.symm y)) η (f y) :=
    funext hg
  have hx (x : pointMiddle (0 : Site 0 0) m) :
      glue Q q ξ (x : Site 0 0) = glue (square o m) (fun y => q (e.symm y)) η (f x) :=
    hg ⟨x, middle_subset m x.2⟩
  change dualSource Z P c 0 (glue Q q ξ) =
    dualSource Z P c o (glue (square o m) (fun y => q (e.symm y)) η)
  unfold dualSource
  apply congrArg (WithLp.toLp 2)
  funext I
  apply congrArg (fun r : ℝ => (r : ℂ))
  apply Finset.sum_congr rfl
  intro x _
  have hz (y : Site 0 0) : (0 : Site 0 0) + toTorus 0 y = y := zero_add _
  simp only [hz, hx, f]
  rw [show (fun y : square (0 : Site 0 0) m => glue Q q ξ y) =
    fun y : square (0 : Site 0 0) m =>
      glue (square o m) (fun y => q (e.symm y)) η (o + toTorus R y) from hP]

/-- A bounded scalar patch test whose value is the conditional dual on any
period containing the collar, including the plane. -/
theorem dual_patch {n l m : ℕ} (hn : 3 ≤ n) (β s Z : ℝ) (hβ : 0 < β) (hs : 0 < s)
    (P : pointMiddle (0 : Site 0 0) m → Config (square (0 : Site 0 0) m) n → Tensor n l)
    (hP : ∀ x, Measurable (P x) ∧ ∃ Cx : ℝ, ∀ q, ‖P x q‖ ≤ Cx)
    (c : pointMiddle (0 : Site 0 0) m → ℝ) :
    ∃ F : Config (square ((-1,-1) : Site 0 0) (m+2)) n → ℝ,
      Measurable F ∧ (∃ K : ℝ, ∀ q, ‖F q‖ ≤ K) ∧
      ∀ (R : ℕ), R = 0 ∨ m+2 ≤ R → ∀ (o : Site R R) (q : Config (Site R R) n),
        ENNReal.ofReal (F (fun x => q (o + toTorus R x))) =
          pointDual β s (square o m) (dualSource Z P c o) q ∧
        0 ≤ F (fun x => q (o + toTorus R x)) := by
  let A := square ((-1,-1) : Site 0 0) (m+2)
  let Q := square (0 : Site 0 0) m
  obtain ⟨e⟩ : Nonempty (Sph n) := by
    exact ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  let V := dualSource Z P c (0 : Site 0 0)
  have hV : Measurable V := dualSource_measurable (by omega) Z (fun x => (hP x).1) c 0
  obtain ⟨K, hK, hKV⟩ := dualSource_bound Z (fun x => (hP x).2) c (0 : Site 0 0)
  obtain ⟨_, _, hd⟩ := PointDual.proof n 0 0 (by omega) (Fin l → Fin n) β s hβ hs Q
  have hD := hd V hV
  have hfinite (η : Config (Site 0 0) n) : pointDual β s Q V η ≤ ENNReal.ofReal K := by
    have := isProbabilityMeasure_condLaw (by omega : 0 < n) β Q η
    have hm : MemLp (fun q => V (glue Q q η)) 2 (condLaw β Q η) :=
      MemLp.of_bound (hV.comp (continuous_glue Q η).measurable).aestronglyMeasurable
        K (Filter.Eventually.of_forall fun q => hKV (glue Q q η))
    refine ((hD.2 η hm).1).trans ?_
    simpa using (eLpNorm_le_of_ae_bound (p := 2) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hKV (glue Q q η)))
  let F (q : Config A n) := (pointDual β s Q V (extend e A q)).toReal
  refine ⟨F, (hD.1.comp (measurable_extend e A)).ennreal_toReal, ⟨K, ?_⟩, ?_⟩
  · intro q
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfinite _)).trans_eq
      (ENNReal.toReal_ofReal hK)
  · intro R hR o q
    let ξ := extend e A (fun x => q (o + toTorus R x))
    have heq : pointDual β s Q V ξ = pointDual β s (square o m) (dualSource Z P c o) q :=
      dual_read_eq hR β s Z hβ hs P c o q ξ (fun x hx => by simp [ξ, extend, A, hx])
    exact ⟨(ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hfinite ξ))).trans heq, ENNReal.toReal_nonneg⟩

/-- The finite dual can be read in real Lp norms with its nonnegative representative. -/
theorem dual_patch_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {V : Ω → ℝ≥0∞} (hF : Measurable F) (h : ∀ q, ENNReal.ofReal (F q) = V q)
    (hpos : ∀ q, 0 ≤ F q) {p : ℝ} (hp : 0 < p) :
    eLpNorm V (ENNReal.ofReal p) μ = eLpNorm F (ENNReal.ofReal p) μ := by
  have hv : Measurable V := by
    rw [← funext h]
    exact hF.ennreal_ofReal
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
    hv.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
      hF.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro q
  rw [← h q]
  simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hpos q)]

end

end SigmaModel.PointPredictAux
