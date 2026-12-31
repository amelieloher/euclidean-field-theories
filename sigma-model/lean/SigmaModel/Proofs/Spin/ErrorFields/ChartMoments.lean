module

public import SigmaModel.Proofs.Spin.ErrorFields.FieldLp
public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments
public import SigmaModel.Proofs.Spin.Contraction.FoldedRows
public import SigmaModel.Proofs.Spin.Contraction.PredictionRows

/-!
# Moments of the auxiliary affine envelope (L3582–L3586).
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinGrouped Bg SpinContraction
open scoped ENNReal NNReal

variable {L r n l : ℕ} [NeZero L] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {S : Finset Lattice}

theorem affine_weight_sum
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (C : ProjectionConstants) (M : ℝ) (_hM : 0 ≤ M)
    (hmass : ∑ y : S, |D.source.row y| * (1+euclNorm (y.1-D.o))^2 ≤ M) :
    ∑ j : (spinAux L r).Grp 0 × Fin n, D.affineWeight C j *
      (1+((spinAux L r).per 0).dist j.1 (inputLabel D.grid D.o D.o))^2 ≤
      C.harmonic*D.source.rowBound*C.chord*n*M := by
  classical
  let R := fun x : (spinAux L r).Grp 0 => (1+((spinAux L r).per 0).dist x
    (inputLabel D.grid D.o D.o))^2
  let A := C.harmonic*D.source.rowBound*C.chord
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg C.harmonic_nonneg D.source.rowBound_nonneg)
    C.chord_nonneg
  have hsum : (∑ x : (spinAux L r).Grp 0,
      (∑ y ∈ Finset.univ.filter (fun y => D.inputSite y = x), |D.source.row y|) * R x) =
      ∑ y : S, |D.source.row y| * R (D.inputSite y) := by
    simp only [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (D.inputSite y)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  calc
    _ = A*n*∑ y : S, |D.source.row y| * R (D.inputSite y) := by
      rw [← hsum,Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [LocalChart.affineWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, A,R]
      ring
    _ ≤ A*n*∑ y : S, |D.source.row y| * (1+euclNorm (y.1-D.o))^2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      dsimp [R,LocalChart.inputSite]
      rw [Tools.dist_symm]
      have hd := Tools.dist_nonneg ((spinAux L r).per 0)
        (inputLabel D.grid D.o D.o) (inputLabel D.grid D.o y.1)
      exact pow_le_pow_left₀ (by linarith) (add_le_add_right
        (inputLabel_dist_le D.grid D.o y.1) 1) _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hA (Nat.cast_nonneg _))

/-- Moment of the complete affine majorant from coordinatewise quadratic budgets. -/
theorem majorant_moment
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (C : ProjectionConstants) (μ : Measure (Config G n × Config G' n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p) (M Z W : ℝ) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hmass : ∑ y : S, |D.source.row y| * (1+euclNorm (y.1-D.o))^2 ≤ M)
    (hdiag : ∀ j, Real.sqrt (D.covariance j j) ≤ C.covariance)
    (hz : ∀ j, SpinLpLe μ p (fun q => D.coords q j)
      (Z * (1+((spinAux L r).per 0).dist j.1 (inputLabel D.grid D.o D.o))^2))
    (hm : ∀ j, SpinLpLe μ p (fun q => D.mean q j)
      (W * (1+((spinAux L r).per 0).dist j.1 (inputLabel D.grid D.o D.o))^2))
    (hC : 1+(Z+2*W+C.covariance)*(C.harmonic*D.source.rowBound*C.chord*n*M) ≤ C.moment) :
    SpinLpLe μ p (D.majorant C) C.moment := by
  let R := fun j : (spinAux L r).Grp 0 × Fin n => (1+((spinAux L r).per 0).dist j.1
    (inputLabel D.grid D.o D.o))^2
  have hwt (j) : 0 ≤ D.affineWeight C j := by
    unfold LocalChart.affineWeight
    exact mul_nonneg (mul_nonneg (mul_nonneg C.harmonic_nonneg D.source.rowBound_nonneg)
      C.chord_nonneg) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h := affine_majorant_lp hp D.coords D.mean (D.affineWeight C)
    (fun j => Real.sqrt (D.covariance j j)) (fun j => Z*R j) (fun j => W*R j)
    1 hwt (fun _ => Real.sqrt_nonneg _) (fun _ => by dsimp [R]; positivity)
    (fun _ => by dsimp [R]; positivity) zero_le_one hz hm
  refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine le_trans ?_ hC
  have hR (j) : 1 ≤ R j := by
    dsimp [R]
    have h := Tools.dist_nonneg ((spinAux L r).per 0) j.1 (inputLabel D.grid D.o D.o)
    exact one_le_pow₀ (by linarith)
  calc
    _ ≤ 1 + ∑ j, D.affineWeight C j * ((Z+2*W+C.covariance)*R j) := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hwt j)
      have hd := (hdiag j).trans (le_mul_of_one_le_right C.covariance_nonneg (hR j))
      linarith only [hd]
    _ = 1+(Z+2*W+C.covariance)*∑ j, D.affineWeight C j*R j := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (affine_weight_sum D C M hM hmass)
      (add_nonneg (add_nonneg hZ (mul_nonneg (by norm_num) hW)) C.covariance_nonneg)) 1

/-- Each scaled tangent input coordinate is bounded by its chord to the output pole. -/
theorem coords_moment
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (μ : Measure (Config G n × Config G' n)) (p : ℝ≥0) (A : ℝ)
    (_hA : 0 ≤ A) (hg : 0 < spinNoise D.aux.b)
    (h : ∀ y, SpinLpLe μ p (fun q => (q.1 (D.outerSite y) : Amb n) - D.pole q.2)
      (A * spinNoise D.aux.b * (1+((spinAux L r).per 0).dist y
        (inputLabel D.grid D.o D.o))^2)) (i : (spinAux L r).Grp 0 × Fin n) :
    SpinLpLe μ p (fun q => D.coords q i) (A*(1+((spinAux L r).per 0).dist i.1
      (inputLabel D.grid D.o D.o))^2) := by
  have hm : StronglyMeasurable (fun q => D.coords q i) := by
    unfold LocalChart.coords LocalChart.pole LocalChart.output LocalChart.outerSite
      SpinAuxiliary.pole SpinAuxiliary.pullOutput spinProj
    fun_prop
  have hh := lp_scale (inv_nonneg.mpr hg.le) (lp_norm (h i.1))
  refine lp_mono hm (g := fun q =>
    (spinNoise D.aux.b)⁻¹ * ‖(q.1 (D.outerSite i.1) : Amb n)-D.pole q.2‖) ?_ fun q => ?_
  · convert hh using 1
    field_simp [hg.ne']
  · unfold LocalChart.coords
    change |((spinNoise D.aux.b)⁻¹ • spinProj (D.pole q.2 : Amb n)
      (q.1 (D.outerSite i.1) : Amb n)) i.2| ≤ _
    refine (PiLp.norm_apply_le ((spinNoise D.aux.b)⁻¹ • spinProj (D.pole q.2 : Amb n)
      (q.1 (D.outerSite i.1) : Amb n)) i.2).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
    have he : spinProj (D.pole q.2 : Amb n) (q.1 (D.outerSite i.1) : Amb n) =
        spinProj (D.pole q.2 : Amb n) ((q.1 (D.outerSite i.1) : Amb n)-D.pole q.2) := by
      rw [LocChordWindow.proj_sub, LocChordWindow.proj_self, sub_zero]
    rw [he]
    exact LocChordWindow.proj_norm (D.pole q.2) _

/-- The output coordinate moments and the weighted prediction row give the mean moments. -/
theorem mean_moment
    (D : LocalChart (L := L) (r := r) (n := n) (l := l) (G := G) (G' := G') S)
    (μ : Measure (Config G n × Config G' n)) (p : ℝ≥0) (hp : 1 ≤ p)
    (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (hg : 0 < spinNoise D.aux.b)
    (h : ∀ y : (spinAux L r).Grp 1, SpinLpLe μ p
      (fun q => (D.output q.2 y : Amb n)-D.pole q.2)
      (A*spinNoise D.aux.b*((spinAux L r).per 1).dist 0 y))
    (hrow : ∀ x, ∑ y, |D.aux.ops.pred x y| * ((spinAux L r).per 1).dist 0 y ≤
      B*(1+((spinAux L r).per 0).dist x (inputLabel D.grid D.o D.o))^2)
    (i : (spinAux L r).Grp 0 × Fin n) :
    SpinLpLe μ p (fun q => D.mean q i)
      (A*B*(1+((spinAux L r).per 0).dist i.1 (inputLabel D.grid D.o D.o))^2) := by
  let f := fun y : (spinAux L r).Grp 1 => fun q : Config G n × Config G' n =>
    D.aux.coords (D.output q.2) y i.2
  let Q := (spinAux L r).per 1
  have hc (y) : SpinLpLe μ p (f y) (A*Q.dist 0 y) := by
    have hm : StronglyMeasurable (f y) := by
      unfold f SpinAuxiliary.coords LocalChart.output SpinAuxiliary.pullOutput
        SpinAuxiliary.pole spinProj
      fun_prop
    have hh := lp_scale (inv_nonneg.mpr hg.le) (lp_norm (h y))
    refine lp_mono hm (g := fun q =>
      (spinNoise D.aux.b)⁻¹ * ‖(D.output q.2 y : Amb n)-D.pole q.2‖) ?_ fun q => ?_
    · convert hh using 1
      dsimp [Q]
      field_simp [hg.ne']
    · unfold f SpinAuxiliary.coords
      refine (PiLp.norm_apply_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
      have he : spinProj (D.pole q.2 : Amb n) (D.output q.2 y : Amb n) =
          spinProj (D.pole q.2 : Amb n) ((D.output q.2 y : Amb n)-D.pole q.2) := by
        rw [LocChordWindow.proj_sub, LocChordWindow.proj_self, sub_zero]
      change ‖spinProj (D.pole q.2 : Amb n) (D.output q.2 y : Amb n)‖ ≤ _
      rw [he]
      exact LocChordWindow.proj_norm (D.pole q.2) _
  have hs (y : (spinAux L r).Grp 1) :
      SpinLpLe μ p (fun q => D.aux.ops.pred i.1 y * f y q)
        (|D.aux.ops.pred i.1 y| * (A*Q.dist 0 y)) := by
    refine ⟨(hc y).1.const_mul _,?_⟩
    change eLpNorm (D.aux.ops.pred i.1 y • f y) (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right (hc y).2 _
  have ht := lp_finsetSum (s := Finset.univ) hp (fun y _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg hA (Tools.dist_nonneg Q _ _))) (fun y _ => hs y)
  refine ⟨ht.1,ht.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ = A*∑ y, |D.aux.ops.pred i.1 y| * Q.dist 0 y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hrow i.1) hA).trans_eq (by ring)

end SigmaModel.SpinErrorFieldsBounds




