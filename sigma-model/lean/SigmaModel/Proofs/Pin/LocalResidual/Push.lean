module

public import SigmaModel.Proofs.Lift.Pushforward.ParentChart
public import SigmaModel.Proofs.Lift.Uncut.Readback
public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Tools.Jet.Composition

/-! First input jets of the physical tensor in L4490 and L4563. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinLocalResidual

open Bg LiftFlatScore LiftPushforward LiftUncutSmoothProof

noncomputable section

private def columnVector {n : ℕ} (j : Fin n) (p : Amb n × Amb n) : Amb n :=
  let v := spinProj p.1 (EuclideanSpace.single j 1)
  v - (inner ℝ p.2 v / inner ℝ p.1 p.2) • p.1

private def column {n : ℕ} (τ : RotPlane n) (j : Fin n) (p : Amb n × Amb n) : ℝ :=
  p.2 τ.1.1 * columnVector j p τ.1.2 - p.2 τ.1.2 * columnVector j p τ.1.1

private theorem column_smooth {n : ℕ} (τ : RotPlane n) (j : Fin n) (p : Amb n × Amb n)
    (hp : inner ℝ p.1 p.2 ≠ 0) : ContDiffAt ℝ 1 (column τ j) p := by
  have hv : ContDiffAt ℝ 1
      (fun p : Amb n × Amb n => spinProj p.1 (EuclideanSpace.single j 1)) p := by
    unfold spinProj
    exact contDiffAt_const.sub ((contDiffAt_fst.inner ℝ contDiffAt_const).smul contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (columnVector j) p := by
    unfold columnVector
    exact hv.sub (((contDiffAt_snd.inner ℝ hv).div
      (contDiffAt_fst.inner ℝ contDiffAt_snd) hp).smul contDiffAt_fst)
  unfold column
  exact (((EuclideanSpace.proj τ.1.1).contDiff.contDiffAt.comp p contDiffAt_snd).mul
    ((EuclideanSpace.proj τ.1.2).contDiff.contDiffAt.comp p hs)).sub
    (((EuclideanSpace.proj τ.1.2).contDiff.contDiffAt.comp p contDiffAt_snd).mul
    ((EuclideanSpace.proj τ.1.1).contDiff.contDiffAt.comp p hs))

private theorem column_bounds (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (v q : Sph n) (τ : RotPlane n) (j : Fin n),
      1/2 ≤ inner ℝ (v : Amb n) (q : Amb n) →
      LiftFlatScore.JetAt 1 (column τ j) (v,q) K := by
  let S : Set (Amb n × Amb n) := (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∩
    {p | 1/2 ≤ inner ℝ p.1 p.2}
  have hS : IsCompact S := ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.inner continuous_snd))
  choose K hK hj using fun (a : RotPlane n × Fin n) =>
    LiftFlatScore.JetAt.compact hS (fun p hp => column_smooth a.1 a.2 p
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.2)))
  refine ⟨1 + ∑ a, K a, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
    (zero_le_one.trans (hK a))), ?_⟩
  intro v q τ j hp
  exact (hj (τ,j) (v,q) ⟨⟨v.property,q.property⟩,hp⟩).mono
    ((Finset.single_le_sum (fun a _ => zero_le_one.trans (hK a)) (Finset.mem_univ (τ,j))).trans
      (le_add_of_nonneg_left zero_le_one))

private theorem chartScale_of_ready {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (hr : ChartReady D) : ChartScale D.chart := by
  refine ⟨by change 1 < Real.log D.strength; linarith [hr.log_ge], noise_pos hr, ?_⟩
  have h := hr.scale_small
  have hd : (8*(n+2:ℝ))⁻¹ ≤ (16:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  change 2 * spinNoise D.strength * Real.log D.strength^60 < 1/2
  change spinNoise D.strength * Real.log D.strength^60 < _ at h
  linarith [h.trans_le hd]

private theorem siteVector_single {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (a : X × Fin n) (x : X) :
    siteVector x (Pi.single a (1:ℝ)) =
      if x = a.1 then EuclideanSpace.single a.2 1 else 0 := by
  ext j
  rw [siteVector_apply]
  by_cases h : x = a.1
  · subst x
    simp [Pi.single_apply, Prod.ext_iff, eq_comm]
  · simp [h, Prod.ext_iff]

private theorem graph_diff_formula {n : ℕ} (v q : Sph n) (g : ℝ)
    (t w : SpinTangent v)
    (ht : g • (t : Amb n) = spinProj v q)
    (hh : LiftFlatScore.height g (t : Amb n) = inner ℝ (v : Amb n) (q : Amb n)) :
    Tools.graphDifferential v g t w =
      g • ((w : Amb n) -
        (inner ℝ (q : Amb n) (w : Amb n) / inner ℝ (v : Amb n) (q : Amb n)) • (v : Amb n)) := by
  have hin : g * inner ℝ (t : Amb n) (w : Amb n) = inner ℝ (q : Amb n) (w : Amb n) := by
    rw [← real_inner_smul_left, ht]
    unfold spinProj
    rw [inner_sub_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, mul_zero, sub_zero]
  simp only [Tools.graphDifferential, _root_.sub_apply, _root_.smul_apply,
    Submodule.subtypeL_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    Submodule.coe_inner, hh, smul_sub, smul_smul]
  congr 1
  congr 1
  rw [← hin]
  ring

private theorem generator_column {n : ℕ} (v q : Sph n) (g : ℝ) (τ : RotPlane n) (j : Fin n) :
    liftPlaneCoord τ (spinGenerator q (g • columnVector j (v,q))) =
        g * column τ j (v,q) := by
  simp [column, liftPlaneCoord, spinGenerator, spinMatrix, EuclideanSpace.inner_single_right]
  ring

private theorem column_eq {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
    (D : LiftChart X Y n) (V : Config Y n) (q : Config X n) (hscale : ChartScale D)
    (x : LiftLabel X n) (j : LiftChart.Coord X n)
    (h : 0 < inner ℝ (V (D.parent x.1) : Amb n) (q x.1 : Amb n)) :
    liftPlaneCoord x.2 (spinGenerator (q x.1)
      (fderiv ℝ (fun w => D.openRead V w x.1) (D.coordinates q V) (Pi.single j 1))) =
      if j.1 = x.1 then spinNoise D.strength * column x.2 j.2
        (V (D.parent x.1), q x.1) else 0 := by
  let v := V (D.parent x.1)
  let z := D.coordinates q V
  let g := spinNoise D.strength
  have hread := coordinates_graph D V hscale q x.1 h
  have hz := coordinates_open D V hscale q x.1 h
  rw [(openRead_deriv D V z x.1 hz).fderiv]
  simp only [ContinuousLinearMap.comp_apply, siteVector_single]
  by_cases hx : j.1 = x.1
  · rw [ite_eq_left hx, ite_eq_left hx.symm]
    have hproj : g • (spinChartProject v z x.1 : Amb n) = spinProj v (q x.1) := by
      change g • spinProj (v : Amb n) (LiftFlat.coordinatesAt z x.1) = _
      have he : LiftFlat.coordinatesAt z x.1 = g⁻¹ • spinProj (v : Amb n) (q x.1) := by
        ext k
        rfl
      rw [he, ZonalWeighted.proj_smul]
      have he' : spinProj (v : Amb n) (spinProj v (q x.1)) = spinProj v (q x.1) := by
        simp only [← ambientProj_apply, ambientProj_idem]
      rw [he', smul_smul, mul_inv_cancel₀ hscale.noise_pos.ne', one_smul]
    have hh := openRead_height D V z x.1
    rw [hread] at hh
    have hdiff := graph_diff_formula v (q x.1) g (spinChartProject v z x.1)
      (SpinOutput.project v (EuclideanSpace.single j.2 1)) hproj hh.symm
    rw [hdiff]
    exact generator_column v (q x.1) g x.2 j.2
  · rw [ite_eq_right hx, ite_eq_right (Ne.symm hx)]
    simp [spinGenerator, liftPlaneCoord, spinMatrix]

variable {n L : ℕ} [NeZero L]

/-- Ambient expression of the open tensor with the outgoing spins held fixed. -/
def inputTensor (D : LiftStepData n L) (order : ℕ) (V : Config (Coarse D) n)
    (S : PinSource (Coarse D) n) (x y : LiftLabel (Fine D) n) (u : Fine D → Amb n) : ℝ :=
  open Classical in
  ∑ i : Fin n, ∑ j : Fin n,
    spinNoise D.strength * column x.2 i (V (D.chart.parent x.1), u x.1) *
    D.pinChartInverse order V S (coordMap D.chart V u) (x.1,i) (y.1,j) *
    (spinNoise D.strength * column y.2 j (V (D.chart.parent y.1), u y.1))

private theorem sum_supported {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]
    (x : X) (f : X × I → ℝ) :
    (∑ a, if a.1 = x then f a else 0) = ∑ i, f (x,i) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem inputTensor_trace (D : LiftStepData n L) (hr : ChartReady D)
    (order : ℕ) (V : Config (Coarse D) n) (S : PinSource (Coarse D) n)
    (x y : LiftLabel (Fine D) n) (q : Config (Fine D) n)
    (hx : 0 < inner ℝ (V (D.chart.parent x.1) : Amb n) (q x.1 : Amb n))
    (hy : 0 < inner ℝ (V (D.chart.parent y.1) : Amb n) (q y.1 : Amb n)) :
    inputTensor D order V S x y (ambientConfig q) = D.pinUncutTensor order q V S x y := by
  classical
  let U := Matrix.of fun (x : LiftLabel (Fine D) n) j =>
    let v := fderiv ℝ (fun w => D.chart.openRead V w x.1) (D.chart.coordinates q V) (Pi.single j 1)
    liftPlaneCoord x.2 (spinGenerator (q x.1) v)
  let T := D.pinChartInverse order V S (D.chart.coordinates q V)
  have he (a : LiftLabel (Fine D) n) (ha : 0 < inner ℝ
      (V (D.chart.parent a.1) : Amb n) (q a.1 : Amb n)) (j : D.InputCoord) :
      U a j = if j.1 = a.1 then
        spinNoise D.strength * column a.2 j.2 (V (D.chart.parent a.1), q a.1) else 0 :=
    column_eq D.chart V q (chartScale_of_ready D hr) a j ha
  change _ = (U * T * Uᵀ) x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, he x hx, he y hy]
  unfold inputTensor
  simp only [T, coordinates_eq, ambientConfig]
  simp only [Finset.sum_mul, ite_mul, mul_ite, zero_mul, mul_zero, sum_supported]
  rw [Finset.sum_comm]

private theorem coordMap_norm (D : LiftStepData n L) (hr : ChartReady D)
    (V : Config (Coarse D) n) : ‖coordMap D.chart V‖ ≤ D.strength := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr.positive.le
  intro u
  refine (pi_norm_le_iff_of_nonneg (by positivity [hr.positive])).mpr fun i => ?_
  change ‖((spinNoise D.strength)⁻¹ • ambientProj (V (D.chart.parent i.1)) (u i.1) : Amb n) i.2‖ ≤ _
  have hp := (SpinOutput.project_norm_le (V (D.chart.parent i.1)) (u i.1))
  change ‖ambientProj (V (D.chart.parent i.1)) (u i.1)‖ ≤ ‖u i.1‖ at hp
  have hnoise : ‖(spinNoise D.strength)⁻¹‖ ≤ D.strength := by
    rw [spinNoise, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨hr.positive.le, by nlinarith [hr.hb]⟩
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [norm_smul]
  exact mul_le_mul hnoise (hp.trans (norm_le_pi_norm _ _)) (norm_nonneg _) hr.positive.le

private theorem inputColumn_jet (D : LiftStepData n L) (hr : ChartReady D)
    (V : Config (Coarse D) n) (q : Config (Fine D) n)
    (x : LiftLabel (Fine D) n) (j : Fin n) (K : ℝ) (hK : 1 ≤ K)
    (hc : LiftFlatScore.JetAt 1 (column x.2 j) (V (D.chart.parent x.1), q x.1) K) :
    LiftFlatScore.JetAt 1 (fun u : Fine D → Amb n =>
      spinNoise D.strength * column x.2 j (V (D.chart.parent x.1), u x.1))
      (ambientConfig q) K := by
  let P := (ContinuousLinearMap.inr ℝ (Amb n) (Amb n)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fine D => Amb n) x.1)
  have hp : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    change max ‖(0 : Amb n)‖ ‖u x.1‖ ≤ 1 * ‖u‖
    simpa only [norm_zero, max_eq_right (norm_nonneg _), one_mul] using norm_le_pi_norm u x.1
  have he : ((V (D.chart.parent x.1) : Amb n), 0) + P (ambientConfig q) =
      ((V (D.chart.parent x.1) : Amb n), (q x.1 : Amb n)) := by
    change (_, 0) + (0, _) = _
    simp [ambientConfig]
  rw [← he] at hc
  have hh := (hc.affine P ((V (D.chart.parent x.1) : Amb n), 0)).smul (spinNoise D.strength)
  have hg : ‖spinNoise D.strength‖ ≤ 1 := by
    rw [spinNoise, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hr.hb)
  have hj := hh.mono (show ‖spinNoise D.strength‖ * (K * max 1 ‖P‖ ^ 1) ≤ K by
    rw [max_eq_left hp, one_pow, mul_one]
    exact mul_le_of_le_one_left (zero_le_one.trans hK) hg)
  refine hj.congr (Filter.Eventually.of_forall fun u => ?_)
  change _ = spinNoise D.strength • column x.2 j
    (((V (D.chart.parent x.1) : Amb n), 0) + (0,u x.1))
  simp [smul_eq_mul]

/-- Fixed-output ambient jets of the physical tensor on the positive chart. -/
theorem inputTensor_jets (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L : ℕ} [NeZero L] (D : LiftStepData n L),
      ChartReady D → ∀ (order : ℕ) (V : Config (Coarse D) n)
      (S : PinSource (Coarse D) n) (q : Config (Fine D) n) (K : ℝ) (E : ℕ),
      0 ≤ K →
      (∀ i j z, LiftFlatScore.JetAt 1 (fun w => D.pinChartInverse order V S w i j) z
        (K * D.strength ^ E)) →
      ∀ x y, 1/2 ≤ inner ℝ (V (D.chart.parent x.1) : Amb n) (q x.1 : Amb n) →
      1/2 ≤ inner ℝ (V (D.chart.parent y.1) : Amb n) (q y.1 : Amb n) →
      LiftFlatScore.JetAt 1 (inputTensor D order V S x y) (ambientConfig q)
        (B * K * D.strength ^ (E+1)) := by
  obtain ⟨H,hH,hcol⟩ := column_bounds n
  refine ⟨4*(n+1:ℝ)^2*H^2, by positivity, ?_⟩
  intro L _ D hr order V S q K E hK hinv x y hx hy
  let Z := coordMap D.chart V
  have hj (i j : D.InputCoord) : LiftFlatScore.JetAt 1
      (fun u => D.pinChartInverse order V S (Z u) i j) (ambientConfig q)
      (K * D.strength^(E+1)) := by
    have h := (hinv i j (Z (ambientConfig q)))
    have h' : LiftFlatScore.JetAt 1 (fun w => D.pinChartInverse order V S w i j)
        (0+Z (ambientConfig q)) (K * D.strength^E) := by simpa only [zero_add] using h
    refine ((h'.affine Z 0).congr (Filter.Eventually.of_forall fun u => by simp)).mono ?_
    rw [pow_one, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (max_le hr.hb (coordMap_norm D hr V))
        (by positivity [hr.positive])) hK
  unfold inputTensor
  have hsum := LiftFlatScore.JetAt.sum Finset.univ fun i _ =>
    LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
      ((inputColumn_jet D hr V q x i H hH (hcol _ _ _ _ hx)).mul
        (hj (x.1,i) (y.1,j))).mul
        (inputColumn_jet D hr V q y j H hH (hcol _ _ _ _ hy))
  refine hsum.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n:ℝ)^2 ≤ (n+1:ℝ)^2 := by gcongr; linarith
  calc
    _ = (n:ℝ)^2 * (4 * H^2 * K * D.strength^(E+1)) := by ring
    _ ≤ (n+1:ℝ)^2 * (4 * H^2 * K * D.strength^(E+1)) :=
      mul_le_mul_of_nonneg_right hn (by positivity [hr.positive])
    _ = _ := by ring

end
end SigmaModel.PinLocalResidual

