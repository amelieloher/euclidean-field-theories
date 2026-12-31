module

public import SigmaModel.Proofs.Lift.Velocity.Chart
public import SigmaModel.Proofs.Lift.Velocity.Taylor
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm
public import SigmaModel.Proofs.Tools.Jet.Composition

/-!
Local multiplier expansions for LiftVelocityExpansion (L4022–L4026, L4040–L4042).
-/

public section

open scoped RealInnerProductSpace Matrix
open ContinuousLinearMap MvPolynomial
namespace SigmaModel.LiftVelocity

open Bg LiftFlat LiftFlatProof LiftFlatScore
noncomputable section

variable {n : ℕ}

private theorem column_formula (p : Amb n × (Amb n × Amb n)) (τ : RotPlane n) (j : Fin n) :
    chartColumn p τ j =
      -(commonPoint p τ.1.1) * (fderiv ℝ commonPoint p (0, 0, EuclideanSpace.single j 1)) τ.1.2 +
      (commonPoint p τ.1.2) * (fderiv ℝ commonPoint p (0, 0, EuclideanSpace.single j 1)) τ.1.1 := by
  simp [chartColumn, liftPlaneCoord, spinGenerator, spinMatrix, EuclideanSpace.inner_single_right]
  ring

private theorem column_contDiffAt (p : Amb n × (Amb n × Amb n))
    (hp : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) commonPoint p)
    (τ : RotPlane n) (j : Fin n) :
    ContDiffAt ℝ 2 (fun q => chartColumn q τ j) p := by
  simp only [column_formula]
  have hf : ContDiffAt ℝ 2 commonPoint p := hp.of_le (by simp)
  have hd : ContDiffAt ℝ 2 (fun q => fderiv ℝ commonPoint q
      (0, 0, EuclideanSpace.single j 1)) p :=
    (hp.fderiv_right (by simp : (2 : WithTop ENat) + 1 ≤ ((⊤ : ENat) : WithTop ENat))).clm_apply
      contDiffAt_const
  have hcoord (i : Fin n) : ContDiff ℝ 2 (fun t : Amb n => t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hcoord _).contDiffAt.comp p hf).neg.mul ((hcoord _).contDiffAt.comp p hd)).add
    (((hcoord _).contDiffAt.comp p hf).mul ((hcoord _).contDiffAt.comp p hd))

/-- Uniform jets of the local multiplier over a fixed compact physical chart. -/
theorem column_jet_bound (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (e : Sph n) (u v : Amb n),
      ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 → ∀ τ j,
      JetAt 2 (fun p => chartColumn p τ j) (e, u, v) M := by
  classical
  let S := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1 / 2) ×ˢ Metric.closedBall (0 : Amb n) (1 / 2))
  have hS : IsCompact S := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hcd (k : RotPlane n × Fin n) : ∀ p ∈ S,
      ContDiffAt ℝ 2 (fun q => chartColumn q k.1 k.2) p := by
    intro p hp
    apply column_contDiffAt
    have hu : ‖p.2.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
    have hv : ‖p.2.2‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
    exact commonPoint_contDiffAt ⟨p.1, hp.1⟩ (hu.trans_lt (by norm_num))
      (hv.trans_lt (by norm_num))
  choose M hM hjet using fun k => JetAt.compact hS (hcd k)
  refine ⟨1 + ∑ k, M k, le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => by linarith [hM k]), ?_⟩
  intro e u v hu hv τ j
  have hp : ((e : Amb n), u, v) ∈ S :=
    ⟨e.property, by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact (hjet (τ,j) _ hp).mono
    ((Finset.single_le_sum (fun k _ => (zero_le_one.trans (hM k))) (Finset.mem_univ (τ,j))).trans
      (le_add_of_nonneg_left zero_le_one))

section Local

variable {L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Fine := (liftAux L D.strength).Grp 0

@[expose] def localExtract (x : Fine D) :
    D.CommonCoords →L[ℝ] Amb n × (Amb n × Amb n) :=
  (0 : D.CommonCoords →L[ℝ] Amb n).prod
    (((LiftFlatScore.siteVector (D.chart.parent x)).comp (fst ℝ _ _)).prod
      ((LiftFlatScore.siteVector x).comp (snd ℝ _ _)))

theorem localExtract_apply (x : Fine D) (p : D.CommonCoords) :
    localExtract D x p = (0, coordinatesAt p.1 (D.chart.parent x), coordinatesAt p.2 x) := by
  simp only [localExtract, prod_apply, comp_apply, zero_apply]
  congr 2 <;> ext i <;> simp [coordinatesAt]

theorem localExtract_norm (x : Fine D) : ‖localExtract D x‖ ≤ n := by
  apply opNorm_le_bound _ (Nat.cast_nonneg n)
  intro p
  change max ‖(0 : Amb n)‖ (max ‖LiftFlatScore.siteVector (D.chart.parent x) p.1‖
    ‖LiftFlatScore.siteVector x p.2‖) ≤ _
  rw [norm_zero]
  apply max_le
  · positivity
  · apply max_le
    · exact ((LiftFlatScore.siteVector (D.chart.parent x)).le_opNorm p.1).trans
        (mul_le_mul (LiftFlatScore.siteVector_norm (D.chart.parent x))
          (le_max_left ‖p.1‖ ‖p.2‖) (norm_nonneg _) (Nat.cast_nonneg n))
    · exact ((LiftFlatScore.siteVector x).le_opNorm p.2).trans
        (mul_le_mul (LiftFlatScore.siteVector_norm x)
          (le_max_right ‖p.1‖ ‖p.2‖) (norm_nonneg _) (Nat.cast_nonneg n))

@[expose] def columnFun (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n)
    (p : D.CommonCoords) : ℝ :=
  chartColumn (e, spinNoise D.strength • coordinatesAt p.1 (D.chart.parent x.1),
    spinNoise D.strength • coordinatesAt p.2 x.1) x.2 j

@[expose] def columnConst (e : Sph n) (τ : RotPlane n) (j : Fin n) : ℝ :=
  chartColumn (e, 0, 0) τ j

@[expose] def columnSlope (e : Sph n) (τ : RotPlane n) (j : Fin n) :
    (Amb n × (Amb n × Amb n)) →L[ℝ] ℝ :=
  fderiv ℝ (fun q => chartColumn q τ j) (e, 0, 0)

@[expose] def columnLin (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  ∑ k : Fin n, C (columnSlope e x.2 j (0, 0, EuclideanSpace.single k 1)) *
      X (Sum.inl (x.1, k)) +
  ∑ k : Fin n, C (columnSlope e x.2 j (0, EuclideanSpace.single k 1, 0)) *
      X (Sum.inr (D.chart.parent x.1, k))

theorem columnLin_degree (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n) :
    (columnLin D e x j).totalDegree ≤ 1 := by
  unfold columnLin
  refine totalDegree_add _ _ |>.trans ?_
  apply max_le <;> apply degree_sum_le <;> intro i hi <;>
    exact (degree_C_mul_le _ _).trans (by simp)

theorem columnLin_eval (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n)
    (p : D.CommonCoords) :
    D.evalCommon (columnLin D e x j) p = columnSlope e x.2 j (localExtract D x.1 p) := by
  classical
  let U := columnSlope e x.2 j
  have hsum : localExtract D x.1 p =
      (∑ k : Fin n, p.2 (x.1, k) •
        ((0 : Amb n), (0 : Amb n), EuclideanSpace.single k 1)) +
      ∑ k : Fin n, p.1 (D.chart.parent x.1, k) •
        ((0 : Amb n), EuclideanSpace.single k 1, (0 : Amb n)) := by
    rw [localExtract_apply]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum, Prod.smul_mk,
          smul_zero, Finset.sum_const_zero, zero_add]
        ext i
        simp [coordinatesAt, Pi.single_apply]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk,
          smul_zero, Finset.sum_const_zero, add_zero]
        ext i
        simp [coordinatesAt, Pi.single_apply]
  rw [hsum]
  change _ = U _
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  simp only [LiftStepData.evalCommon, columnLin, map_add, map_sum, map_mul, eval_C, eval_X,
    Sum.elim_inl, Sum.elim_inr, U]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

theorem columnLin_norm (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n)
    (M : ℝ) (hM : 0 ≤ M) (h : ‖columnSlope e x.2 j‖ ≤ M)
    (w : D.InputCoord ⊕ D.OutputCoord → ℝ) (hw : ∀ i, 0 ≤ w i) (A : ℝ)
    (_hA : 0 ≤ A) (hwi : ∀ k, w (Sum.inl (x.1, k)) ≤ A)
    (hwo : ∀ k, w (Sum.inr (D.chart.parent x.1, k)) ≤ A) :
    liftPolyNorm w (columnLin D e x j) ≤ 2 * n * M * A := by
  classical
  have hco (k : Fin n) : |columnSlope e x.2 j (0, 0, EuclideanSpace.single k 1)| ≤ M := by
    have hh := (columnSlope e x.2 j).le_opNorm (0, 0, EuclideanSpace.single k 1)
    simpa using hh.trans (by simpa using h)
  have hci (k : Fin n) : |columnSlope e x.2 j (0, EuclideanSpace.single k 1, 0)| ≤ M := by
    have hh := (columnSlope e x.2 j).le_opNorm (0, EuclideanSpace.single k 1, 0)
    simpa using hh.trans (by simpa using h)
  unfold columnLin
  refine (polyNorm_add w hw _ _).trans ?_
  apply le_trans (add_le_add (polyNorm_sum w hw _ _) (polyNorm_sum w hw _ _))
  have hterm (c : ℝ) (i : D.InputCoord ⊕ D.OutputCoord) (hc : |c| ≤ M) (hi : w i ≤ A) :
      liftPolyNorm w (C c * X i) ≤ M * A := by
    refine (polyNorm_C_mul_le w hw _ _).trans ?_
    rw [polyNorm_X]
    exact mul_le_mul hc hi (hw i) hM
  calc
    _ ≤ (∑ _ : Fin n, M * A) + ∑ _ : Fin n, M * A :=
      add_le_add (Finset.sum_le_sum fun k _ => hterm _ _ (hco k) (hwi k))
        (Finset.sum_le_sum fun k _ => hterm _ _ (hci k) (hwo k))
    _ = _ := by simp; ring

/-- The local multiplier, its affine part, and its second-order two-jet remainder. -/
theorem column_taylor (e : Sph n) (x : LiftLabel (Fine D) n) (j : Fin n)
    (M R : ℝ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      JetAt 2 (fun p => chartColumn p x.2 j) (e, u, v) M)
    (hg : 0 ≤ spinNoise D.strength) (hsmall : spinNoise D.strength * n * R ≤ 1 / 2)
    (p : D.CommonCoords) (hp : ‖p‖ ≤ R) :
    let g := spinNoise D.strength
    JetAt 2 (columnFun D e x j) p M ∧
    JetAt 2 (fun _ => columnConst e x.2 j) p M ∧
    JetAt 2 (fun q => D.evalCommon (columnLin D e x j) q) p (M * n * R) ∧
    JetAt 2 (fun q => columnFun D e x j q - columnConst e x.2 j -
      g * D.evalCommon (columnLin D e x j) q) p (M * n ^ 2 * g ^ 2 * R ^ 2) := by
  dsimp only
  let g := spinNoise D.strength
  let U := localExtract D x.1
  let a : Amb n × (Amb n × Amb n) := (e, 0, 0)
  let f := fun q => chartColumn q x.2 j
  let F := columnFun D e x j
  have hform (q : D.CommonCoords) : F q = f (a + (g • U) q) := by
    simp [F, columnFun, f, a, U, localExtract_apply, g]
  have hn : ‖g • U‖ ≤ g * n := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (localExtract_norm D _) hg
  have hng : ‖g • U‖ ≤ 1 := by
    have h' := le_mul_of_one_le_right (mul_nonneg hg (Nat.cast_nonneg n)) hR
    linarith
  have hj (q : D.CommonCoords) (hq : ‖q‖ ≤ R) : JetAt 2 f (a + (g • U) q) M := by
    have hh := ((g • U).le_opNorm q).trans
      (mul_le_mul hn hq (norm_nonneg _) (by positivity))
    have hh' : ‖g • coordinatesAt q.1 (D.chart.parent x.1)‖ ≤ 1 / 2 ∧
        ‖g • coordinatesAt q.2 x.1‖ ≤ 1 / 2 := by
      rw [smul_apply, show U = localExtract D x.1 from rfl, localExtract_apply] at hh
      change max ‖g • (0 : Amb n)‖
        (max ‖g • coordinatesAt q.1 (D.chart.parent x.1)‖ ‖g • coordinatesAt q.2 x.1‖) ≤ _ at hh
      exact max_le_iff.mp ((le_max_right _ _).trans (hh.trans hsmall))
    have he : a + (g • U) q = ((e : Amb n), g • coordinatesAt q.1 (D.chart.parent x.1),
        g • coordinatesAt q.2 x.1) := by simp [a, U, localExtract_apply]
    rw [he]
    exact hjet _ _ hh'.1 hh'.2
  have hF (q : D.CommonCoords) (hq : ‖q‖ ≤ R) : JetAt 2 F q M := by
    have h := JetAt.affine (g • U) a (hj q hq)
    simp only [max_eq_left hng, one_pow, mul_one] at h
    exact h.congr (Filter.Eventually.of_forall hform)
  have hD (q : D.CommonCoords) (hq : ‖q‖ ≤ R) :
      ‖iteratedFDeriv ℝ 2 F q‖ ≤ M * (g * n) ^ 2 := by
    rw [show F = fun q => f (a + (g • U) q) from funext hform]
    exact (norm_jet_affine (g • U) a q 2 (hj q hq).smooth).trans
      (mul_le_mul ((hj q hq).norm_le 2 le_rfl)
        (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity) (by linarith))
  have hz := hjet 0 0 (by simp) (by simp)
  have hconst : |columnConst e x.2 j| ≤ M := by
    simpa [columnConst, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hz.norm_le 0 (by omega)
  have hsl : ‖columnSlope e x.2 j‖ ≤ M := by
    simpa [columnSlope, norm_iteratedFDeriv_one] using hz.norm_le 1 (by omega)
  have hL : JetAt 2 (fun q => D.evalCommon (columnLin D e x j) q) p (M * n * R) := by
    have hh := JetAt.linear (r := 2) ((columnSlope e x.2 j).comp U) p
    refine (hh.mono ?_).congr (Filter.Eventually.of_forall fun q => columnLin_eval D e x j q)
    exact (mul_le_mul ((opNorm_comp_le _ _).trans
      (mul_le_mul hsl (localExtract_norm D _) (norm_nonneg _) (by linarith)))
      (max_le hR hp) (by positivity) (by positivity))
  have hbase : F 0 = columnConst e x.2 j := by simp [hform, a, f, columnConst]
  have hder : fderiv ℝ F 0 = g • (columnSlope e x.2 j).comp U := by
    have hd := hz.smooth.differentiableAt (by norm_num)
    have hd' : HasFDerivAt f (columnSlope e x.2 j) (a + (g • U) 0) := by
      simpa [a, f, columnSlope] using hd.hasFDerivAt
    have hcomp := hd'.comp 0 ((g • U).hasFDerivAt.const_add a)
    have he : F = fun q => f (a + (g • U) q) := funext hform
    rw [he]
    change fderiv ℝ (f ∘ fun q => a + (g • U) q) 0 = _
    rw [hcomp.fderiv]
    apply ContinuousLinearMap.ext
    intro q
    simp only [comp_apply, smul_apply, map_smul]
  have hr := affine_remainder_jet hR (A := M * (g * n) ^ 2) (by positivity)
    (fun q hq => by
      have hh : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
      exact ⟨(hF q hh).smooth, hD q hh⟩) hp
  refine ⟨hF p hp, (JetAt.const 2 _ p).mono hconst, hL, ?_⟩
  have he (q : D.CommonCoords) :
      F q - columnConst e x.2 j - g * D.evalCommon (columnLin D e x j) q =
        F q - F 0 - fderiv ℝ F 0 q := by
    rw [hbase, hder, columnLin_eval]
    rfl
  exact (hr.mono (by dsimp [g]; ring_nf; rfl)).congr (Filter.Eventually.of_forall he)

end Local

end
end SigmaModel.LiftVelocity


