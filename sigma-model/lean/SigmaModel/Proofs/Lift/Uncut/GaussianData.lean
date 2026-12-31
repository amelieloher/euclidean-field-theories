module

public import SigmaModel.Proofs.Lift.Uncut.Quadratic
public import SigmaModel.Proofs.Lift.Flat.Matrix
public import SigmaModel.Proofs.Lift.Chart.Scales
public import SigmaModel.Proofs.Lift.InverseSource.Frame
public import SigmaModel.Proofs.Lift.InverseSource.Spectrum
public import SigmaModel.Proofs.Lift.InverseSource.CovarianceMatrix
public import SigmaModel.Proofs.Tools.AngleGrowth.Factor

/-! Logarithmic jet bounds on the Gaussian data in the common frame,
L3872–L3873, L3883–L3888, L3952–L3967 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftInverseSource LiftGaussianCompareAnalysis
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory

noncomputable section

variable {n L : ℕ} [NeZero L]

abbrev InputCoord (D : LiftStepData n L) := LiftChart.Coord (Fine D) n
abbrev OutputCoord (D : LiftStepData n L) := LiftChart.Coord (Coarse D) n

@[expose] def commonPrecision (D : LiftStepData n L) (e : Sph n)
    (w : OutputCoord D → ℝ) : Matrix (InputCoord D) (InputCoord D) ℝ :=
  let V := D.chart.outputAt e w
  let R := D.chart.commonFrame e V
  Rᵀ * D.chart.precision V * R

@[expose] def commonLinear (D : LiftStepData n L) (e : Sph n)
    (w : OutputCoord D → ℝ) : InputCoord D → ℝ :=
  let V := D.chart.outputAt e w
  (D.chart.commonFrame e V)ᵀ *ᵥ D.chart.drift V

@[expose] def commonCov (D : LiftStepData n L) (e : Sph n)
    (w : OutputCoord D → ℝ) : Matrix (InputCoord D) (InputCoord D) ℝ :=
  liftGaussianCov (Real.log D.strength) D.upper (commonPrecision D e w)

@[expose] def commonMean (D : LiftStepData n L) (e : Sph n)
    (w : OutputCoord D → ℝ) : InputCoord D → ℝ :=
  liftGaussianMean (commonCov D e w) (commonLinear D e w)

private theorem slice_jet {X Y V : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {f : X → V} {x : X} {B : ℝ}
    (h : LiftFlatScore.JetAt r (fun p : X × Y => f p.1) (x,0) B) :
    LiftFlatScore.JetAt r f x B := by
  let L := ContinuousLinearMap.inl ℝ X Y
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change max ‖x‖ ‖(0:Y)‖ ≤ 1 * ‖x‖
    rw [norm_zero, max_eq_left (norm_nonneg _), one_mul]
  have hh := LiftFlatScore.JetAt.affine L 0 (x := x)
    (by simpa [L] using h : LiftFlatScore.JetAt r (fun p : X × Y => f p.1) (0+L x) B)
  simpa [L, max_eq_left hL] using hh

private theorem tangent_axis_jet (D : LiftStepData n L) (e : Sph n)
    (i : InputCoord D) {r : ℕ} {p : D.CommonCoords} {A : ℝ}
    (h : LiftFlatScore.JetAt r (fun u => shortestRotation (e : Amb n)
      (D.chart.outputAt e u.1 (D.chart.parent i.1) : Amb n)) p A) :
    LiftFlatScore.JetAt r (fun u => shortestRotation (e : Amb n)
      (D.chart.outputAt e u.1 (D.chart.parent i.1) : Amb n)
      (spinProj e (EuclideanSpace.single i.2 1))) p A := by
  let t := spinProj e (EuclideanSpace.single i.2 1)
  have ht : ‖t‖ ≤ 1 := (show ‖projection e (EuclideanSpace.single i.2 1)‖ ≤ 1 from
    (projection e).le_opNorm _ |>.trans (by simpa using projection_norm e))
  let L := ContinuousLinearMap.apply ℝ (Amb n) t
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun R =>
    (R.le_opNorm t).trans (by simpa only [mul_one, one_mul] using
      mul_le_mul_of_nonneg_left ht (norm_nonneg R))
  exact (h.map L).mono (mul_le_of_le_one_left h.nonneg hL)

private theorem precision_entry_bound {I : Type} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hH : MatrixInSpectralInterval c C H) (i j : I) : ‖H i j‖ ≤ C := by
  have h := (matrixOperator_spectrum hc hcC hH).1
  have he : matrixOperator H (EuclideanSpace.single j 1) i = H i j := by
    rw [matrixOperator_apply]
    change (H *ᵥ Pi.single j 1) i = H i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← he]
  exact (PiLp.norm_apply_le (matrixOperator H (EuclideanSpace.single j 1)) i).trans
    (((matrixOperator H).le_opNorm _).trans (by simpa using h))

/-- The precision in the fixed common frame has only logarithmic jet costs. -/
theorem commonPrecision_jets (n L r : ℕ) [NeZero L]
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (D : LiftStepData n L), ChartReady D →
      D.grid.IsRegular A → D.grid = ordinaryGrid φ L → IsForm F D.form →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n) w, ‖w‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonPrecision D e) w (K * Real.log D.strength^80) := by
  obtain ⟨B, hB, hparent⟩ := parent_data n r
  let K := 1 + C + (2*max F.upper 0 + 4*(L:ℝ)^2)*(2^r*B*B+1)
  have hK : 1 ≤ K := by
    dsimp [K]
    have := hc.trans_le hcC
    linarith [show 0 ≤ (2*max F.upper 0 + 4*(L:ℝ)^2)*(2^r*B*B+1) by positivity]
  refine ⟨K, hK, ?_⟩
  intro D hb hg hgrid hform hspec e w hw
  have hs := hb.hs
  let p : D.CommonCoords := (w,0)
  obtain ⟨hcoh, hdat⟩ := hparent L D hb e p hw
  have hCpos := hc.trans_le hcC
  have hcoef x y : ‖(D.chart.kinetic + D.chart.avgᵀ * D.chart.avg) x y‖ ≤
      (2*max F.upper 0 + 4*(L:ℝ)^2) * Real.log D.strength^80 := by
    have hprod : ‖(D.chart.avgᵀ * D.chart.avg) x y‖ ≤ (Fintype.card (Coarse D) : ℝ) := by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j : Coarse D, (1:ℝ) := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Matrix.transpose_apply]
          simpa using mul_le_mul (avg_entry_bound D hg hgrid j x)
            (avg_entry_bound D hg hgrid j y) (norm_nonneg _) zero_le_one
        _ = _ := by simp
    refine (norm_add_le _ _).trans ?_
    have h := (hprod.trans (blocks_card_bound L hs))
    rw [add_mul]
    exact add_le_add ((kinetic_entry_bound D hform x y).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))) h
  have hentry i j : LiftFlatScore.JetAt r
      (fun u : D.CommonCoords => commonPrecision D e u.1 i j) p
        (K * Real.log D.strength^80) := by
    let t (i : InputCoord D) := spinProj e (EuclideanSpace.single i.2 1)
    have ht (i : InputCoord D) : ‖t i‖ ≤ 1 :=
      (projection e).le_opNorm _ |>.trans (by simpa [t] using projection_norm e)
    have htij : ‖inner ℝ (t i) (t j)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (by simpa using mul_le_mul (ht i) (ht j) (norm_nonneg _) zero_le_one)
    have hrot (k : InputCoord D) := tangent_axis_jet D e k ((hdat (D.chart.parent k.1)).2.2)
    have hdiff := ((hrot i).inner (hrot j)).sub
      ((LiftFlatScore.JetAt.const r (inner ℝ (t i) (t j)) p).mono htij)
    let a := (D.chart.kinetic + D.chart.avgᵀ * D.chart.avg) i.1 j.1
    let f := fun u : D.CommonCoords => a *
      (inner ℝ (shortestRotation e (D.chart.outputAt e u.1 (D.chart.parent i.1)) (t i))
        (shortestRotation e (D.chart.outputAt e u.1 (D.chart.parent j.1)) (t j)) -
        inner ℝ (t i) (t j)) + D.chart.flatPrecision e D.chart.kinetic i j
    have hbase : ‖D.chart.flatPrecision e D.chart.kinetic i j‖ ≤ C :=
      precision_entry_bound hc hcC (hspec (fun _ => e)) i j
    have hj := ((hdiff.smul a).mono (mul_le_mul_of_nonneg_right (hcoef i.1 j.1)
      hdiff.nonneg)).add ((LiftFlatScore.JetAt.const r
        (D.chart.flatPrecision e D.chart.kinetic i j) p).mono hbase)
    have hf : LiftFlatScore.JetAt r f p _ := hj
    refine (hf.congr ((coherent_at D hcoh).mono fun u hu => ?_)).mono ?_
    · have hh := LiftFlatLinear.precision_entry D.chart e (D.chart.outputAt e u.1)
        (fun x => by
          have hh := hu (D.chart.parent x)
          rw [modelParent_eq D (zero_lt_one.trans_le hs) hh.le]
          exact lt_trans (by norm_num) (modelParent_positive D hh))
        D.chart.kinetic i j
      simp only [sub_self, zero_mul, add_zero, Matrix.sub_apply] at hh
      exact sub_eq_iff_eq_add.mp hh
    · dsimp [K]
      have hpow := one_le_pow₀ hs (n := 80)
      nlinarith [mul_le_mul_of_nonneg_left hpow hCpos.le]
  have hh := SpinAuxPotential.jet_pi (by positivity : 0 ≤ K*Real.log D.strength^80)
    (fun i => SpinAuxPotential.jet_pi (by positivity) (hentry i))
  exact slice_jet hh

private theorem commonLinear_formula (D : LiftStepData n L) (e : Sph n)
    (p : D.CommonCoords) (i : InputCoord D) {F : FormClass} (hform : IsForm F D.form)
    (hs : 1 ≤ Real.log D.strength) (hb : 0 < D.strength) (hcoh : coherent D e p) :
    commonLinear D e p.1 i = radius D *
      ∑ y : Fine D, D.chart.kinetic i.1 y *
        inner ℝ (shortestRotation e (D.chart.outputAt e p.1 (D.chart.parent i.1))
          (spinProj e (EuclideanSpace.single i.2 1)))
          (parentOffset D e (D.chart.parent y) p) := by
  classical
  let V := D.chart.outputAt e p.1
  let t := spinProj e (EuclideanSpace.single i.2 1)
  let a := shortestRotation e (V (D.chart.parent i.1)) t
  have hh := LiftFlatLinear.drift_entry D.chart e V (fun x => by
    have hh := hcoh (D.chart.parent x)
    change -1 < inner ℝ (e : Amb n) (D.chart.outputAt e p.1 (D.chart.parent x) : Amb n)
    rw [modelParent_eq D (zero_lt_one.trans_le hs) hh.le]
    exact lt_trans (by norm_num) (modelParent_positive D hh)) 0 p.1 i
  have hz : D.chart.flatDrift e 0 p.1 = 0 := by
    have h0 : (Matrix.of (spinCovCoords n (0 : Matrix (Fine D) (Fine D) ℝ))) = 0 := by
      ext i j
      change (if i.2 = j.2 then (0:ℝ) else 0) = 0
      split <;> rfl
    unfold LiftChart.flatDrift
    rw [h0, Matrix.zero_mulVec, Matrix.mulVec_zero]
  rw [hz, sub_zero] at hh
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hh
  change commonLinear D e p.1 i =
    (spinNoise D.strength)⁻¹ * ∑ y : Fine D, D.chart.kinetic i.1 y *
      inner ℝ a (V (D.chart.parent y) : Amb n) at hh
  have hrow : ∑ y : Fine D, D.chart.kinetic i.1 y = 0 :=
    fold_actionKernel_zero_row ((liftAux L D.strength).per 0) hform (by linarith) i.1
  have hV (y : Fine D) : (V (D.chart.parent y) : Amb n) =
      (e : Amb n) + scale D • parentOffset D e (D.chart.parent y) p := by
    rw [show V = D.chart.outputAt e p.1 from rfl,
      modelParent_eq D (zero_lt_one.trans_le hs) (hcoh _).le]
    exact modelParent_form D (hcoh _).le
  rw [hh]
  simp_rw [hV, inner_add_right, real_inner_smul_right, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hrow, zero_mul, zero_add]
  have hsum : ∑ y : Fine D, D.chart.kinetic i.1 y *
      (scale D * inner ℝ a (parentOffset D e (D.chart.parent y) p)) =
      scale D * ∑ y : Fine D, D.chart.kinetic i.1 y *
        inner ℝ a (parentOffset D e (D.chart.parent y) p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hsum, ← mul_assoc]
  have hnoise : spinNoise D.strength ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hb).ne'
  simp only [scale, ← mul_assoc, inv_mul_cancel₀ hnoise, one_mul]
  rfl

/-- The zero mass of the kinetic matrix cancels the inverse noise scale in
the drift before any parameter differentiation. -/
theorem commonLinear_jets (n L r : ℕ) [NeZero L] (F : FormClass) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : LiftStepData n L),
      ChartReady D → IsForm F D.form →
      ∀ e w, ‖w‖ ≤ radius D →
        LiftFlatScore.JetAt r (commonLinear D e) w (K * Real.log D.strength^140) := by
  obtain ⟨B, hB, hparent⟩ := parent_data n r
  let K := 1 + 4*(L:ℝ)^2*(2*max F.upper 0)*(2^r*B*B)
  refine ⟨K, le_add_of_nonneg_right (by positivity), ?_⟩
  intro D hb hform e w hw
  have hs := hb.hs
  let p : D.CommonCoords := (w,0)
  obtain ⟨hcoh, hdat⟩ := hparent L D hb e p hw
  have hbpos := hb.positive
  have hentry (i : InputCoord D) : LiftFlatScore.JetAt r
      (fun u : D.CommonCoords => commonLinear D e u.1 i) p
        (K * Real.log D.strength^140) := by
    have hrot := tangent_axis_jet D e i ((hdat (D.chart.parent i.1)).2.2)
    have h (y : Fine D) := ((hrot.inner (hdat (D.chart.parent y)).1).smul
      (D.chart.kinetic i.1 y)).mono (mul_le_mul_of_nonneg_right
        (kinetic_entry_bound D hform i.1 y) (by positivity : 0 ≤ 2^r*B*B))
    have hh := (LiftFlatScore.JetAt.sum Finset.univ fun y _ => h y).smul (radius D)
    simp only [smul_eq_mul] at hh
    refine (hh.congr ((coherent_at D hcoh).mono fun u hu =>
      commonLinear_formula D e u i hform hs hbpos hu)).mono ?_
    rw [Real.norm_of_nonneg (by unfold radius; positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ radius D * (4*(L:ℝ)^2*Real.log D.strength^80 *
          (2*max F.upper 0 * (2^r*B*B))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sites_card_bound L hs) (by positivity))
          (by unfold radius; positivity)
      _ = (4*(L:ℝ)^2*(2*max F.upper 0)*(2^r*B*B)) * Real.log D.strength^140 := by
        dsimp [radius]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact slice_jet (SpinAuxPotential.jet_pi (by positivity) hentry)

/-- Spectral bounds on the common-frame precision on the enlarged box. -/
theorem commonPrecision_spectrum (n : ℕ) :
    ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L),
      ChartReady D → ∀ e w, ‖w‖ ≤ radius D →
      ∀ c C, (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
        MatrixInSpectralInterval c C (commonPrecision D e w) := by
  obtain ⟨B, hB, hparent⟩ := parent_data n 0
  intro L _ D hb e w hw c C h
  obtain ⟨hc, _⟩ := hparent L D hb e (w,0) hw
  have hs := hb.hs
  let V := D.chart.outputAt e w
  have hanti (x : Fine D) : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) := by
    have hh := hc (D.chart.parent x)
    change -1 < inner ℝ (e : Amb n) (D.chart.outputAt e ((w,0) : D.CommonCoords).1
      (D.chart.parent x) : Amb n)
    rw [modelParent_eq D (zero_lt_one.trans_le hs) hh.le]
    exact lt_trans (by norm_num) (modelParent_positive D hh)
  let : DecidableEq ((liftAux L D.strength).Grp 0) := Classical.decEq _
  exact spectral_conjugate _ _ (commonFrame_orthogonal D.chart e V hanti).1 (h V)

private theorem matrix_entry_jet {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {p : E} {H : E → I → I → ℝ} {B : ℝ}
    (h : LiftFlatScore.JetAt r H p B) (i j : I) :
    LiftFlatScore.JetAt r (fun u => H u i j) p B := by
  let P : (I → I → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (I → I → ℝ) →L[ℝ] (I → ℝ))
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul]
    exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  exact (h.map P).mono (mul_le_of_le_one_left h.nonneg hP)

private theorem vector_entry_jet {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {p : E} {m : E → I → ℝ} {B : ℝ}
    (h : LiftFlatScore.JetAt r m p B) (i : I) :
    LiftFlatScore.JetAt r (fun u => m u i) p B := by
  let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul]
    exact norm_le_pi_norm A i
  exact (h.map P).mono (mul_le_of_le_one_left h.nonneg hP)

/-- Entrywise covariance jets are uniform in the degree of the polynomial. -/
theorem covariance_jet_bound (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] (s T : ℝ) (H : E → Matrix I I ℝ)
      (w : E), 1 ≤ T → MatrixInSpectralInterval c C (H w) →
      LiftFlatScore.JetAt r H w T →
      LiftFlatScore.JetAt r (fun y => liftGaussianCov s C (H y)) w
        (K * ((Fintype.card I : ℝ)^2*T)^(r+1)) := by
  obtain ⟨K, hK, hcmp⟩ := covariance_matrix_compare c C hc hcC r
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨2*K+c⁻¹, by positivity, ?_⟩
  intro I E _ _ _ _ _ s T H w hT hspec h
  have hN : 1 ≤ (Fintype.card I : ℝ)^2*T :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Fintype.card_pos)) hT
  have hconst : LiftFlatScore.JetAt r (fun _ : E => H w) w T :=
    (LiftFlatScore.JetAt.const r (H w) w).mono (by simpa using h.norm_le 0 (Nat.zero_le _))
  have hδ := (h.sub hconst).mono (show T+T ≤ 2*T by ring_nf; exact le_rfl)
  have hj := hcmp s T (2*T) H (fun _ => H w) w hT hspec hspec h hconst hδ
  have hsp := covariance_spectrum hc hcC (H w) hspec s
  have hcC' : C⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcC
  have hP : ‖liftGaussianCov s C (H w)‖ ≤ c⁻¹ :=
    Matrix.norm_le_iff (inv_nonneg.mpr hc.le) |>.mpr
      (fun i j => precision_entry_bound (inv_pos.mpr hC) hcC' hsp i j)
  have hh := hj.add ((LiftFlatScore.JetAt.const r (liftGaussianCov s C (H w)) w).mono hP)
  refine (hh.congr (Eventually.of_forall fun y => by simp)).mono ?_
  calc
    _ = 2*K*((Fintype.card I : ℝ)^2*T)^(r+1)+c⁻¹ := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (inv_nonneg.mpr hc.le) (one_le_pow₀ hN))

private theorem mean_jet_bound {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {w : E}
    {P : E → Matrix I I ℝ} {l : E → I → ℝ} {A B : ℝ}
    (hP : LiftFlatScore.JetAt r P w A) (hl : LiftFlatScore.JetAt r l w B) :
    LiftFlatScore.JetAt r (fun y => liftGaussianMean (P y) (l y)) w
      ((Fintype.card I : ℝ)*2^r*A*B) := by
  refine SpinAuxPotential.jet_pi (by positivity [hP.nonneg, hl.nonneg]) fun i => ?_
  have h := (LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
    (matrix_entry_jet hP i j).mul (vector_entry_jet hl j)).smul (-1)
  simp only [norm_neg, norm_one, one_mul, neg_smul, one_smul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine (h.congr (Eventually.of_forall fun y => by
    simp [liftGaussianMean, Matrix.mulVec, dotProduct])).mono ?_
  ring_nf
  exact le_rfl

/-- A common logarithmic jet budget for the Gaussian covariance factor and mean. -/
theorem gaussian_data_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K : ℝ, ∃ M : ℕ, 1 ≤ K ∧
      ∀ (D : LiftStepData n L), ChartReady D →
      D.grid.IsRegular A → D.grid = ordinaryGrid φ L → IsForm F D.form →
      D.upper = C → (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e w, ‖w‖ ≤ radius D →
        let P := commonCov D e
        let R := fun y => Tools.gaussianSampleFactor c⁻¹ (P y)
        LiftFlatScore.JetAt r (commonMean D e) w (K * Real.log D.strength^M) ∧
        LiftFlatScore.JetAt r R w (K * Real.log D.strength^M) ∧
        (stdGaussian (EuclideanSpace ℝ (InputCoord D))).map (R w) = gaussianCoords 0 (P w) := by
  obtain ⟨H, hH, hprec⟩ := commonPrecision_jets n L r φ A F c C hc hcC
  obtain ⟨B, hB, hlinear⟩ := commonLinear_jets n L r F
  have hspec := commonPrecision_spectrum n
  obtain ⟨J, hJ, hcov⟩ := covariance_jet_bound c C hc hcC r
  have hC := hc.trans_le hcC
  have hci : 0 < C⁻¹ := inv_pos.mpr hC
  have hinv : C⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcC
  obtain ⟨G, hG, hfactor⟩ := Tools.gaussianSampleFactor_matrix_jet hci hinv r
  let N := 1 + 4*(L:ℝ)^2*n
  let eP := 240*(r+1)
  let Kp := 1+J*(N^2*H)^(r+1)
  let Kmean := N*2^r*Kp*B
  let Kr := G*(N^2*Kp)^r
  let K := 1+Kmean+Kr
  let eM := 80+eP+140
  let eR := (160+eP)*r
  let M := max eM eR
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hKp : 1 ≤ Kp := le_add_of_nonneg_right (by positivity)
  have hKmean : 0 ≤ Kmean := by dsimp [Kmean]; positivity
  have hKr : 0 ≤ Kr := by dsimp [Kr]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, M, hK, ?_⟩
  intro D hb hg hgrid hform hupper hspec' e w hw
  let : Nonempty (InputCoord D) := ⟨(0, ⟨0, by omega⟩)⟩
  let s := Real.log D.strength
  have hs : 1 ≤ s := hb.hs
  have hcard : (Fintype.card (InputCoord D) : ℝ) ≤ N*s^80 :=
    (LiftChartBounds.aux_card_le n L hs).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hHj := hprec D hb hg hgrid hform hspec' e w hw
  have hHspec := hspec L D hb e w hw c C hspec'
  have hPspec : MatrixInSpectralInterval C⁻¹ c⁻¹ (commonCov D e w) := by
    rw [commonCov, hupper]
    exact covariance_spectrum hc hcC _ hHspec _
  let P := commonCov D e
  have hP : LiftFlatScore.JetAt r P w (Kp*s^eP) := by
    have hh := hcov s (H*s^80) (commonPrecision D e) w
      (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hs)) hHspec hHj
    refine (hh.congr (Eventually.of_forall fun y => by
      change liftGaussianCov (Real.log D.strength) D.upper (commonPrecision D e y) = _
      rw [hupper])).mono ?_
    calc
      _ ≤ J*((N*s^80)^2*(H*s^80))^(r+1) := by gcongr
      _ = J*(N^2*H)^(r+1)*s^eP := by dsimp [eP]; simp only [mul_pow, pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hlin := hlinear D hb hform e w hw
  have hm := mean_jet_bound hP hlin
  have hm' : LiftFlatScore.JetAt r (commonMean D e) w (Kmean*s^eM) := by
    refine hm.mono ?_
    calc
      _ ≤ (N*s^80)*2^r*(Kp*s^eP)*(B*s^140) := by gcongr
      _ = _ := by dsimp [Kmean, eM]; rw [pow_add, pow_add]; ring
  have hr := hfactor P w (Kp*s^eP) (one_le_mul_of_one_le_of_one_le hKp (one_le_pow₀ hs))
    hPspec hP
  have hr' : LiftFlatScore.JetAt r (fun y => Tools.gaussianSampleFactor c⁻¹ (P y)) w
      (Kr*s^eR) := by
    refine hr.mono ?_
    calc
      _ ≤ G*(((N*s^80)^2)*(Kp*s^eP))^r := by gcongr
      _ = _ := by dsimp [Kr, eR]; simp only [mul_pow, pow_add, pow_mul]; ring
  exact ⟨hm'.mono (mul_le_mul (by dsimp [K]; linarith)
      (pow_le_pow_right₀ hs (le_max_left _ _)) (by positivity) (by linarith)),
    hr'.mono (mul_le_mul (by dsimp [K]; linarith)
      (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity) (by linarith)),
    Tools.gaussianSampleFactor_law hci hinv hPspec⟩

end

end SigmaModel.LiftUncutSmoothProof

