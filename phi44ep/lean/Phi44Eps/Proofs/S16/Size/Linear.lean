module

public import Phi44Eps.Statements.S16.Size
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Covariance
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Size.Tails

/-!
# Lemma 16.2(ii): linear functions of the spins and of the observation

Paper `paper/phi44eps.tex`, lines 6096 and 6101, proof line 6117. The norms in `L^m` follow from the exponential moments `spin_exp` and `eta_exp` for all multiples of `f`. For `R ≤ R_max` the quadratic forms
are bounded by Schur's test with the row sums `O(R^α)`, and for `f = K_R^{1/2} δ_x` by the kernels `K_R^{1/2} G_R` and `K_R^{1/2} Ξ_R K_R^{1/2}` at zero.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix MatrixOrder Topology

namespace Phi44Eps.Proofs

namespace NaturalSize

/-- A statement with constants `D_m`, from two statements with one constant. -/
theorem forObsSettingsMoments_of {P P' : (c₁ C : ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop} {Q : (c₁ : ℝ) → (C : ℝ → ℝ) → ObsModel → (gbar Rmax : ℝ) → Prop}
    (hP : ForObsSettings P) (hP' : ForObsSettings P')
    (h : ∀ c₁ C C' : ℝ, 0 < c₁ → c₁ ≤ 1 / 8 → 0 < C → 0 < C' → ∃ D : ℝ → ℝ, (∀ m, 0 < D m) ∧ ∀ (M : ObsModel) (gbar Rmax : ℝ), M.IsAdmissible → 2 ≤ M.s₀ → 4 * M.s₀ < Rmax →
      P c₁ C M gbar Rmax → P' c₁ C' M gbar Rmax → Q c₁ D M gbar Rmax) : ForObsSettingsMoments Q := fun K => by
  filter_upwards [hP K, hP' K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with c₁ ⟨C, hC, g₀, hg₀, H⟩ ⟨C', hC', g₀', hg₀', H'⟩ hc₁
  obtain ⟨D, hD, hQ⟩ := h c₁ C C' hc₁.1 hc₁.2.le hC hC'
  refine ⟨D, hD, min g₀ g₀', lt_min hg₀ hg₀', ?_⟩
  filter_upwards [H, H', eventually_ge_atTop 2] with Rs ⟨ε₀, hε₀, H⟩ ⟨ε₀', hε₀', H'⟩ hRs
  refine ⟨min (min ε₀ ε₀') (1 / 5), lt_min (lt_min hε₀ hε₀') (by norm_num), fun M gb Rm h1 h2 => ?_⟩
  have h3 (e : ℝ) (he : min (min ε₀ ε₀') (1 / 5) ≤ e) : ObsSetting K Rs e gb Rm M :=
    ⟨h2.ε_pos, h2.ε_le.trans he, h2.good, h2.Rstar_le, h2.gbar_pos, h2.coupling_le, h2.lt_Rmax⟩
  exact hQ M gb Rm (h2.isAdmissible (min_le_right _ _) (by linarith)) (hRs.trans h2.Rstar_le) h2.lt_Rmax
    (H M gb Rm (h1.trans (min_le_left _ _)) (h3 _ ((min_le_left _ _).trans (min_le_left _ _))))
    (H' M gb Rm (h1.trans (min_le_right _ _)) (h3 _ ((min_le_left _ _).trans (min_le_right _ _))))

variable {M : ObsModel}

private theorem absField_smul (t : ℝ) (f : M.Fld) : absField (t • f) = |t| • absField f := funext fun x => abs_mul t (f x)

private theorem quad_smul (A : M.Mat) (t : ℝ) (f : M.Fld) : absField (t • f) ⬝ᵥ (A *ᵥ absField (t • f)) = t ^ 2 * (absField f ⬝ᵥ (A *ᵥ absField f)) := by
  rw [absField_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, abs_mul_abs_self, sq]

private theorem quad_nonneg {A : M.Mat} (hA : ∀ x y, 0 ≤ A x y) (f : M.Fld) : 0 ≤ absField f ⬝ᵥ (A *ᵥ absField f) :=
  sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (sum_nonneg fun y _ => mul_nonneg (hA x y) (abs_nonneg _))

private theorem xi_nonneg (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) (x y : TorusSite M.N) : 0 ≤ M.xi R x y := by
  have hB (x y : TorusSite M.N) : 0 ≤ M.mobility R x y := by
    rw [MobilityBounds.isConv_mobility M R]
    exact (obsMobilityKernel M hM R hR).2.2.2.1 _
  refine add_nonneg (mul_nonneg (inv_nonneg.2 (ObsLaws.θ_pos hM).le) (hB x y)) ?_
  simp only [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (sum_nonneg fun w _ => mul_nonneg (hB x w) (cov_nonneg hM (pos_of_gt hR) w z)) (hB z y)

private theorem spin_centred_eq (hM : M.IsAdmissible) (R : ℝ≥0∞) (h f φ : M.Fld) : f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw R h = f ⬝ᵥ (φ - M.mean R h) := by
  have hμ := isProbabilityMeasure_spinLaw hM R h
  rw [dotProduct_sub]
  congr 1
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => ((integrable_spin hM R h x).integrable one_le_two).const_mul _]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

/-- The first bound of Lemma 16.2(ii), for all admissible data. -/
private theorem spin_norm (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : 0 < R) (h f : M.Fld) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw R h) (.ofReal m) (M.spinLaw R h) ≤ .ofReal (expMoment m * √(absField f ⬝ᵥ (M.cov R *ᵥ absField f))) := by
  simp only [spin_centred_eq hM]
  have hc : Continuous fun φ : M.Fld => f ⬝ᵥ (φ - M.mean R h) := by unfold dotProduct; fun_prop
  refine eLpNorm_le_of_exp hc.aestronglyMeasurable (quad_nonneg (cov_nonneg hM hR) f) hm fun t => ?_
  have h1 := spin_exp hM hR h (t • f)
  simp only [quad_smul, smul_dotProduct, smul_eq_mul] at h1
  exact h1

/-- The second bound of Lemma 16.2(ii), for all admissible data. -/
private theorem eta_norm (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (f : M.Fld) {m : ℝ} (hm : 1 ≤ m) :
    eLpNorm (M.centred R h f) (.ofReal m) (M.etaLaw R h) ≤ .ofReal (expMoment m * √(absField f ⬝ᵥ (M.xi R *ᵥ absField f))) := by
  have hc : Continuous (M.centred R h f) := by
    refine (by unfold dotProduct; fun_prop : Continuous fun η : M.Fld => M.θ⁻¹ * (f ⬝ᵥ (η - fieldMean (M.etaLaw R h)))).congr fun η => (centred_eq hM R h f η).symm
  refine eLpNorm_le_of_exp hc.aestronglyMeasurable (quad_nonneg (xi_nonneg hM hb.lt) f) hm fun t => ?_
  have h1 := eta_exp hM hb (t • f)
  have e (η : M.Fld) : M.centred R h (t • f) η = t * M.centred R h f η := by
    rw [centred_eq hM, centred_eq hM, smul_dotProduct, smul_eq_mul]
    ring
  simp only [quad_smul, e] at h1
  exact h1

/-! ### The quadratic forms for `R ≤ R_max` -/

/-- Schur's test. -/
private theorem schur {A : M.Mat} (hA : MobilityBounds.IsConv A) (h0 : ∀ x, 0 ≤ A x 0) {L : ℝ} (hL : ∑ x, A x 0 ≤ L) (f : M.Fld) : absField f ⬝ᵥ (A *ᵥ absField f) ≤ L * sqNorm f := by
  have hrow (x : TorusSite M.N) : ∑ y, |A x y| ≤ L := by
    rw [hA.sum_abs_row x]
    exact (sum_congr rfl fun z _ => abs_of_nonneg (h0 z)).trans_le hL
  have hcol (y : TorusSite M.N) : ∑ x, |A x y| ≤ L := by
    rw [hA.sum_abs_col y]
    exact (sum_congr rfl fun z _ => abs_of_nonneg (h0 z)).trans_le hL
  have h1 : absField f ⬝ᵥ (A *ᵥ absField f) ≤ ∑ x, ∑ y, (|A x y| * f x ^ 2 / 2 + |A x y| * f y ^ 2 / 2) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum, absField]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h2 : |f x| * |f y| ≤ f x ^ 2 / 2 + f y ^ 2 / 2 := by
      rw [← sq_abs (f x), ← sq_abs (f y)]
      nlinarith [sq_nonneg (|f x| - |f y|)]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (A x y))
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self (A x y)) (mul_nonneg (abs_nonneg (f x)) (abs_nonneg (f y)))
    linarith
  have h2 : ∑ x, ∑ y, |A x y| * f x ^ 2 / 2 ≤ ∑ x, L * f x ^ 2 / 2 := sum_le_sum fun x _ => by
    rw [← sum_div, ← sum_mul]
    have := mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg (f x))
    linarith
  have h3 : ∑ x, ∑ y, |A x y| * f y ^ 2 / 2 ≤ ∑ x, L * f x ^ 2 / 2 := by
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_div, ← sum_mul]
    have := mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg (f y))
    linarith
  simp only [sum_add_distrib] at h1
  rw [sqNorm, mul_sum]
  have h4 : ∑ x, L * f x ^ 2 = ∑ x, L * f x ^ 2 / 2 + ∑ x, L * f x ^ 2 / 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  linarith

/-- The form of `f = K δ_x`. -/
private theorem quad_column {A B : M.Mat} (hB : MobilityBounds.IsConv B) (hBs : Bᵀ = B) (hA : MobilityBounds.IsConv A) (h0 : ∀ x y, 0 ≤ B x y) (x : TorusSite M.N) :
    absField (B *ᵥ Pi.single x 1) ⬝ᵥ (A *ᵥ absField (B *ᵥ Pi.single x 1)) = (B * A * B) 0 0 := by
  have e : absField (B *ᵥ (Pi.single x 1 : M.Fld)) = B *ᵥ Pi.single x 1 := funext fun y => abs_of_nonneg (by
    rw [Matrix.mulVec_single_one]
    exact h0 y x)
  rw [e, dotProduct_comm, ← dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, hBs, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, single_one_dotProduct,
    Matrix.mulVec_single_one, ← Matrix.mul_assoc, Matrix.col_apply, ((hB.mul hA).mul hB) x x, sub_self]

/-- The two bounds for `G_R` that are used: the row sum, and the kernel of `K_R^{1/2} G_R`. -/
private theorem covBounds : ForObsSettings fun _ C M _ Rmax => ∀ R : ℝ, 0 < R → M.s₀ ≤ R → R ≤ Rmax →
    ∑ x, M.cov (.ofReal R) x 0 ≤ C * R ^ M.α ∧ ∀ x, (M.smooth R * M.cov (.ofReal R)) x 0 ≤ C * R ^ (M.α - 3) := by
  refine MobilityBounds.forObsSettings_of obsMass obsHeatDecay fun c₁ C C' hc _ hC hC' => ⟨C + C', by positivity, fun M _ Rmax _ _ _ h h' R hR hsR hRm => ⟨?_, fun x => ?_⟩⟩
  · obtain ⟨-, h1, h2⟩ := h R hsR hRm
    refine (sum_le_sum fun x _ => ?_).trans (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _)))
    exact le_mul_of_one_le_right (h1 x) (Real.one_le_exp (by have := FiniteSet.torusNorm_nonneg x; positivity))
  · obtain ⟨h1, h2, h3, h4⟩ := h' R hsR hRm x
    have hw : decayWeight (4 * c₁) R x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := FiniteSet.torusNorm_nonneg x; positivity))
    have hα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR _
    have h5 : R ^ (-M.α) * (M.smooth R * M.cov (.ofReal R)) x 0 ≤ C' * R ^ (-3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C' * R ^ (-3 : ℝ))
      linarith
    rw [Real.rpow_neg hR.le, inv_mul_le_iff₀ hα] at h5
    calc _ ≤ R ^ M.α * (C' * R ^ (-3 : ℝ)) := h5
      _ = C' * R ^ (M.α - 3) := by rw [sub_eq_add_neg, Real.rpow_add hR]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _)

private theorem smooth_symm (s : ℝ) : (M.smooth s)ᵀ = M.smooth s := by
  have h1 : (0 : ℝ) ≤ s ^ 2 / 2 := by positivity
  simpa [MobilityBounds.heat_half] using (MobilityBounds.posSemidef_heat (N := M.N) h1).isHermitian.eq

/-- `(A K_R^{1/2})(0) ≤ sup A`. -/
private theorem mul_smooth_le {A : M.Mat} (hA : MobilityBounds.IsConv A) {s L : ℝ} (hL : ∀ x, A x 0 ≤ L) : (A * M.smooth s) 0 0 ≤ L := by
  have h1 (y : TorusSite M.N) : M.smooth s y 0 = torusHeatKernel M.N (s ^ 2 / 2) y := by rw [← MobilityBounds.heat_half, MobilityBounds.heat_apply_zero]
  rw [Matrix.mul_apply]
  calc ∑ y, A 0 y * M.smooth s y 0 ≤ ∑ y, L * torusHeatKernel M.N (s ^ 2 / 2) y := sum_le_sum fun y _ => by
        rw [h1, hA]
        exact mul_le_mul_of_nonneg_right (hL _) (Kernels.torusHeatKernel_nonneg _ (by positivity) y)
    _ = L := by rw [← mul_sum, Kernels.sum_torusHeatKernel, mul_one]

end NaturalSize

open NaturalSize

/-- **Lemma 16.2(ii), Natural size, linear functions** (`Phi44Eps.ObsNaturalSize.partLinear.Stmt`, line 6096). -/
theorem obsNaturalSizeLinear : Phi44Eps.ObsNaturalSize.partLinear.Stmt :=
  forObsSettingsMoments_of obsMass obsHeatDecay fun _ _ _ _ _ _ _ =>
    ⟨expMoment, fun m => one_pos.trans_le (one_le_expMoment m), fun _ _ _ hM _ _ _ _ _ h hb f _ hm => ⟨spin_norm hM hb.base.base.chain.pos h f hm, eta_norm hM hb.base.base f hm⟩⟩

/-- **The remark after Lemma 16.2** (`Phi44Eps.ObsNaturalSize.partLinearBounds.Stmt`, line 6101). -/
theorem obsNaturalSizeLinearBounds : Phi44Eps.ObsNaturalSize.partLinearBounds.Stmt := by
  refine forObsSettingsMoments_of covBounds obsMobilityCovariance fun c₁ H X hc _ hH hX => ?_
  refine ⟨fun m => expMoment m * √(H + X), fun m => mul_pos (one_pos.trans_le (one_le_expMoment m)) (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro M _ Rmax hM hs2 _ hG hXi R h h4 hR m hm
  have h0 := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR0).2 (by linarith)
  have hRp : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR0
  have hb : M.IsBase (.ofReal R) h := ⟨⟨hRp, fun h => absurd h ENNReal.ofReal_ne_top⟩, hlt⟩
  obtain ⟨g1, g2⟩ := hG R hR0 (by linarith) hR
  obtain ⟨x0, x1, x2⟩ := hXi R (by linarith) hR
  have cG := MobilityBounds.isConv_cov M (.ofReal R)
  have cB := MobilityBounds.isConv_mobility M (.ofReal R)
  have cX : MobilityBounds.IsConv (M.xi (.ofReal R)) := (cB.smul _).add ((cB.mul cG).mul cB)
  have cK : MobilityBounds.IsConv (M.smooth R) := MobilityBounds.isConv_heat _
  have hK0 (x y : TorusSite M.N) : 0 ≤ M.smooth R x y := MobilityBounds.heat_nonneg (by positivity) x y
  have hα : 0 < R ^ M.α := Real.rpow_pos_of_pos hR0 _
  have hα3 : 0 < R ^ (M.α - 3) := Real.rpow_pos_of_pos hR0 _
  have hE := zero_le_one.trans (one_le_expMoment m)
  have x3 : ∑ x, M.xi (.ofReal R) x 0 ≤ X * R ^ M.α :=
    (sum_le_sum fun x _ => le_mul_of_one_le_right (x0 x) (Real.one_le_exp (by have := FiniteSet.torusNorm_nonneg x; positivity))).trans x1
  have x4 : (M.smooth R * M.xi (.ofReal R) * M.smooth R) 0 0 ≤ X * R ^ (M.α - 3) := by
    have h1 := x2 0
    have h2 : 0 ≤ (M.smooth R * M.xi (.ofReal R)) 0 0 := sum_nonneg fun y _ => mul_nonneg (hK0 _ y) (x0 y)
    have h3 : decayWeight (4 * c₁) R (0 : TorusSite M.N) = 1 := by rw [decayWeight, FiniteSet.torusNorm_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
    rw [h3, mul_one] at h1
    linarith
  -- the constants
  have k1 {q : ℝ} {f : M.Fld} (hq : q ≤ (H + X) * R ^ M.α * sqNorm f) : ENNReal.ofReal (expMoment m * √q) ≤ .ofReal (expMoment m * √(H + X) * R ^ (M.α / 2) * √(sqNorm f)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hq).trans_eq ?_) hE
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (R ^ M.α), ← Real.rpow_mul hR0.le, mul_assoc]
    congr 3
    ring
  have k2 {q : ℝ} (hq : q ≤ (H + X) * R ^ (M.α - 3)) : ENNReal.ofReal (expMoment m * √q) ≤ .ofReal (expMoment m * √(H + X) * R ^ (-((3 - M.α) / 2))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hq).trans_eq ?_) hE
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (R ^ (M.α - 3)), ← Real.rpow_mul hR0.le]
    congr 2
    ring
  refine ⟨fun f => ⟨(spin_norm hM hRp h f hm).trans (k1 ?_), (eta_norm hM hb f hm).trans (k1 ?_)⟩, fun x => ⟨(spin_norm hM hRp h _ hm).trans (k2 ?_), (eta_norm hM hb _ hm).trans (k2 ?_)⟩⟩
  · refine schur cG (fun x => cov_nonneg hM hRp x 0) (g1.trans ?_) f
    exact mul_le_mul_of_nonneg_right (by linarith) hα.le
  · refine schur cX x0 (x3.trans ?_) f
    exact mul_le_mul_of_nonneg_right (by linarith) hα.le
  · rw [quad_column cK (smooth_symm R) cG hK0]
    refine (mul_smooth_le (cK.mul cG) g2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hα3.le
  · rw [quad_column cK (smooth_symm R) cX hK0]
    exact x4.trans (mul_le_mul_of_nonneg_right (by linarith) hα3.le)

end Phi44Eps.Proofs
