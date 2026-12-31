module

public import Phi44Eps.Proofs.S18A.Block.Inputs
import Phi44Eps.Proofs.S16.Coupling.Mean
import Phi44Eps.Proofs.S16.Flux.Moments
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.Block.Closeness

/-!
# The far wave: sizes, the distance of `X_v` and `⟨v,φ⟩`, and fourth moments

Paper `paper/phi44eps.tex`, lines 7612–7628 (Step 1 of the proof of Proposition 18.1), for one model with the estimates `ObsInputs`. Here `v = K_R δ₀` and `V = Var_R⟨v,φ⟩`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.BlockCostProof

/-! ### Forms -/

/-- The Cauchy–Schwarz inequality for a nonnegative form. -/
theorem form_sq_le {X : Type*} [Fintype X] {D : Matrix X X ℝ} (hD : D.PosSemidef) (a b : X → ℝ) : (a ⬝ᵥ (D *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (D *ᵥ a)) * (b ⬝ᵥ (D *ᵥ b)) := by
  have hs : Dᵀ = D := by simpa using hD.isHermitian.eq
  have e : b ⬝ᵥ (D *ᵥ a) = a ⬝ᵥ (D *ᵥ b) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have h (t : ℝ) : 0 ≤ (a ⬝ᵥ (D *ᵥ a)) * (t * t) + 2 * (a ⬝ᵥ (D *ᵥ b)) * t + b ⬝ᵥ (D *ᵥ b) := by
    have h1 := hD.dotProduct_mulVec_nonneg (t • a + b)
    rw [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, e] at h1
    simp only [smul_eq_mul] at h1
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  nlinarith

/-- `|Mx|² ≤ q²|x|²` if `0 ≤ M ≤ q`. -/
theorem sqNorm_mulVec_le_sq {N : ℕ} [NeZero N] {D : Matrix (TorusSite N) (TorusSite N) ℝ} {q : ℝ} (h0 : 0 ≤ D) (hq : D ≤ q • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (x : TorusField N) :
    sqNorm (D *ᵥ x) ≤ q ^ 2 * sqNorm x := by
  have hD : D.PosSemidef := Matrix.nonneg_iff_posSemidef.1 h0
  have e (w : TorusField N) : sqNorm w = w ⬝ᵥ w := by simp only [sqNorm, dotProduct, pow_two]
  have hle (w : TorusField N) : w ⬝ᵥ (D *ᵥ w) ≤ q * sqNorm w := by
    have h1 := (Matrix.le_iff.1 hq).dotProduct_mulVec_nonneg w
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← e] at h1
    linarith
  have h1 (w : TorusField N) : 0 ≤ w ⬝ᵥ (D *ᵥ w) := by simpa using hD.dotProduct_mulVec_nonneg w
  have hn (w : TorusField N) : 0 ≤ sqNorm w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := form_sq_le hD (D *ᵥ x) x
  rw [← e] at key
  have h2 : sqNorm (D *ᵥ x) ^ 2 ≤ (q * sqNorm (D *ᵥ x)) * (q * sqNorm x) := key.trans (mul_le_mul (hle _) (hle _) (h1 _) ((h1 _).trans (hle _)))
  rcases (hn (D *ᵥ x)).eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg (sq_nonneg _) (hn x)
  · refine le_of_mul_le_mul_left ?_ h3
    calc _ = sqNorm (D *ᵥ x) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring

variable {c₁ A Rmax r R : ℝ} {M : ObsModel}

/-! ### Sizes -/

namespace ObsInputs

variable (I : ObsInputs c₁ A M Rmax)

include I

theorem R_le (hR0 : 0 ≤ R) (hR : A * R ≤ Rmax) : R ≤ Rmax := (le_mul_of_one_le_left hR0 I.one_le).trans hR

/-- `V > 0`, `R^α|v̂|² ≤ A²V` and `|v| ≤ |v̂|`. -/
theorem wave_size (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) :
    0 < farVar M R ∧ R ^ M.α * sqNorm (halfSmoothKernel M.N R) ≤ A ^ 2 * farVar M R ∧ sqNorm (farWave M.N R) ≤ sqNorm (halfSmoothKernel M.N R) ∧ R ^ M.α * sqNorm (farWave M.N R) ≤ A ^ 2 * farVar M R := by
  have hs := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  obtain ⟨-, h1, h2, h3, -⟩ := I.sizes R R hR4 le_rfl hR
  have hRα := Real.rpow_pos_of_pos hR0 M.α
  have hV : 0 < farVar M R := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hR0 (M.α - 3)).trans_le h3) hA.le
  have e : R ^ M.α * R ^ (-3 : ℝ) = R ^ (M.α - 3) := by rw [← Real.rpow_add hR0, sub_eq_add_neg]
  have h4 : R ^ M.α * sqNorm (halfSmoothKernel M.N R) ≤ A ^ 2 * farVar M R := by
    calc _ ≤ R ^ M.α * (A * R ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left h2 hRα.le
      _ = A * R ^ (M.α - 3) := by rw [← e]; ring
      _ ≤ A * (A * farVar M R) := mul_le_mul_of_nonneg_left h3 hA.le
      _ = _ := by ring
  exact ⟨hV, h4, h1, (mul_le_mul_of_nonneg_left h1 hRα.le).trans h4⟩

/-- **The distance of `X_v` and `⟨v,φ⟩`** (e.exist.close, line 7626). -/
theorem close (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) :
    ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 (farWave M.N R) p.2 - farWave M.N R ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 ≤ 2 * A ^ 6 * (M.s₀ / R) ^ M.α * farVar M R := by
  have hM := I.adm
  have hs := hM.s₀_pos
  have hR0 : 0 < R := by linarith
  have hsR : M.s₀ < R := by linarith
  have hA1 := I.one_le
  have hA : 0 < A := one_pos.trans_le hA1
  have hb := MeanDeriv.isBase_ofReal hM hsR (0 : M.Fld)
  have hRm := I.R_le hR0.le hR
  obtain ⟨hV, h1, h2, h3⟩ := I.wave_size hR4 hR
  have hvv := (I.sizes R R hR4 le_rfl hR).1
  obtain ⟨v, hv⟩ : ∃ v, v = farWave M.N R := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = halfSmoothKernel M.N R := ⟨_, rfl⟩
  obtain ⟨V, hVe⟩ : ∃ V, V = farVar M R := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (M.s₀ / R) ^ M.α := ⟨_, rfl⟩
  rw [← hv, ← hw] at hvv h2
  rw [← hw, ← hVe] at h1
  rw [← hv, ← hVe] at h3
  rw [← hVe] at hV
  rw [integral_sq_centred_sub hM hsR, ← hv, ← hVe, ← hq]
  have hα : 0 < M.α := by linarith [(GoodRate.alpha_mem hM).1]
  have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos (div_pos hs hR0) _
  have hq1 : q ≤ 1 := hq ▸ Real.rpow_le_one (div_pos hs hR0).le ((div_le_one hR0).2 hsR.le) hα.le
  have hn (f : M.Fld) : 0 ≤ sqNorm f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRα := Real.rpow_pos_of_pos hR0 M.α
  have e1 : M.s₀ ^ M.α = q * R ^ M.α := by
    rw [hq, Real.div_rpow hs.le hR0.le]
    field_simp
  -- the noise
  have t1 : M.θ⁻¹ * (v ⬝ᵥ (M.mobility (.ofReal R) *ᵥ v)) ≤ A ^ 6 * q * V := by
    have a1 : v ⬝ᵥ (M.mobility (.ofReal R) *ᵥ v) ≤ sqNorm v := by
      refine (ObsForm.mobility_form_le hM hb v).trans_eq ?_
      simp only [sqNorm, dotProduct, pow_two]
    have a2 : 0 ≤ v ⬝ᵥ (M.mobility (.ofReal R) *ᵥ v) := by simpa using (ObsForm.mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg v
    calc _ ≤ (A * M.s₀ ^ M.α) * sqNorm v := mul_le_mul I.θ_le a1 a2 (by positivity)
      _ = A * q * (R ^ M.α * sqNorm v) := by rw [e1]; ring
      _ ≤ A * q * (A ^ 2 * V) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = A ^ 3 * (q * V) := by ring
      _ ≤ A ^ 6 * (q * V) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by norm_num)) (by positivity)
      _ = _ := by ring
  -- the defect of the mobility
  have hd : v - M.mobility (.ofReal R) *ᵥ v = (M.smooth R * (1 - M.mobility (.ofReal R))) *ᵥ w := by
    have hc : Commute (M.smooth R) (1 - M.mobility (.ofReal R)) := (Commute.one_right _).sub_right (by
      rw [← MobilityBounds.heat_half M R]
      exact (MobilityBounds.isConv_heat _).commute (MobilityBounds.isConv_mobility _ _))
    rw [hc.eq, ← Matrix.mulVec_mulVec, ← hvv, Matrix.sub_mulVec, Matrix.one_mulVec]
  have t2 : Var[fun φ : M.Fld => (v - M.mobility (.ofReal R) *ᵥ v) ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] ≤ A ^ 6 * q * V := by
    obtain ⟨a1, a2⟩ := I.defect R (by linarith)
    have a3 := sqNorm_mulVec_le_sq a1 a2 w
    rw [← hd, ← hq] at a3
    obtain ⟨u, hu⟩ : ∃ u, u = v - M.mobility (.ofReal R) *ᵥ v := ⟨_, rfl⟩
    rw [← hu] at a3 ⊢
    have a4 := (I.spin R hR4 hRm u).1
    have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal R) 0
    have hc : Continuous fun φ : M.Fld => u ⬝ᵥ φ := by
      unfold dotProduct
      fun_prop
    have a5 : MemLp (fun φ : M.Fld => u ⬝ᵥ φ) 2 (M.spinLaw (.ofReal R) 0) := a4.trans_lt ENNReal.ofReal_lt_top
    have hRh : (R ^ (M.α / 2)) ^ 2 = R ^ M.α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
    have a6 : ∫ φ : M.Fld, (u ⬝ᵥ φ) ^ 2 ∂M.spinLaw (.ofReal R) 0 ≤ (A * R ^ (M.α / 2) * √(sqNorm u)) ^ 2 := by
      have b1 := a5.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
      rw [b1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at a4
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at a4
      have b2 : 0 ≤ ∫ φ : M.Fld, (u ⬝ᵥ φ) ^ 2 ∂M.spinLaw (.ofReal R) 0 := integral_nonneg fun _ => sq_nonneg _
      calc _ = ((∫ φ : M.Fld, (u ⬝ᵥ φ) ^ 2 ∂M.spinLaw (.ofReal R) 0) ^ (2⁻¹ : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul b2]
            norm_num
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg b2 _) a4 2
    have a7 : Var[fun φ : M.Fld => u ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] ≤ ∫ φ : M.Fld, (u ⬝ᵥ φ) ^ 2 ∂M.spinLaw (.ofReal R) 0 := variance_le_expectation_sq hc.aestronglyMeasurable
    refine (a7.trans a6).trans ?_
    rw [mul_pow, mul_pow, hRh, Real.sq_sqrt (hn u)]
    calc _ ≤ A ^ 2 * R ^ M.α * ((A * q) ^ 2 * sqNorm w) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = A ^ 4 * (q * q) * (R ^ M.α * sqNorm w) := by ring
      _ ≤ A ^ 4 * (q * 1) * (A ^ 2 * V) := mul_le_mul (by gcongr) h1 (mul_nonneg hRα.le (hn w)) (by positivity)
      _ = _ := by ring
  linarith

/-! ### Fourth moments -/

private theorem norm_four (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) : (A * R ^ (M.α / 2) * √(sqNorm (farWave M.N R))) ^ 4 ≤ A ^ 8 * farVar M R ^ 2 := by
  have hR0 : 0 < R := by linarith [I.adm.s₀_pos]
  have hA : 0 < A := one_pos.trans_le I.one_le
  obtain ⟨hV, -, -, h3⟩ := I.wave_size hR4 hR
  have hn : 0 ≤ sqNorm (farWave M.N R) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRh : (R ^ (M.α / 2)) ^ 2 = R ^ M.α := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  have h0 : 0 ≤ R ^ M.α * sqNorm (farWave M.N R) := mul_nonneg (Real.rpow_nonneg hR0.le _) hn
  calc _ = A ^ 4 * ((R ^ (M.α / 2)) ^ 2 * √(sqNorm (farWave M.N R)) ^ 2) ^ 2 := by ring
    _ = A ^ 4 * (R ^ M.α * sqNorm (farWave M.N R)) ^ 2 := by rw [hRh, Real.sq_sqrt hn]
    _ ≤ A ^ 4 * (A ^ 2 * farVar M R) ^ 2 := by gcongr
    _ = _ := by ring

/-- The fourth moment of `⟨v,φ⟩`. -/
theorem four_spin (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) : Integrable (fun p : M.Fld × M.Fld => (farWave M.N R ⬝ᵥ p.1) ^ 4) (M.fieldEtaLaw (.ofReal R) 0) ∧
    ∫ p : M.Fld × M.Fld, (farWave M.N R ⬝ᵥ p.1) ^ 4 ∂M.fieldEtaLaw (.ofReal R) 0 ≤ A ^ 8 * farVar M R ^ 2 := by
  have hR0 : 0 < R := by linarith [I.adm.s₀_pos]
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hc : Continuous fun φ : M.Fld => farWave M.N R ⬝ᵥ φ := by
    unfold dotProduct
    fun_prop
  have h1 := (I.spin R hR4 (I.R_le hR0.le hR) (farWave M.N R)).2.1
  rw [← MeanDeriv.map_fst_fieldEtaLaw I.adm] at h1
  have h2 := eLpNorm_map_measure (p := 4) (μ := M.fieldEtaLaw (.ofReal R) 0) (f := Prod.fst) hc.aestronglyMeasurable measurable_fst.aemeasurable
  rw [h2] at h1
  have h3 := FluxBounds.integral_pow_four_le (by positivity) (h1.trans_lt ENNReal.ofReal_lt_top) h1
  exact ⟨h3.1, h3.2.trans (I.norm_four hR4 hR)⟩

/-- The fourth moment of the slow part of `X_v`. -/
theorem four_slow (hR4 : 4 * M.s₀ ≤ R) (hR : A * R ≤ Rmax) {κ : ℝ} (hκ : 0 < κ) : MemLp (M.slow (.ofReal R) 0 κ (farWave M.N R)) 4 (M.etaLaw (.ofReal R) 0) ∧
    Integrable (fun η => M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 4) (M.etaLaw (.ofReal R) 0) ∧
    ∫ η, M.slow (.ofReal R) 0 κ (farWave M.N R) η ^ 4 ∂M.etaLaw (.ofReal R) 0 ≤ A ^ 8 * farVar M R ^ 2 := by
  have hs := I.adm.s₀_pos
  have hR0 : 0 < R := by linarith
  have hA : 0 < A := one_pos.trans_le I.one_le
  have hb := MeanDeriv.isBase_ofReal I.adm (show M.s₀ < R by linarith) (0 : M.Fld)
  have h1 := (slowPartMoments M I.adm (.ofReal R) 0 hb κ hκ (farWave M.N R) 4 (by norm_num) (by norm_num)).1.trans (I.spin R hR4 (I.R_le hR0.le hR) (farWave M.N R)).2.2
  have h2 : MemLp (M.slow (.ofReal R) 0 κ (farWave M.N R)) 4 (M.etaLaw (.ofReal R) 0) := h1.trans_lt ENNReal.ofReal_lt_top
  have h3 := FluxBounds.integral_pow_four_le (by positivity) h2 h1
  exact ⟨h2, h3.1, h3.2.trans (I.norm_four hR4 hR)⟩

end ObsInputs

/-- `f(k) = E_{r,k}[⟨v,φ⟩]` (line 7580). -/
theorem farPrediction_eq_mean (hM : M.IsAdmissible) (hr : 0 < r) (k : M.Fld) : farPrediction M.N M.ε M.g M.lam r R k = ∫ p : M.Fld × M.Fld, farWave M.N R ⬝ᵥ p.1 ∂M.fieldEtaLaw (.ofReal r) k := by
  have hc : Continuous fun φ : M.Fld => farWave M.N R ⬝ᵥ φ := by
    unfold dotProduct
    fun_prop
  have h1 := integral_map (μ := M.fieldEtaLaw (.ofReal r) k) (φ := Prod.fst) measurable_fst.aemeasurable (f := fun φ : M.Fld => farWave M.N R ⬝ᵥ φ) hc.aestronglyMeasurable
  rw [← h1, MeanDeriv.map_fst_fieldEtaLaw hM, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hr, farPrediction]
  simp only [dotProduct, fieldMean]
  have hi (x : TorusSite M.N) : Integrable (fun φ : M.Fld => φ x) (torusCutLaw M.N M.ε M.g M.lam r k) := (ObsCoupling.memLp_spin hM.param.1 _ _ _ x).integrable one_le_two
  rw [integral_finsetSum _ fun x _ => (hi x).const_mul _]
  exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).symm

end Phi44Eps.Proofs.BlockCostProof
