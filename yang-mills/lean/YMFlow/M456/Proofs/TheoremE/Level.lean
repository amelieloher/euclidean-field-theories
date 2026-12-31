module

public import YMFlow.M456.Proofs.TheoremE.Resid
public import YMFlow.M456.Proofs.TheoremE.Trial
public import YMFlow.M456.Statements.Restrict
public import YMFlow.M456.Statements.Local
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Torus.XR1

/-!
# Theorem E at one level (13:436-460)

The moments of `F = ρ(U(p))` from (e.sixth) and (e.exteriorcov), and the two bounds of `cgm^D/cgm_* - 1` from
(e.projection), given the bounds of the residual.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

theorem continuous_plaqRho (L : ℕ+) : Continuous (plaqRho : Field (Torus L) (SU N) → ℝ) :=
  IsSmooth.continuous (isSmooth_plaqRho L)

theorem plaqRho_nonneg {L : ℕ+} (U : Field (Torus L) (SU N)) : 0 ≤ plaqRho U :=
  (YMFlow.rho_mem_Icc (hol U (plaq0 L))).1

/-- **The third moment** (13:215, (e.sixth)): `E(αF)³ ≤ C⁶/8`. -/
theorem third_moment {K : Construction N ε} (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) {C : ℝ} (hC : 0 < C)
    (h : Sixth.Bounds Fl m hm C) : ∫ U, (Fl.βs m * plaqRho U) ^ 3 ∂(Fl.law m hm) ≤ C ^ 6 / 8 := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hα : 3 ≤ Fl.βs m := YMFlow.Lib.Misc.three_le_beta hm
  set α := Fl.βs m
  have hα0 : 0 < α := by linarith
  set μ := Fl.law m hm
  set f : Field (Torus (Fl.side m)) (SU N) → ℝ := fun U => absSU (hol U (plaq0 (Fl.side m))) with hf
  have hfc : Continuous f := Real.continuous_sqrt.comp (continuous_const.mul (continuous_plaqRho _))
  have hb0 : 0 ≤ C * α ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 := (h.1 (plaq0 (Fl.side m))).2
  rw [(memLp_of_continuous hfc μ 6).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hb0] at h1
  have h6 : (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6] at h1
  have e1 : ∀ U, ‖f U‖ ^ (((6 : ℕ) : ℝ)) = 8 * plaqRho U ^ 3 := fun U => by
    have h2 : f U ^ 2 = 2 * plaqRho U :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (plaqRho_nonneg U))
    rw [Real.rpow_natCast, Real.norm_eq_abs]
    calc |f U| ^ 6 = (|f U| ^ 2) ^ 3 := by ring
      _ = 8 * plaqRho U ^ 3 := by rw [sq_abs, h2]; ring
  simp only [e1] at h1
  set I := ∫ U : Field (Torus (Fl.side m)) (SU N), 8 * plaqRho U ^ 3 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun U => by have := plaqRho_nonneg U; positivity
  have h3 : I ≤ (C * α ^ (-(1 / 2 : ℝ))) ^ 6 := by
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hI0 _) h1 6
    rwa [Real.rpow_inv_natCast_pow hI0 (by norm_num)] at h4
  have h5 : (α ^ (-(1 / 2 : ℝ))) ^ 6 * α ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le, ← Real.rpow_natCast, ← Real.rpow_add hα0]
    norm_num
  have e2 : (fun U : Field (Torus (Fl.side m)) (SU N) => (α * plaqRho U) ^ 3) =
      fun U => α ^ 3 / 8 * (8 * plaqRho U ^ 3) := funext fun U => by ring
  rw [e2, integral_const_mul]
  calc α ^ 3 / 8 * I ≤ α ^ 3 / 8 * (C * α ^ (-(1 / 2 : ℝ))) ^ 6 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C ^ 6 / 8 * ((α ^ (-(1 / 2 : ℝ))) ^ 6 * α ^ 3) := by ring
    _ = C ^ 6 / 8 := by rw [h5, mul_one]

/-- `β_m²var_m[F] ≤ 1 + C₃`. -/
theorem var_le {K : Construction N ε} (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) {C₃ : ℝ}
    (h3 : ∫ U, (Fl.βs m * plaqRho U) ^ 3 ∂(Fl.law m hm) ≤ C₃) :
    Fl.βs m ^ 2 * covM Fl m hm plaqRhoZ plaqRhoZ ≤ 1 + C₃ := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hα : 3 ≤ Fl.βs m := YMFlow.Lib.Misc.three_le_beta hm
  have hc := continuous_plaqRho (N := N) (Fl.side m)
  have hint : ∀ {f : Field (Torus (Fl.side m)) (SU N) → ℝ}, Continuous f → Integrable f (Fl.law m hm) :=
    fun hf => memLp_one_iff_integrable.1 (memLp_of_continuous hf (Fl.law m hm) 1)
  have h1 : covM Fl m hm plaqRhoZ plaqRhoZ ≤ ∫ U, plaqRho U ^ 2 ∂(Fl.law m hm) := by
    have e : ∀ U : Field (Torus (Fl.side m)) (SU N),
        plaqRhoZ (periodic (Fl.side m) U) * plaqRhoZ (periodic (Fl.side m) U) = plaqRho U ^ 2 := fun U => by
      rw [YMFlow.Lib.Torus.plaqRhoZ_periodic]; ring
    unfold covM expM
    simp only [e]
    linarith [mul_self_nonneg (∫ U, plaqRhoZ (periodic (Fl.side m) U) ∂(Fl.law m hm))]
  have h2 : Fl.βs m ^ 2 * ∫ U, plaqRho U ^ 2 ∂(Fl.law m hm) ≤ 1 + C₃ := by
    rw [← integral_const_mul]
    have hi3 : Integrable (fun U => (Fl.βs m * plaqRho U) ^ 3) (Fl.law m hm) :=
      hint ((continuous_const.mul hc).pow 3)
    have hi : Integrable (fun U => 1 + (Fl.βs m * plaqRho U) ^ 3) (Fl.law m hm) := (integrable_const 1).add hi3
    have h := integral_mono ((hint (hc.pow 2)).const_mul (Fl.βs m ^ 2)) hi fun U => by
      show Fl.βs m ^ 2 * plaqRho U ^ 2 ≤ 1 + (Fl.βs m * plaqRho U) ^ 3
      have ha : 0 ≤ Fl.βs m * plaqRho U := mul_nonneg (by linarith) (plaqRho_nonneg U)
      rw [← mul_pow]
      rcases le_total (Fl.βs m * plaqRho U) 1 with h | h
      · linarith [pow_le_one₀ (n := 2) ha h, pow_nonneg ha 3]
      · linarith [pow_le_pow_right₀ h (by norm_num : 2 ≤ 3)]
    rw [integral_add (integrable_const _) hi3] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact h.trans (by linarith)
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans h2

/-- `E φ² ≥ k²/C` from a covariance `≥ k` with a function of variance at most `C`. -/
theorem second_moment {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {φ Ft : Field (Torus L) (SU N) → ℝ} (hφ : MemLp φ 2 μ) (hF : MemLp Ft 2 μ) {k C : ℝ} (hk : 0 ≤ k) (hC : 0 < C)
    (hvar : ∫ U, (Ft U - ∫ V, Ft V ∂μ) ^ 2 ∂μ ≤ C)
    (hcov : k ≤ ∫ U, (φ U - ∫ V, φ V ∂μ) * (Ft U - ∫ V, Ft V ∂μ) ∂μ) : k ^ 2 / C ≤ ∫ U, φ U ^ 2 ∂μ := by
  have hw : MemLp (fun U => Ft U - ∫ V, Ft V ∂μ) 2 μ := hF.sub (memLp_const _)
  have hf : MemLp (fun U => φ U - ∫ V, φ V ∂μ) 2 μ := hφ.sub (memLp_const _)
  refine (sq_div_le_of_pairing hf hw hk hC hvar hcov).trans ?_
  set a := ∫ V, φ V ∂μ with ha
  have e : ∀ U, (φ U - a) ^ 2 = (1 * φ U ^ 2 + -(2 * a) * φ U) + a ^ 2 := fun U => by ring
  have hφ1 : Integrable φ μ := hφ.integrable (by norm_num)
  have hi : Integrable (fun U => 1 * φ U ^ 2 + -(2 * a) * φ U) μ :=
    (hφ.integrable_sq.const_mul 1).add (hφ1.const_mul _)
  simp only [e]
  rw [integral_add hi (integrable_const _), integral_lin hφ.integrable_sq hφ1, ← ha]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg a]

/-- **The two bounds at one level** (13:436-446, 13:460), from (e.projection): with `r` the residual for
`f = β_m(F - E_mF)`, `cgm^D/cgm_* - 1 = r/(β_m²‖𝖷_{F,R}‖²)`, and `c ≤ β_m²‖𝖷_{F,R}‖² ≤ β_m²‖𝖷_F‖² ≤ C`. -/
theorem ratio_bounds {K : Construction N ε} (hCP : CubeProblem.Stmt N ε K) (Fl : Flow K) (m : ℕ)
    (hm : Fl.Def m) (hL : HS.IsLaw (Fl.law m hm)) (hv : 0 < covM Fl m hm plaqRhoZ plaqRhoZ)
    (hstar : Fl.cgmStar m hm = ENNReal.ofReal (covM Fl m hm plaqRhoZ plaqRhoZ)⁻¹) {C c a₁ a₂ : ℝ}
    (hC : Fl.βs m ^ 2 * covM Fl m hm plaqRhoZ plaqRhoZ ≤ C) (hc : 0 < c) (R : ℕ) (hR : 2 ≤ R)
    (hRs : 2 * R + 1 < ((Fl.side m : ℕ+) : ℕ))
    (hdir : InFdOn (Fl.law m hm) (internalLinks (centredCubeT R)) (gradField plaqRho) →
      ∀ n : ℝ, 0 < n → Fl.cgmDir m hm R = ENNReal.ofReal n⁻¹ → c ≤ Fl.βs m ^ 2 * n)
    (ha₂ : 0 ≤ a₂)
    (h1 : ENNReal.ofReal a₁ ≤ cubeResidual (Fl.law m hm) (internalLinks (centredCubeT R))
      (fun U => Fl.βs m * (plaqRho U - ∫ V, plaqRho V ∂(Fl.law m hm))))
    (h2 : cubeResidual (Fl.law m hm) (internalLinks (centredCubeT R))
      (fun U => Fl.βs m * (plaqRho U - ∫ V, plaqRho V ∂(Fl.law m hm))) ≤ ENNReal.ofReal a₂) :
    0 < Fl.cgmStar m hm ∧ Fl.cgmStar m hm < ⊤ ∧ Fl.cgmDir m hm R < ⊤ ∧
      a₁ / C ≤ (Fl.cgmDir m hm R).toReal / (Fl.cgmStar m hm).toReal - 1 ∧
      (Fl.cgmDir m hm R).toReal / (Fl.cgmStar m hm).toReal - 1 ≤ a₂ / c := by
  haveI := hL.1
  obtain ⟨hgr, -, ⟨Y, hY⟩, hXs, hYs, hle, -, hproj⟩ := hCP Fl m hm R hR hRs
  obtain ⟨X, hX, hXY⟩ := id hY
  obtain ⟨hx0, hxs⟩ := hXs X hX
  obtain ⟨hy0, hys⟩ := hYs Y hY
  obtain ⟨hrat, hres⟩ := hproj X Y hX hXY
  set α := Fl.βs m
  have hα : 3 ≤ α := YMFlow.Lib.Misc.three_le_beta hm
  set μ := Fl.law m hm
  have hx2 : 0 < hsNorm μ X ^ 2 := by positivity
  have hy2 : 0 < hsNorm μ Y ^ 2 := by positivity
  -- `‖Y‖² ≤ ‖X‖² = var F`
  have hcx : covM Fl m hm plaqRhoZ plaqRhoZ = hsNorm μ X ^ 2 := by
    rw [hxs, ENNReal.ofReal_eq_ofReal_iff (inv_pos.2 hx2).le (inv_pos.2 hv).le, inv_inj] at hstar
    exact hstar.symm
  have hyx : hsNorm μ Y ^ 2 ≤ hsNorm μ X ^ 2 := by
    rw [hxs, hys, ENNReal.ofReal_le_ofReal_iff (inv_pos.2 hy2).le] at hle
    exact (inv_le_inv₀ hx2 hy2).1 hle
  have hup : α ^ 2 * hsNorm μ Y ^ 2 ≤ C :=
    (mul_le_mul_of_nonneg_left (hcx ▸ hyx) (sq_nonneg α)).trans hC
  have hlo : c ≤ α ^ 2 * hsNorm μ Y ^ 2 := hdir hgr _ hy2 hys
  have hpos : 0 < α ^ 2 * hsNorm μ Y ^ 2 := hc.trans_le hlo
  -- homogeneity
  have hIn : HS.InFd μ (X - Y) := by
    have h := inFd_add hXY.2.1 (inFd_smul (-1) hXY.2.2.1.1)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  have hhom : hsNorm μ (α • (X - Y)) ^ 2 = α ^ 2 * hsNorm μ (X - Y) ^ 2 := by
    unfold hsNorm
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      show hsEnergy μ (α • (X - Y)) = ENNReal.ofReal (α ^ 2) * hsEnergy μ (X - Y) from energy_scale hL hIn α,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg α)]
  have hz0 : 0 ≤ α ^ 2 * hsNorm μ (X - Y) ^ 2 := by positivity
  rw [← hres, hhom] at h1 h2
  have h1' := (ENNReal.ofReal_le_ofReal_iff hz0).1 h1
  have h2' := (ENNReal.ofReal_le_ofReal_iff ha₂).1 h2
  have hratio : (Fl.cgmDir m hm R).toReal / (Fl.cgmStar m hm).toReal - 1 =
      α ^ 2 * hsNorm μ (X - Y) ^ 2 / (α ^ 2 * hsNorm μ Y ^ 2) := by
    rw [hrat, mul_div_mul_left _ _ (by positivity : α ^ 2 ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hxs]; exact ENNReal.ofReal_pos.2 (inv_pos.2 hx2)
  · rw [hxs]; exact ENNReal.ofReal_lt_top
  · rw [hys]; exact ENNReal.ofReal_lt_top
  · rw [hratio]; exact div_le_div₀ hz0 h1' hpos hup
  · rw [hratio]; exact div_le_div₀ ha₂ h2' hc hlo

end YMFlow.M456.Proofs.TheoremE
