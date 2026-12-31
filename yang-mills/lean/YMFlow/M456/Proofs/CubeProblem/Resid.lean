module

public import YMFlow.M456.Proofs.CubeProblem.Dir
import YMFlow.Lib.Haar.PK1

/-!
# x.cubeproblem: (e.projection) (13:138-141)

For `f = β(F - E_mF)`, `𝖷_f = β𝖷_F`, `𝖷_{f,R} = β𝖷_{F,R}`: by Pythagoras
`‖𝖷_F‖² = ‖𝖷_{F,R}‖² + ‖𝖷_F - 𝖷_{F,R}‖²`, so `cgm^D/cgm_* - 1 = ‖𝖷_F - 𝖷_{F,R}‖²/‖𝖷_{F,R}‖²` (the factor `β`
cancels). By the identity in the proof of Lemma l.hs (x.hssquare), for `𝖹 ∈ 𝔡_R`
`E[|∂*𝖹 - f|² + |d𝖹|²] = ‖𝖷_f - 𝖹‖²_𝓗 = ‖𝖷_f - 𝖷_{f,R}‖²_𝓗 + ‖𝖷_{f,R} - 𝖹‖²_𝓗`, whose least value is
`‖𝖷_f - 𝖷_{f,R}‖²_𝓗`, attained at `𝖹 = 𝖷_{f,R}`.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- The residual of `𝖹` against `f = β(F - E F)`, by x.hssquare:
`E[|∂*𝖹 - f|² + |d𝖹|²] = β² var F - 2β E[F ∂*𝖹] + ‖𝖹‖²_𝓗`. -/
theorem resid_lintegral (hSq : M2.HSSquare.Stmt N) {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))}
    (hμ : HS.IsLaw μ) {f : Field (Torus L) (SU N) → ℝ} (hf2 : MemLp f 2 μ) (β : ℝ)
    {Z : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} {g : Field (Torus L) (SU N) → ℝ}
    {G : Field (Torus L) (SU N) → TwoForm L N} (hw : Wit μ Z g G)
    {uZ : Lp (Fx (Link (Torus L)) N) 2 μ}
    (huZ : (uZ : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb Z g G) :
    ∫⁻ U, ENNReal.ofReal ((g U - β * (f U - ∫ V, f V ∂μ)) ^ 2 + HS.twoNormSq (G U)) ∂μ =
      ENNReal.ofReal (β ^ 2 * ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ - 2 * β * ∫ U, f U * g U ∂μ +
        Bfull μ uZ uZ) := by
  haveI := hμ.1
  obtain ⟨Ef, hEf⟩ : ∃ Ef, ∫ V, f V ∂μ = Ef := ⟨_, rfl⟩
  rw [hEf]
  obtain ⟨h, hh⟩ : ∃ h : Field (Torus L) (SU N) → ℝ, h = fun U => β * (f U - Ef) := ⟨_, rfl⟩
  have hh2 : MemLp h 2 μ := hh ▸ (hf2.sub (memLp_const Ef)).const_mul β
  obtain ⟨hg0, hid⟩ := (hSq _ μ hμ h hh2).2 Z g G hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have hf1 : Integrable f μ := hf2.integrable one_le_two
  have hg2 : MemLp g 2 μ := hw.2.1.2.1
  have hEh : ∫ U, h U ∂μ = 0 := by
    rw [hh, integral_const_mul, integral_sub hf1 (integrable_const _), integral_const, hEf]
    simp
  have hhg : ∫ U, h U * g U ∂μ = β * ∫ U, f U * g U ∂μ := by
    have e : (fun U => h U * g U) = fun U => β * (f U * g U) - (β * Ef) * g U :=
      funext fun U => by rw [hh]; ring
    rw [e, integral_sub ((integrable_mul_L2 hf2 hg2).const_mul β)
      ((hg2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hg0,
      mul_zero, sub_zero]
  have hvar : ∫ U, (h U - 0) ^ 2 ∂μ = β ^ 2 * ∫ U, (f U - Ef) ^ 2 ∂μ := by
    rw [hh]
    simp only [sub_zero, mul_pow]
    exact integral_const_mul _ _
  rw [hEh, hvar, hhg, ← Bfull_self_eq huZ] at hid
  simp only [add_zero] at hid
  have hint1 : Integrable (fun U => (g U - h U) ^ 2) μ := (hg2.sub hh2).integrable_sq
  have hint : Integrable (fun U => (g U - h U) ^ 2 + HS.twoNormSq (G U)) μ :=
    hint1.add (integrable_twoNormSq hw.2.2.2)
  have key : ∫⁻ U, ENNReal.ofReal ((g U - h U) ^ 2 + HS.twoNormSq (G U)) ∂μ =
      ENNReal.ofReal (β ^ 2 * ∫ U, (f U - Ef) ^ 2 ∂μ - 2 * β * ∫ U, f U * g U ∂μ +
        Bfull μ uZ uZ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun U =>
      add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _)),
      integral_add hint1 (integrable_twoNormSq hw.2.2.2), ← hid]
    congr 1
    ring
  rw [hh] at key
  exact key

variable {ε : ℝ} {K : Construction N ε}

/-- Conjunct 8: (e.projection) (13:139-141) for every solution and every projection. -/
theorem projection_eq (hForm : M2.HSForm.Stmt N) (hB : M2.HSBound.Stmt N)
    (hSq : M2.HSSquare.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m)
    {R : ℕ} (hR : 1 ≤ R) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ))
    (X Y : Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N))
    (hX : IsSolutionXF (F.law m hm) plaqRho X)
    (hP : IsHSProjOn (F.law m hm) (internalLinks (centredCubeT R)) X Y) :
    (F.cgmDir m hm R).toReal / (F.cgmStar m hm).toReal - 1 =
        hsNorm (F.law m hm) (X - Y) ^ 2 / hsNorm (F.law m hm) Y ^ 2 ∧
      ENNReal.ofReal (hsNorm (F.law m hm) (F.βs m • (X - Y)) ^ 2) =
        cubeResidual (F.law m hm) (internalLinks (centredCubeT R))
          (fun U => F.βs m * (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm))) := by
  have hlaw := isLaw_law hC F m hm
  haveI := hlaw.1
  have hf := Lib.Haar.isSmooth_plaqRho (N := N) (F.side m)
  obtain ⟨gX, GX, hwX⟩ := exists_wit hP.2.1
  obtain ⟨uX, huX⟩ := hwX.exists_vec
  obtain ⟨gY, GY, hwY⟩ := exists_wit hP.2.2.1.1
  obtain ⟨uY, huY⟩ := hwY.exists_vec
  have hv := Bfull_solution_self hB hC F m hm hX hwX huX
  obtain ⟨hvpos, hstar⟩ := cgmStar_eq hB hC F m hm hL
  obtain ⟨hn, hXY, hdir⟩ := dir_core hForm hB hC F m hm hR hL hX hP hwX hwY huX huY
  obtain ⟨var, hvar_def⟩ : ∃ var, ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2
      ∂(F.law m hm) = var := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, Bfull (F.law m hm) uY uY = n := ⟨_, rfl⟩
  rw [hvar_def] at hv hvpos hstar
  rw [hn_def] at hn hXY hdir
  have hY2 : hsNorm (F.law m hm) Y ^ 2 = n := (hsNorm_sq_wit hlaw hwY huY).trans hn_def
  have hXY2 : hsNorm (F.law m hm) (X - Y) ^ 2 = var - n := by
    rw [hsNorm_sq_wit hlaw (hwX.sub hwY) (ae_emb_sub huX huY), Bfull_sub, hv, hXY, hn_def]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdir, hstar, ENNReal.toReal_ofReal (inv_nonneg.2 hn.le),
      ENNReal.toReal_ofReal (by positivity), hY2, hXY2]
    field_simp
  · set β := F.βs m
    have hβ2 : hsNorm (F.law m hm) (β • (X - Y)) ^ 2 = β ^ 2 * (var - n) := by
      rw [hsNorm_sq_wit hlaw ((hwX.sub hwY).smul β) (ae_emb_smul β (ae_emb_sub huX huY)),
        Bfull_smul, Bfull_sub, hv, hXY, hn_def]
      ring
    rw [hβ2]
    unfold cubeResidual
    refine le_antisymm (le_iInf fun Z => le_iInf fun g => le_iInf fun G => le_iInf fun hZ => ?_) ?_
    · have hwZ : Wit (F.law m hm) Z g G := ⟨hZ.1.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2⟩
      obtain ⟨uZ, huZ⟩ := hwZ.exists_vec
      have hb := Bfull_proj hlaw hf hX hP hwX hwY hwZ hZ.1 huX huY huZ
      refine le_trans ?_ (resid_lintegral hSq hlaw (memLp_plaqRho _) β hwZ huZ).symm.le
      rw [hvar_def, ← hb]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := Bfull_self_nonneg (F.law m hm) ((1 : ℝ) • uZ + (-β) • uY)
      rw [Bfull_comb, Bfull_symm (F.law m hm) uZ uY, hn_def] at h2
      nlinarith
    · have hwZ := hwY.smul β
      have huZ := ae_emb_smul β huY
      have hZ : InFdOn (F.law m hm) (internalLinks (centredCubeT R)) (β • Y) :=
        ⟨hwZ.1, fun U e he => by simp [hP.2.2.1.2.1 U e he],
          fun U U' h => by simp only [Pi.smul_apply, hP.2.2.1.2.2 U U' h]⟩
      have hb := Bfull_proj hlaw hf hX hP hwX hwY hwZ hZ huX huY huZ
      refine iInf_le_of_le (β • Y) (iInf_le_of_le (β • gY) (iInf_le_of_le (β • GY)
        (iInf_le_of_le ⟨hZ, hwZ.2.1, hwZ.2.2.1, hwZ.2.2.2⟩ ?_)))
      refine (resid_lintegral hSq hlaw (memLp_plaqRho _) β hwZ huZ).trans_le ?_
      rw [hvar_def, ← hb, Bfull_smul, map_smul, hn_def]
      simp only [smul_eq_mul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring

end YMFlow.M456.Proofs.CubeProblem
