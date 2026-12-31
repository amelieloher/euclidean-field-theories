module

public import YMFlow.M456.Proofs.CubeProblem.Solve
import YMFlow.Lib.Haar.PK1

/-!
# x.cubeproblem: `cgm^D_{m,R} = ‖𝖷_{F,R}‖_𝓗^{-2}` (13:121-127)

"Let $\mathsf X_{F,R}$ be the orthogonal projection of~$\mathsf X_F$ onto~$\fd_R$, which represents the
functional on~$\fd_R$" (13:121): `⟨𝖷_{F,R}, 𝖹⟩_𝓗 = ⟨𝖷_F, 𝖹⟩_𝓗 = E[F ∂*𝖹]` for `𝖹 ∈ 𝔡_R`. "Its inner product
with $\mathsf X_{F,R}$ is $\E_m\|\partial F\|^2>0$, so $\mathsf X_{F,R}\ne0$" (13:123): here `E‖∂F‖² > 0`
because otherwise `var F = ⟨𝖷_F, 𝖷_F⟩_𝓗 = E⟨∂F, 𝖷_F⟩ = 0`. For `𝖹 ∈ 𝔡_R` with `E[F ∂*𝖹] = 1`,
`0 ≤ ‖𝖹 - 𝖷_{F,R}/n‖²_𝓗 = ‖𝖹‖²_𝓗 - 1/n`, `n = ‖𝖷_{F,R}‖²_𝓗`, with equality at `𝖷_{F,R}/n` (13:123-125, the
equality case of Cauchy–Schwarz written as a square).
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

section Law

variable {L : ℕ+} {μ : Measure (Field (Torus L) (SU N))}

/-- The projection represents the functional on `𝔡_S` (13:121). -/
theorem Bfull_proj (hμ : HS.IsLaw μ) {f : Field (Torus L) (SU N) → ℝ} (hf : HS.IsSmooth f)
    {S : Set (Link (Torus L))} {X Y Z : Field (Torus L) (SU N) → Field (Torus L) (Lie N)}
    (hX : HS.IsInverse μ (HS.grad f) X) (hP : IsHSProjOn μ S X Y)
    {gX gY gZ : Field (Torus L) (SU N) → ℝ} {GX GY GZ : Field (Torus L) (SU N) → TwoForm L N}
    (hwX : Wit μ X gX GX) (hwY : Wit μ Y gY GY) (hwZ : Wit μ Z gZ GZ) (hZ : InFdOn μ S Z)
    {uX uY uZ : Lp (Fx (Link (Torus L)) N) 2 μ}
    (huX : (uX : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X gX GX)
    (huY : (uY : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb Y gY GY)
    (huZ : (uZ : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb Z gZ GZ) :
    Bfull μ uY uZ = ∫ U, f U * gZ U ∂μ := by
  haveI := hμ.1
  have h := hP.2.2.2 Z hZ
  rw [hsInner_wit hμ (hwX.sub hwY) hwZ (ae_emb_sub huX huY) huZ, map_sub, FunLike.coe_sub,
    Pi.sub_apply, sub_eq_zero] at h
  rw [← h]
  exact Bfull_solution hf hX hwX hwZ huX huZ

/-- `E[F ∂*∂F] = E‖∂F‖² > 0` when a solution has positive energy (13:123). -/
theorem integral_grad_pos {f : Field (Torus L) (SU N) → ℝ} (hf : HS.IsSmooth f)
    {X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} (hX : HS.IsInverse μ (HS.grad f) X)
    {gX : Field (Torus L) (SU N) → ℝ} {GX : Field (Torus L) (SU N) → TwoForm L N}
    (hwX : Wit μ X gX GX) {uX : Lp (Fx (Link (Torus L)) N) 2 μ}
    (huX : (uX : Field (Torus L) (SU N) → Fx (Link (Torus L)) N) =ᵐ[μ] emb X gX GX)
    (hv : 0 < Bfull μ uX uX) {g₀ : Field (Torus L) (SU N) → ℝ}
    (hg₀ : HS.IsDivergence μ (HS.grad f) g₀) : 0 < ∫ U, f U * g₀ U ∂μ := by
  rw [← hg₀.2.2 f hf]
  have e : (fun U => HS.gradPair f U (HS.grad f U)) = fun U => HS.vNormSq (HS.grad f U) :=
    funext fun U => by simp only [HS.gradPair, HS.vNormSq, real_inner_self_eq_norm_sq]
  rw [e]
  refine lt_of_le_of_ne (integral_nonneg fun U => YMFlow.Lib.Misc.vNormSq_nonneg _) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun U => YMFlow.Lib.Misc.vNormSq_nonneg _)
    (integrable_vNormSq hg₀.1)).1 h0.symm
  have hX0 : Bfull μ uX uX = 0 := by
    rw [Bfull_emb huX huX, hX.2.2.2 X hwX.1 gX GX gX GX hwX.2.1 hwX.2.2.1 hwX.2.2.2 hwX.2.1
      hwX.2.2.1 hwX.2.2.2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with U hU
    simp only [Pi.zero_apply, HS.vNormSq] at hU
    have h1 : ∀ e, HS.grad f U e = 0 := fun e => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg ‖HS.grad f U e‖)).1 hU e
        (Finset.mem_univ e)
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    simp [h1]
  linarith

end Law

variable {ε : ℝ} {K : Construction N ε}

/-- The Dirichlet least energy (13:121-127): for a solution `𝖷` and its projection `𝖸` onto `𝔡_R`,
`n = ‖𝖸‖²_𝓗 > 0`, `⟨𝖷, 𝖸⟩_𝓗 = n`, `𝖸` represents the functional on `𝔡_R`, and `cgm^D_{m,R} = 1/n`. -/
theorem dir_core (hForm : M2.HSForm.Stmt N) (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K)
    (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ} (hR : 1 ≤ R) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ))
    {X Y : Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N)}
    (hX : IsSolutionXF (F.law m hm) plaqRho X)
    (hP : IsHSProjOn (F.law m hm) (internalLinks (centredCubeT R)) X Y)
    {gX gY : Field (Torus (F.side m)) (SU N) → ℝ} {GX GY : Field (Torus (F.side m)) (SU N) → TwoForm (F.side m) N}
    (hwX : Wit (F.law m hm) X gX GX) (hwY : Wit (F.law m hm) Y gY GY)
    {uX uY : Lp (Fx (Link (Torus (F.side m))) N) 2 (F.law m hm)}
    (huX : (uX : Field (Torus (F.side m)) (SU N) → Fx (Link (Torus (F.side m))) N) =ᵐ[F.law m hm]
      emb X gX GX)
    (huY : (uY : Field (Torus (F.side m)) (SU N) → Fx (Link (Torus (F.side m))) N) =ᵐ[F.law m hm]
      emb Y gY GY) :
    0 < Bfull (F.law m hm) uY uY ∧ Bfull (F.law m hm) uX uY = Bfull (F.law m hm) uY uY ∧
      F.cgmDir m hm R = ENNReal.ofReal (Bfull (F.law m hm) uY uY)⁻¹ := by
  have hlaw := isLaw_law hC F m hm
  haveI := hlaw.1
  have hf := Lib.Haar.isSmooth_plaqRho (N := N) (F.side m)
  have hv : 0 < Bfull (F.law m hm) uX uX := by
    rw [Bfull_solution_self hB hC F m hm hX hwX huX]
    exact (cgmStar_eq hB hC F m hm hL).1
  have hYon := hP.2.2.1
  have hnY : Bfull (F.law m hm) uY uY = ∫ U, plaqRho U * gY U ∂(F.law m hm) :=
    Bfull_proj hlaw hf hX hP hwX hwY hwY hYon huX huY huY
  have hXY : Bfull (F.law m hm) uX uY = Bfull (F.law m hm) uY uY := by
    rw [hnY]
    exact Bfull_solution hf hX hwX hwY huX huY
  obtain ⟨n, hn_def⟩ : ∃ n, Bfull (F.law m hm) uY uY = n := ⟨_, rfl⟩
  rw [hn_def] at hnY hXY ⊢
  -- `n > 0`, tested against `∂F ∈ 𝔡_R`
  have hn : 0 < n := by
    have hZ₀ := inFdOn_grad hForm F m hm hR hL
    obtain ⟨g₀, G₀, hw₀⟩ := exists_wit hZ₀.1
    obtain ⟨u₀, hu₀⟩ := hw₀.exists_vec
    have hc := Bfull_proj hlaw hf hX hP hwX hwY hw₀ hZ₀ huX huY hu₀
    have hc0 := integral_grad_pos hf hX hwX huX hv hw₀.2.1
    rw [← hc] at hc0
    refine lt_of_le_of_ne (hn_def ▸ Bfull_self_nonneg (F.law m hm) uY) fun h0 => ?_
    obtain ⟨c, hc_def⟩ : ∃ c, Bfull (F.law m hm) uY u₀ = c := ⟨_, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q, Bfull (F.law m hm) u₀ u₀ = q := ⟨_, rfl⟩
    rw [hc_def] at hc0
    have h2 := Bfull_self_nonneg (F.law m hm) ((1 : ℝ) • u₀ + (-(q + 1) / (2 * c)) • uY)
    rw [Bfull_comb, Bfull_symm (F.law m hm) u₀ uY, hn_def, ← h0, hc_def, hq_def] at h2
    have h3 : 2 * 1 * (-(q + 1) / (2 * c)) * c = -(q + 1) := by field_simp
    simp only [one_pow, one_mul, mul_zero, add_zero] at h2
    linarith
  refine ⟨hn, hXY, ?_⟩
  unfold Flow.cgmDir leastEnergyIn HS.leastEnergyIn
  refine le_antisymm ?_ ?_
  · have hwZ := hwY.smul n⁻¹
    have huZ := ae_emb_smul n⁻¹ huY
    have hint : ∫ U, plaqRho U * (n⁻¹ • gY) U ∂(F.law m hm) = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ n⁻¹]
      rw [integral_const_mul, ← hnY, inv_mul_cancel₀ hn.ne']
    refine (iInf₂_le (n⁻¹ • Y) ⟨hwZ.1, fun U e he => by simp [hYon.2.1 U e he],
      fun U U' h => by simp only [Pi.smul_apply, hYon.2.2 U U' h], n⁻¹ • gY, hwZ.2.1, hint⟩).trans_eq ?_
    rw [energy_wit hlaw hwZ huZ, Bfull_smul, hn_def]
    congr 1
    field_simp
  · refine le_iInf₂ fun Z hZ => ?_
    obtain ⟨hZd, hoff, hdep, g, hg, h1⟩ := hZ
    obtain ⟨G, hG, hG2⟩ := hZd.2.2.2
    have hwZ : Wit (F.law m hm) Z g G := ⟨hZd, hg, hG, hG2⟩
    obtain ⟨uZ, huZ⟩ := hwZ.exists_vec
    have hb : Bfull (F.law m hm) uY uZ = 1 := by
      rw [Bfull_proj hlaw hf hX hP hwX hwY hwZ ⟨hZd, hoff, hdep⟩ huX huY huZ, h1]
    rw [energy_wit hlaw hwZ huZ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Bfull_self_nonneg (F.law m hm) ((1 : ℝ) • uZ + (-n⁻¹) • uY)
    rw [Bfull_comb, Bfull_symm (F.law m hm) uZ uY, hb, hn_def] at h2
    have h3 : (-n⁻¹) ^ 2 * n = n⁻¹ := by field_simp
    simp only [one_pow, one_mul, mul_one] at h2
    linarith

/-- Conjunct 5: every projection `𝖷_{F,R}` has `‖𝖷_{F,R}‖_𝓗 > 0` and
`cgm^D_{m,R} = ‖𝖷_{F,R}‖_𝓗^{-2}` (13:125). -/
theorem dir_norm (hForm : M2.HSForm.Stmt N) (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K)
    (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ} (hR : 1 ≤ R) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ))
    (Y : Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N))
    (hY : IsSolutionXFR (F.law m hm) plaqRho R Y) :
    0 < hsNorm (F.law m hm) Y ∧ F.cgmDir m hm R = ENNReal.ofReal (hsNorm (F.law m hm) Y ^ 2)⁻¹ := by
  obtain ⟨X, hX, hP⟩ := hY
  have hlaw := isLaw_law hC F m hm
  obtain ⟨gX, GX, hwX⟩ := exists_wit hP.2.1
  obtain ⟨uX, huX⟩ := hwX.exists_vec
  obtain ⟨gY, GY, hwY⟩ := exists_wit hP.2.2.1.1
  obtain ⟨uY, huY⟩ := hwY.exists_vec
  obtain ⟨hn, -, hdir⟩ := dir_core hForm hB hC F m hm hR hL hX hP hwX hwY huX huY
  have hsq := hsNorm_sq_wit hlaw hwY huY
  refine ⟨?_, by rw [hdir, hsq]⟩
  have h0 : 0 ≤ hsNorm (F.law m hm) Y := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h] at hsq
    linarith

end YMFlow.M456.Proofs.CubeProblem
