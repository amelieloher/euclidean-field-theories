module

public import YMFlow.M456.Proofs.MovingMoments.Lip
public import YMFlow.M456.Proofs.MovingMoments.Hess
public import YMFlow.M456.Proofs.MovingMoments.Tree
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.SUChart.SUChart08
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# l.movingmoments: the covariant derivative of `𝖵`

The components `⟨Ad_{g_U(x)}^{-1}F, ξ⟩` of `𝖵` are Lipschitz along the curves `t ↦ e^{tB}U` with constant
`|ξ| ‖pr‖ 2|F| · 4R · b` (`Lip`), so their derivatives are bounded by the same number, and the sum of the
squares of the derivatives in all the directions `u_a` at all links is at most `(4R|ξ|‖pr‖2|F|N)²` (the
gradient bound by duality). With the bracket term of `|∇𝖵|²` (M2 `covDerivSq`, 02:123-127) this gives
`|∇𝖵|² ≤ D c² (1+R)² Σ_e |F_e|²` with `D` depending only on `N` (13:270).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.Lib.SUChart YMFlow.Lib.Haar

variable {N : ℕ}

theorem exists_skew_bound : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ M : Mat N, ‖skewPart M‖ ≤ κ * ‖M‖ := by
  let T : Mat N →ₗ[ℝ] Lie N :=
    { toFun := skewPart, map_add' := skewPart_add, map_smul' := skewPart_smul }
  obtain ⟨C, hC, h⟩ := SemilinearMapClass.bound_of_continuous T (LinearMap.continuous_of_finiteDimensional T)
  exact ⟨C, hC.le, h⟩

/-- A bound for the norm of the projection `pr` (`skewPart`). -/
def skC (N : ℕ) : ℝ := Classical.choose (exists_skew_bound (N := N))

theorem skC_nonneg : 0 ≤ skC N := (Classical.choose_spec (exists_skew_bound (N := N))).1

theorem norm_skewPart_le (M : Mat N) : ‖skewPart M‖ ≤ skC N * ‖M‖ :=
  (Classical.choose_spec (exists_skew_bound (N := N))).2 M

/-- `|Ad_{P₁}^{-1}F - Ad_{P₀}^{-1}F| ≤ ‖pr‖ 2|F| |P₁ - P₀|`. -/
theorem adInv_lip (P0 P1 : SU N) (F : Lie N) :
    ‖adSU P1⁻¹ F - adSU P0⁻¹ F‖ ≤ skC N * (2 * ‖F.mat‖ * ‖(P1 : Mat N) - P0‖) := by
  rw [adSU_inv_eq, adSU_inv_eq, ← map_sub]
  refine (norm_skewPart_le _).trans (mul_le_mul_of_nonneg_left ?_ skC_nonneg)
  have e : star (P1 : Mat N) * F.mat * P1 - star (P0 : Mat N) * F.mat * P0 =
      star ((P1 : Mat N) - P0) * F.mat * P1 + star (P0 : Mat N) * (F.mat * ((P1 : Mat N) - P0)) := by
    rw [star_sub]; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖star ((P1 : Mat N) - P0) * F.mat * P1‖ ≤ ‖(P1 : Mat N) - P0‖ * ‖F.mat‖ := by
    rw [norm_mat_mul]
    exact (Matrix.frobenius_norm_mul _ _).trans (by rw [norm_star_mat])
  have h2 : ‖star (P0 : Mat N) * (F.mat * ((P1 : Mat N) - P0))‖ ≤ ‖F.mat‖ * ‖(P1 : Mat N) - P0‖ := by
    rw [← coe_inv_SU, norm_mul_mat]
    exact Matrix.frobenius_norm_mul _ _
  linarith

/-- The derivative of a component of `Ad_{g_U}^{-1}F` along `B`, `|B_e| ≤ b`, for `g` of speed `K`. -/
theorem abs_vDeriv_adInv_le {ι : Type} {g : (ι → SU N) → SU N} {K : ℝ} (hg : CurveLip g K)
    (hK : 0 ≤ K) (F ξ : Lie N) (U : ι → SU N) (B : ι → Lie N) (b : ℝ) (hb : 0 ≤ b)
    (hB : ∀ e, ‖(B e).mat‖ ≤ b) :
    |HS.vDeriv (fun V => inner ℝ (adSU (g V)⁻¹ F) ξ) U B| ≤
      ‖ξ‖ * skC N * (2 * ‖F.mat‖) * K * b := by
  set C := ‖ξ‖ * skC N * (2 * ‖F.mat‖) * K * b
  have hC : 0 ≤ C := by have := skC_nonneg (N := N); positivity
  have hlip : LipschitzWith (Real.toNNReal C)
      (fun t : ℝ => inner ℝ (adSU (g (HS.expMul (t • B) U))⁻¹ F) ξ) := by
    refine LipschitzWith.of_dist_le_mul fun t s => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC, ← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := adInv_lip (g (HS.expMul (s • B) U)) (g (HS.expMul (t • B) U)) F
    have h2 := hg U B b hb hB s t
    have h3 : skC N * (2 * ‖F.mat‖ * ‖((g (HS.expMul (t • B) U) : SU N) : Mat N) -
        g (HS.expMul (s • B) U)‖) ≤ skC N * (2 * ‖F.mat‖ * (K * b * |t - s|)) := by have := skC_nonneg (N := N); gcongr
    calc ‖adSU (g (HS.expMul (t • B) U))⁻¹ F - adSU (g (HS.expMul (s • B) U))⁻¹ F‖ * ‖ξ‖
        ≤ (skC N * (2 * ‖F.mat‖ * (K * b * |t - s|))) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (norm_nonneg _)
      _ = C * |t - s| := by simp only [C]; ring
  have := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hlip
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ hC] at this
  exact this

/-- The gradient bound by duality: if `|∂_Bφ(U)| ≤ Λ b` whenever `|B_e| ≤ b`, then
`Σ_a (∂_{u_a}φ(U))² ≤ (ΛN)²`. -/
theorem sum_sq_vDeriv_le {L : ℕ+} (hN : 0 < N) {φ : Field (Torus L) (SU N) → ℝ} (hφ : HS.IsSmooth φ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (U : Field (Torus L) (SU N))
    (h : ∀ (B : Field (Torus L) (Lie N)) (b : ℝ), 0 ≤ b → (∀ e, ‖(B e).mat‖ ≤ b) →
      |HS.vDeriv φ U B| ≤ Λ * b) :
    ∑ a, HS.vDeriv φ U (HS.basisAt a) ^ 2 ≤ (Λ * N) ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : HS.VecIdx (Link (Torus L)) N → ℝ, w = fun a => HS.vDeriv φ U (HS.basisAt a) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ a, w a ^ 2 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Field (Torus L) (Lie N), Bs = ∑ a, w a • HS.basisAt a := ⟨_, rfl⟩
  have hc : ∀ a, cmp Bs a = w a := fun a => by rw [hBs]; exact YMFlow.Lib.Haar.cmp_sum_smul w a
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun a _ => sq_nonneg _
  have hval : HS.vDeriv φ U Bs = S := by
    rw [vDeriv_eq_sum hφ, hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc, hw]
    ring
  have hBe : ∀ e, ‖(Bs e).mat‖ ≤ N * Real.sqrt S := by
    intro e
    refine (norm_mat_le hN _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg (Bs e))]
    apply Real.sqrt_le_sqrt
    rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_eq_sum_cmp]
    simp only [hc]
    rw [hS, Fintype.sum_prod_type]
    calc ∑ i, w (e, i) * w (e, i) = ∑ i, w (e, i) ^ 2 := by simp only [sq]
      _ ≤ ∑ e', ∑ i, w (e', i) ^ 2 :=
          Finset.single_le_sum (f := fun e' => ∑ i, w (e', i) ^ 2)
            (fun e' _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ e)
  have hle := h Bs (N * Real.sqrt S) (by positivity) hBe
  rw [hval, abs_of_nonneg hS0] at hle
  have hq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  have hq0 := Real.sqrt_nonneg S
  have hqle : Real.sqrt S ≤ Λ * N := by
    rcases hq0.lt_or_eq with hpos | hzero
    · refine le_of_mul_le_mul_right ?_ hpos
      calc Real.sqrt S * Real.sqrt S = S := by rw [← sq, hq]
        _ ≤ Λ * (N * Real.sqrt S) := hle
        _ = Λ * N * Real.sqrt S := by ring
    · rw [← hzero]; positivity
  rw [show ∑ a, HS.vDeriv φ U (HS.basisAt a) ^ 2 = S by rw [hS, hw], ← hq]
  exact pow_le_pow_left₀ hq0 hqle 2

theorem exists_br_bound (A : Lie N) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ B : Lie N, ‖br_HSForm A B‖ ≤ κ * ‖B‖ := by
  let T : Lie N →ₗ[ℝ] Lie N :=
    { toFun := br_HSForm A, map_add' := br_add_right A, map_smul' := fun c B => br_smul_right A B c }
  obtain ⟨C, hC, h⟩ := SemilinearMapClass.bound_of_continuous T (LinearMap.continuous_of_finiteDimensional T)
  exact ⟨C, hC.le, h⟩

/-- A bound for the brackets with the elements of the basis. -/
def brC (N : ℕ) : ℝ := ∑ A : LieIdx N, Classical.choose (exists_br_bound (lieBasis N A))

theorem brC_nonneg : 0 ≤ brC N :=
  Finset.sum_nonneg fun A _ => (Classical.choose_spec (exists_br_bound (lieBasis N A))).1

theorem abs_lieBracketPair_le (C A : LieIdx N) (B : Lie N) :
    |lieBracketPair (lieBasis N C) (lieBasis N A) B| ≤ brC N * ‖B‖ := by
  rw [lieBracketPair_eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(lieBasis N).orthonormal.1 C, one_mul]
  refine ((Classical.choose_spec (exists_br_bound (lieBasis N A))).2 B).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun A => Classical.choose (exists_br_bound (lieBasis N A)))
    (fun A _ => (Classical.choose_spec (exists_br_bound (lieBasis N A))).1) (Finset.mem_univ A)

section Field

variable {L : ℕ+}

/-- The derivatives of one component of `𝖵 = Vf c z R F` (13:272). -/
theorem sum_sq_deriv_Vf_le (hN : 0 < N) (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) (C : LieIdx N) :
    ∑ a, HS.vDeriv (fun V => inner ℝ (Vf c z R F V e) (lieBasis N C)) U (HS.basisAt a) ^ 2 ≤
      (|c| * skC N * (2 * ‖(F e).mat‖) * (4 * R) * N) ^ 2 := by
  have hfun : (fun V => inner ℝ (Vf c z R F V e) (lieBasis N C)) =
      fun V => c * inner ℝ (adSU (torusTreeGauge z R V e.1)⁻¹ (F e)) (lieBasis N C) := by
    funext V
    simp only [Vf, real_inner_smul_left]
  rw [hfun]
  have hs : HS.IsSmooth (fun V => c * inner ℝ (adSU (torusTreeGauge z R V e.1)⁻¹ (F e)) (lieBasis N C)) :=
    isSmooth_mul (isSmooth_const c) (isSmooth_adTree z R e.1 (F e) (lieBasis N C))
  have hk := skC_nonneg (N := N)
  refine sum_sq_vDeriv_le hN hs (by positivity) U fun B b hb hB => ?_
  have h := abs_vDeriv_adInv_le (curveLip_treeGauge z R e.1) (by positivity) (F e) (lieBasis N C) U B b
    hb hB
  rw [(lieBasis N).orthonormal.1 C, one_mul] at h
  unfold HS.vDeriv at h ⊢
  rw [deriv_const_mul_field', abs_mul]
  calc |c| * |deriv (fun t : ℝ => inner ℝ (adSU (torusTreeGauge z R (HS.expMul (t • B) U) e.1)⁻¹ (F e))
        (lieBasis N C)) 0| ≤ |c| * (skC N * (2 * ‖(F e).mat‖) * (4 * R) * b) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |c| * skC N * (2 * ‖(F e).mat‖) * (4 * R) * b := by ring

/-- The bracket part of `|∇𝖵|²` at one direction. -/
theorem sum_sq_br_le (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) (a : HS.VecIdx (Link (Torus L)) N) :
    ∑ c' : HS.VecIdx (Link (Torus L)) N, (if a.1 = c'.1 then (1 / 2 : ℝ) *
        lieBracketPair (lieBasis N c'.2) (lieBasis N a.2) (Vf c z R F U a.1) else 0) ^ 2 ≤
      Fintype.card (LieIdx N) * (brC N ^ 2 * (c ^ 2 * ‖F a.1‖ ^ 2)) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a.1 (fun e' _ he' => Finset.sum_eq_zero fun C _ => by
    rw [if_neg (Ne.symm he'), sq, mul_zero]) (by simp)]
  have hb : ∀ C : LieIdx N, ((if a.1 = a.1 then (1 / 2 : ℝ) *
      lieBracketPair (lieBasis N C) (lieBasis N a.2) (Vf c z R F U a.1) else 0) ^ 2) ≤
      brC N ^ 2 * (c ^ 2 * ‖F a.1‖ ^ 2) := by
    intro C
    rw [if_pos rfl]
    have h := abs_lieBracketPair_le C a.2 (Vf c z R F U a.1)
    rw [norm_Vf] at h
    have h0 : 0 ≤ brC N * (|c| * ‖F a.1‖) := mul_nonneg brC_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    have h2 : (lieBracketPair (lieBasis N C) (lieBasis N a.2) (Vf c z R F U a.1)) ^ 2 ≤
        (brC N * (|c| * ‖F a.1‖)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc ((1 / 2 : ℝ) * lieBracketPair (lieBasis N C) (lieBasis N a.2) (Vf c z R F U a.1)) ^ 2
        ≤ (brC N * (|c| * ‖F a.1‖)) ^ 2 := by nlinarith [sq_nonneg (lieBracketPair (lieBasis N C)
          (lieBasis N a.2) (Vf c z R F U a.1))]
      _ = brC N ^ 2 * (c ^ 2 * ‖F a.1‖ ^ 2) := by rw [mul_pow, mul_pow, sq_abs]
  calc ∑ C : LieIdx N, _ ≤ ∑ _C : LieIdx N, brC N ^ 2 * (c ^ 2 * ‖F a.1‖ ^ 2) :=
        Finset.sum_le_sum fun C _ => hb C
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The constant of the bound of `|∇𝖵|²`, depending only on `N`. -/
def cdC (N : ℕ) : ℝ :=
  2 * Fintype.card (LieIdx N) * (8 * skC N * (N : ℝ) ^ 2) ^ 2 + 2 * Fintype.card (LieIdx N) ^ 2 * brC N ^ 2

theorem cdC_nonneg : 0 ≤ cdC N := by unfold cdC; positivity

/-- `|∇𝖵|² ≤ D c² (1+R)² Σ_e |F_e|²` (13:272), `D = cdC N`. -/
theorem covDerivSq_Vf_le (hN : 0 < N) (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) :
    M2.HSForm.covDerivSq (Vf c z R F) U ≤ cdC N * c ^ 2 * (1 + R) ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
  unfold M2.HSForm.covDerivSq
  set d : HS.VecIdx (Link (Torus L)) N → HS.VecIdx (Link (Torus L)) N → ℝ := fun a c' =>
    HS.vDeriv (fun V => inner ℝ (Vf c z R F V c'.1) (lieBasis N c'.2)) U (HS.basisAt a) with hd
  set b : HS.VecIdx (Link (Torus L)) N → HS.VecIdx (Link (Torus L)) N → ℝ := fun a c' =>
    if a.1 = c'.1 then (1 / 2 : ℝ) * lieBracketPair (lieBasis N c'.2) (lieBasis N a.2) (Vf c z R F U a.1)
    else 0 with hb
  set k : ℝ := (Fintype.card (LieIdx N) : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hs := skC_nonneg (N := N)
  have hR : (R : ℝ) ^ 2 ≤ (1 + R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  have hR1 : (1 : ℝ) ≤ (1 + R) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
  have hS0 : 0 ≤ ∑ e, ‖F e‖ ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have h1 : ∀ a c', (d a c' - b a c') ^ 2 ≤ 2 * d a c' ^ 2 + 2 * b a c' ^ 2 := fun a c' => by
    nlinarith [sq_nonneg (d a c' + b a c')]
  have hD : ∑ c', ∑ a, d a c' ^ 2 ≤ k * (8 * skC N * (N : ℝ) ^ 2) ^ 2 * c ^ 2 * R ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
    calc ∑ c', ∑ a, d a c' ^ 2 ≤ ∑ c' : HS.VecIdx (Link (Torus L)) N,
          (8 * skC N * (N : ℝ) ^ 2) ^ 2 * c ^ 2 * R ^ 2 * ‖F c'.1‖ ^ 2 := by
          refine Finset.sum_le_sum fun c' _ => (sum_sq_deriv_Vf_le hN c z R F U c'.1 c'.2).trans ?_
          have hm : ‖(F c'.1).mat‖ ≤ N * ‖F c'.1‖ := norm_mat_le hN _
          have h0 : 0 ≤ |c| * skC N * (2 * ‖(F c'.1).mat‖) * (4 * R) * N := by positivity
          calc (|c| * skC N * (2 * ‖(F c'.1).mat‖) * (4 * R) * N) ^ 2
              ≤ (|c| * skC N * (2 * (N * ‖F c'.1‖)) * (4 * R) * N) ^ 2 := by
                refine pow_le_pow_left₀ h0 ?_ 2
                gcongr
            _ = _ := by rw [show |c| * skC N * (2 * (N * ‖F c'.1‖)) * (4 * R) * N =
                  |c| * (8 * skC N * (N : ℝ) ^ 2 * R * ‖F c'.1‖) by ring, mul_pow, sq_abs]; ring
      _ = k * (8 * skC N * (N : ℝ) ^ 2) ^ 2 * c ^ 2 * R ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hk]; ring
  have hB : ∑ a, ∑ c', b a c' ^ 2 ≤ k ^ 2 * brC N ^ 2 * c ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
    calc ∑ a, ∑ c', b a c' ^ 2 ≤ ∑ a : HS.VecIdx (Link (Torus L)) N,
          k * (brC N ^ 2 * (c ^ 2 * ‖F a.1‖ ^ 2)) :=
          Finset.sum_le_sum fun a _ => sum_sq_br_le c z R F U a
      _ = k ^ 2 * brC N ^ 2 * c ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hk]; ring
  calc ∑ a, ∑ c', (d a c' - b a c') ^ 2 ≤ ∑ a, ∑ c', (2 * d a c' ^ 2 + 2 * b a c' ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c' _ => h1 a c'
    _ = 2 * ∑ c', ∑ a, d a c' ^ 2 + 2 * ∑ a, ∑ c', b a c' ^ 2 := by
        rw [Finset.sum_comm (f := fun a c' => 2 * d a c' ^ 2 + 2 * b a c' ^ 2)]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun c' a => b a c' ^ 2)]
    _ ≤ 2 * (k * (8 * skC N * (N : ℝ) ^ 2) ^ 2 * c ^ 2 * R ^ 2 * ∑ e, ‖F e‖ ^ 2) +
          2 * (k ^ 2 * brC N ^ 2 * c ^ 2 * ∑ e, ‖F e‖ ^ 2) := by linarith
    _ ≤ cdC N * c ^ 2 * (1 + R) ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
        unfold cdC
        rw [← hk]
        have e1 : 0 ≤ k * (8 * skC N * (N : ℝ) ^ 2) ^ 2 * c ^ 2 * ∑ e, ‖F e‖ ^ 2 := by positivity
        have e2 : 0 ≤ k ^ 2 * brC N ^ 2 * c ^ 2 * ∑ e, ‖F e‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hR e1, mul_le_mul_of_nonneg_left hR1 e2]

end Field

end YMFlow.M456.Proofs.MovingMoments
