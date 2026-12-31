module

public import YMFlow.M456.Proofs.QuadTransfer.CrossEst
public import YMFlow.M456.Proofs.QuadTransfer.Setup

/-!
# l.quadtransfer: the first and the third term of Bochner's formula

With `D_x(c) = R_cc_x`, `R_aR_bΦ_R = Σ 𝔪(x,y)(D_x(b)D_y(a) + c_y R_aR_bc_x)`, so that
`|∇∂Φ_R|² + N²/2|∂Φ_R|² ≤ Σ 𝔪(x,y)𝔪(x',y')Γ(x,x')Γ(y,y') + C(R) Σ_y|c_y|` pointwise (`cov_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- The index set of `𝔪_R`: the internal links of `Y_R` with the basis. -/
def bI (N R : ℕ) : Finset (Link ℤ × LieIdx N) := boxLinks R ×ˢ Finset.univ

theorem mem_bI {R : ℕ} {x : Link ℤ × LieIdx N} : x ∈ bI N R ↔ InBox R x.1 := by
  simp [bI, mem_boxLinks]

theorem sum_bI {R : ℕ} (F : Link ℤ × LieIdx N → ℝ) :
    ∑ x ∈ bI N R, F x = ∑ e ∈ boxLinks R, ∑ a, F (e, a) := by
  rw [bI, Finset.sum_product]

theorem card_bI (N R : ℕ) : (bI N R).card = (boxLinks R).card * Fintype.card (LieIdx N) := by
  rw [bI, Finset.card_product, Finset.card_univ]

section Algebra

variable {β κ : Type}

/-- `Σ_{a,c} (Σ_{x,y} m(x,y)D_x(c)D_y(a))² = Σ m m' Γ(x,x')Γ(y,y')`. -/
theorem sum_sq_gram (J : Finset κ) (I : Finset β) (m : β → β → ℝ) (D : β → κ → ℝ) :
    ∑ a ∈ J, ∑ c ∈ J, (∑ x ∈ I, ∑ y ∈ I, m x y * (D x c * D y a)) ^ 2 =
      ∑ p ∈ I ×ˢ I, ∑ p' ∈ I ×ˢ I, m p.1 p.2 * m p'.1 p'.2 *
        ((∑ c ∈ J, D p.1 c * D p'.1 c) * ∑ a ∈ J, D p.2 a * D p'.2 a) := by
  have h1 : ∀ a ∈ J, ∀ c ∈ J, (∑ x ∈ I, ∑ y ∈ I, m x y * (D x c * D y a)) ^ 2 =
      ∑ p ∈ I ×ˢ I, ∑ p' ∈ I ×ˢ I, m p.1 p.2 * (D p.1 c * D p.2 a) * (m p'.1 p'.2 * (D p'.1 c * D p'.2 a)) := by
    intro a _ c _
    rw [← Finset.sum_product', sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => h1 a ha c hc]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `Σ(T + E)² ≤ ΣT² + (2τ + e)e` for `|T| ≤ τ`, `Σ|E| ≤ e`. -/
theorem sum_sq_perturb [Fintype κ] (T E : κ → κ → ℝ) {τ e : ℝ} (hτ : 0 ≤ τ) (hT : ∀ a b, |T a b| ≤ τ)
    (hE : ∑ a, ∑ b, |E a b| ≤ e) :
    ∑ a, ∑ b, (T a b + E a b) ^ 2 ≤ ∑ a, ∑ b, T a b ^ 2 + (2 * τ + e) * e := by
  have he : 0 ≤ e := (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _).trans hE
  have hE1 : ∀ a b, |E a b| ≤ e := fun a b =>
    ((Finset.single_le_sum (f := fun b => |E a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |E a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a))).trans hE
  have hpt : ∀ a b, (T a b + E a b) ^ 2 ≤ T a b ^ 2 + (2 * τ + e) * |E a b| := by
    intro a b
    have h1 : T a b * E a b ≤ τ * |E a b| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hT a b) (abs_nonneg _))
    have h2 : E a b ^ 2 ≤ e * |E a b| := by
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hE1 a b) (abs_nonneg _)
    nlinarith
  calc _ ≤ ∑ a, ∑ b, (T a b ^ 2 + (2 * τ + e) * |E a b|) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
    _ = ∑ a, ∑ b, T a b ^ 2 + (2 * τ + e) * ∑ a, ∑ b, |E a b| := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by gcongr

end Algebra

/-- `Σ_{a,b}‖[u_a,u_b]‖`. -/
def cQ (N : ℕ) : ℝ := ∑ i : LieIdx N, ∑ j : LieIdx N, ‖YMFlow.Lib.SUChart.br_HSForm (bs N i) (bs N j)‖

theorem cQ_nonneg (N : ℕ) : 0 ≤ cQ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_sum_cmp {ι : Type} (x : ι → Lie N) (e : ι) : ‖x e‖ ≤ ∑ i, |cmp x (e, i)| := by
  conv_lhs => rw [← (bs N).sum_repr' (x e)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, (bs N).orthonormal.1 i, mul_one, Real.norm_eq_abs, real_inner_comm]
  rfl

/-- `Σ_{a,b}|Q_ab| ≤ cQ Σ_c|x_c|` for the bracket term of the connection. -/
theorem sum_abs_qf_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Lie N) :
    ∑ a, ∑ b, |qf x a b| ≤ cQ N * ∑ c, |cmp x c| := by
  have h1 : ∀ a b : HS.VecIdx ι N, |qf x a b| ≤ if a.1 = b.1 then
      ‖x a.1‖ * ‖YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2)‖ else 0 := by
    intro a b
    unfold qf
    split_ifs with h
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_real_inner_le_norm (x a.1) (YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2))
      have := abs_nonneg (inner ℝ (x a.1) (YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2)))
      linarith
    · simp
  calc ∑ a, ∑ b, |qf x a b| ≤ ∑ a : HS.VecIdx ι N, ∑ b : HS.VecIdx ι N, if a.1 = b.1 then
        ‖x a.1‖ * ‖YMFlow.Lib.SUChart.br_HSForm (bs N a.2) (bs N b.2)‖ else 0 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
    _ = cQ N * ∑ e, ‖x e‖ := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [cQ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_eq Finset.univ e, if_pos (Finset.mem_univ _), mul_comm]
    _ ≤ cQ N * ∑ e, ∑ i, |cmp x (e, i)| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => norm_le_sum_cmp x e) (cQ_nonneg N)
    _ = _ := by rw [Fintype.sum_prod_type]

section Phi

variable {L : ℕ+} {R : ℕ}

/-- `Σ_y|c_y|`. -/
def tt (L : ℕ+) (N R : ℕ) (U : Field (Torus L) (SU N)) : ℝ := ∑ y ∈ bI N R, |cfun L R y U|

theorem tt_nonneg (U : Field (Torus L) (SU N)) : 0 ≤ tt L N R U := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The gradient of `Φ_R` over the index set `bI`. -/
theorem vD_Phi' (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    (c : HS.VecIdx (Link (Torus L)) N) (U : Field (Torus L) (SU N)) :
    vD (Phi L R m) c U = ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (cfun L R x) c U * cfun L R y U := by
  rw [vD_Phi hL hm, sum_bI]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by rw [sum_bI]

/-- The second derivatives of `Φ_R`. -/
theorem vD_vD_Phi (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    (c a : HS.VecIdx (Link (Torus L)) N) (U : Field (Torus L) (SU N)) :
    vD (vD (Phi L R m) c) a U = ∑ x ∈ bI N R, ∑ y ∈ bI N R,
      (m x y * (vD (cfun L R x) c U * vD (cfun L R y) a U) +
        m x y * vD (vD (cfun L R x) c) a U * cfun L R y U) := by
  have hs : ∀ x ∈ bI N R, HS.IsSmooth (cfun (N := N) L R x) := fun x hx => isSmooth_cfun hL (mem_bI.1 hx)
  have h0 : vD (Phi L R m) c = fun V => ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (cfun L R x) c V * cfun L R y V :=
    funext fun V => vD_Phi' hL hm c V
  have ht : ∀ x ∈ bI N R, ∀ y ∈ bI N R,
      HS.IsSmooth (fun V => m x y * vD (cfun L R x) c V * cfun L R y V) := fun x hx y hy =>
    isSmooth_mul (isSmooth_mul (isSmooth_const _) (isSmooth_vD (hs x hx) c)) (hs y hy)
  rw [h0]
  change HS.vDeriv _ U (HS.basisAt a) = _
  rw [vDeriv_sum _ fun x hx => isSmooth_sum _ fun y hy => ht x hx y hy]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [vDeriv_sum _ fun y hy => ht x hx y hy]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [vDeriv_mul (isSmooth_mul (isSmooth_const _) (isSmooth_vD (hs x hx) c)) (hs y hy),
    vDeriv_const_mul (isSmooth_vD (hs x hx) c)]
  change m x y * vD (vD (cfun L R x) c) a U * cfun L R y U + m x y * vD (cfun L R x) c U * vD (cfun L R y) a U = _
  ring

/-- `Σ_{a,b}|R_bR_ac_x| ≤ C_2(R)`. -/
def cD2 (N R : ℕ) : ℝ := cK0 N * (cU N * (2 * (boxLinks R).card + 4 : ℕ)) ^ 2 * (4 * R * ((1 / (N : ℝ)) * cB N))

theorem cD2_nonneg (N R : ℕ) : 0 ≤ cD2 N R := by
  unfold cD2
  have := cK0_nonneg N; have := cB_nonneg N
  positivity

theorem sum_abs_vD_vD_cfun_le (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (U : Field (Torus L) (SU N)) : ∑ a, ∑ b, |vD (vD (cfun L R x) a) b U| ≤ cD2 N R := by
  have : cfun (N := N) L R x = wsf (cW L x) := funext (cfun_eq hL hx)
  rw [this]
  refine (sum_abs_vD_vD_wsf_le (nlkLe_cW hx) U).trans ?_
  exact mul_le_mul_of_nonneg_left (mass_cW_le hx) (mul_nonneg (cK0_nonneg N) (sq_nonneg _))

/-- `|Σ_xΣ_y m(x,y)p_xq_y| ≤ MΣ|p|Σ|q|`. -/
theorem abs_sum_sum_le {β : Type} (I : Finset β) {m : β → β → ℝ} {M : ℝ} (hM : ∀ x y, |m x y| ≤ M) (p q : β → ℝ) :
    |∑ x ∈ I, ∑ y ∈ I, m x y * p x * q y| ≤ M * (∑ x ∈ I, |p x|) * ∑ y ∈ I, |q y| := by
  calc _ ≤ ∑ x ∈ I, ∑ y ∈ I, |m x y * p x * q y| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, M * |p x| * |q y| := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_mul]; gcongr; exact hM x y
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem sum_abs_vD_Phi_le (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y, |m x y| ≤ M) (U : Field (Torus L) (SU N)) :
    ∑ c, |vD (Phi L R m) c U| ≤ M * ((bI N R).card * cD N R) * tt L N R U := by
  calc ∑ c, |vD (Phi L R m) c U| ≤ ∑ c, M * (∑ x ∈ bI N R, |vD (cfun L R x) c U|) * tt L N R U :=
        Finset.sum_le_sum fun c _ => by
          rw [vD_Phi' hL hm]
          exact abs_sum_sum_le (bI N R) hM (fun x => vD (cfun L R x) c U) (fun y => cfun L R y U)
    _ = M * (∑ x ∈ bI N R, ∑ c, |vD (cfun L R x) c U|) * tt L N R U := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
        have := tt_nonneg (R := R) U
        gcongr
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x hx => sum_abs_vD_cfun_le hL (mem_bI.1 hx) U

/-- `C_0(R)`. -/
def cS (N R : ℕ) : ℝ := cK0 N * (4 * R * ((1 / (N : ℝ)) * cB N))

theorem cS_nonneg (N R : ℕ) : 0 ≤ cS N R := by
  unfold cS
  have := cK0_nonneg N; have := cB_nonneg N
  positivity

theorem tt_le (hL : 2 * R < (L : ℕ)) (U : Field (Torus L) (SU N)) : tt L N R U ≤ (bI N R).card * cS N R := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => abs_cfun_le hL (mem_bI.1 hx) U

/-- `Σ_{a,b}|E_ab| ≤ cE(R) Σ_y|c_y|`. -/
def cE (N R : ℕ) (M : ℝ) : ℝ := M * ((bI N R).card * cD2 N R) + cQ N * (M * ((bI N R).card * cD N R))

theorem cE_nonneg (N R : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ cE N R M := by
  unfold cE
  have := cD2_nonneg N R; have := cQ_nonneg N; have := cD_nonneg N R
  positivity

/-- The quadratic main part `Σ 𝔪𝔪ΓΓ`. -/
def mmgg (L : ℕ+) (R : ℕ) (m : LMat N) (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ p ∈ bI N R ×ˢ bI N R, ∑ p' ∈ bI N R ×ˢ bI N R, m p.1 p.2 * m p'.1 p'.2 *
    (gram L R p.1 p'.1 U * gram L R p.2 p'.2 U)

theorem cov_arith {t S e A G Ns main cov v : ℝ} (ht : 0 ≤ t) (hS : t ≤ S) (he : 0 ≤ e) (hN : 0 ≤ Ns)
    (h1 : cov ≤ main + (2 * A + e * t) * (e * t)) (h2 : v ≤ G ^ 2 * S * t) :
    cov + Ns * v ≤ main + ((2 * A + e * S) * e + Ns * (G ^ 2 * S)) * t := by
  have h3 : (e * t) * (e * t) ≤ (e * S) * (e * t) := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h2 hN
  linarith

/-- The constant of `cov_le`. -/
def cCov (N R : ℕ) (M : ℝ) : ℝ :=
  (2 * (M * ((bI N R).card * cD N R) * ((bI N R).card * cD N R)) + cE N R M * ((bI N R).card * cS N R)) * cE N R M +
    (N : ℝ) ^ 2 / 2 * ((M * ((bI N R).card * cD N R)) ^ 2 * ((bI N R).card * cS N R))

theorem cCov_nonneg (N R : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ cCov N R M := by
  unfold cCov
  have := cE_nonneg N R hM; have := cS_nonneg N R; have := cD_nonneg N R
  positivity

/-- **The first and the third term of Bochner's formula**, pointwise. -/
theorem cov_le (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y, |m x y| ≤ M) (U : Field (Torus L) (SU N)) :
    _root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi L R m)) U +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (gradField (Phi L R m) U) ≤
      mmgg L R m U + cCov N R M * tt L N R U := by
  have hΦ := isSmooth_Phi (N := N) hL m
  have hcmp : ∀ c, cmp (gradField (Phi L R m) U) c = vD (Phi L R m) c U := fun c => cmp_gradField hΦ U c
  have hxc : ∀ c, xc (gradField (Phi L R m)) c = vD (Phi L R m) c := fun c =>
    funext fun V => cmp_gradField hΦ V c
  have ht0 := tt_nonneg (R := R) U
  have hcD := cD_nonneg N R
  set n : ℝ := ((bI N R).card : ℝ) with hn
  have hG := sum_abs_vD_Phi_le hL hm hM0 hM U
  -- the main part and the error
  set T : HS.VecIdx (Link (Torus L)) N → HS.VecIdx (Link (Torus L)) N → ℝ := fun a b =>
    ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * (vD (cfun L R x) b U * vD (cfun L R y) a U) with hTdef
  set E : HS.VecIdx (Link (Torus L)) N → HS.VecIdx (Link (Torus L)) N → ℝ := fun a b =>
    ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (vD (cfun L R x) b) a U * cfun L R y U +
      qf (gradField (Phi L R m) U) a b with hEdef
  have hdec : _root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi L R m)) U = ∑ a, ∑ b, (T a b + E a b) ^ 2 := by
    rw [covDerivSq_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hxc, vD_vD_Phi hL hm]
    simp only [Finset.sum_add_distrib, hTdef, hEdef]
    ring
  have hT : ∀ a b, |T a b| ≤ M * (n * cD N R) * (n * cD N R) := by
    intro a b
    have hb : ∀ c, ∑ x ∈ bI N R, |vD (cfun L R x) c U| ≤ n * cD N R := fun c => by
      rw [hn, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx => abs_vD_cfun_le hL (mem_bI.1 hx) c U
    have h := abs_sum_sum_le (bI N R) hM (fun x => vD (cfun L R x) b U) (fun y => vD (cfun L R y) a U)
    simp only [mul_assoc] at h
    refine h.trans ?_
    rw [← mul_assoc]
    gcongr
    · exact hb b
    · exact hb a
  have hE : ∑ a, ∑ b, |E a b| ≤ cE N R M * tt L N R U := by
    have h1 : ∑ a, ∑ b, |∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (vD (cfun L R x) b) a U * cfun L R y U| ≤
        M * (n * cD2 N R) * tt L N R U := by
      calc _ ≤ ∑ a, ∑ b, M * (∑ x ∈ bI N R, |vD (vD (cfun L R x) b) a U|) * tt L N R U :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              abs_sum_sum_le (bI N R) hM (fun x => vD (vD (cfun L R x) b) a U) (fun y => cfun L R y U)
        _ = M * (∑ x ∈ bI N R, ∑ b, ∑ a, |vD (vD (cfun L R x) b) a U|) * tt L N R U := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
            congr 2
            rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
        _ ≤ _ := by
            gcongr
            rw [hn, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun x hx => sum_abs_vD_vD_cfun_le hL (mem_bI.1 hx) U
    have h2 := sum_abs_qf_le (gradField (Phi L R m) U)
    simp only [hcmp] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left hG (cQ_nonneg N))
    calc _ ≤ ∑ a, ∑ b, (|∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (vD (cfun L R x) b) a U * cfun L R y U| +
          |qf (gradField (Phi L R m) U) a b|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => abs_add_le _ _
      _ ≤ M * (n * cD2 N R) * tt L N R U + cQ N * (M * (n * cD N R) * tt L N R U) := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add h1 h3
      _ = _ := by rw [cE]; ring
  have hmain : ∑ a, ∑ b, T a b ^ 2 = mmgg L R m U :=
    sum_sq_gram Finset.univ (bI N R) m fun x c => vD (cfun L R x) c U
  have hS := tt_le (N := N) hL U
  have hcE := cE_nonneg N R hM0
  have h1 := sum_sq_perturb T E (by positivity) hT hE
  have h2 : HS.vNormSq (gradField (Phi L R m) U) ≤
      (M * (n * cD N R)) ^ 2 * (n * cS N R) * tt L N R U := by
    rw [vNormSq_eq]
    simp only [hcmp]
    have h3 : ∑ c, vD (Phi L R m) c U ^ 2 ≤ (∑ c, |vD (Phi L R m) c U|) ^ 2 := by
      simp only [← sq_abs (vD (Phi L R m) _ U)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    calc _ ≤ (M * (n * cD N R) * tt L N R U) ^ 2 := h3.trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hG 2)
      _ = (M * (n * cD N R)) ^ 2 * (tt L N R U) * tt L N R U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg _)) ht0
  rw [hdec]
  rw [hmain] at h1
  exact cov_arith ht0 hS (cE_nonneg N R hM0) (by positivity) h1 h2

end Phi

end YMFlow.M456.Proofs.QuadTransfer
