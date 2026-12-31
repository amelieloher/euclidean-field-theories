module

public import YMFlow.M456.Proofs.QuadTransfer.Cov

/-!
# l.quadtransfer: the Hessian term of Bochner's formula, pointwise

With `Y_c = α^{1/2}R_cΦ_R(U^♮)` and its flat form `Y⁰_c = Σ 𝔪(x,y) w_x(c) S_y`,
`Hess H(U)(∂Φ_R,∂Φ_R) = Σ Y_cY_{c'} α⁻¹cgm(U^♮)(c,c')` (gauge invariance), and this is `Σ Y⁰_cY⁰_{c'}K(c,c')` up to the
errors of (e.rootderivative) and (e.rootmatrix) (`abs_hess_sub_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-! ### The matrix of the Hessian -/

section Form

variable {L : ℕ+} {H : Field (Torus L) (SU N) → ℝ}

theorem vHess_sum (hH : HS.IsSmooth H) (V : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess H V B = ∑ a, ∑ b, cmp B a * cmp B b * vD (vD H b) a V :=
  vHess_frame hH (X := fun _ => B) V

theorem formMat_hess (hH : HS.IsSmooth H) (V : Field (Torus L) (SU N)) (a b : LinkIdx L N) :
    formMat (HS.vHess H V) a b = (vD (vD H b) a V + vD (vD H a) b V) / 2 := by
  have key : ∀ (h : LinkIdx L N → LinkIdx L N → ℝ) (c d : LinkIdx L N),
      ∑ p, ∑ q, (if c = p then (1 : ℝ) else 0) * (if d = q then (1 : ℝ) else 0) * h p q = h c d := by
    intro h c d
    rw [Finset.sum_eq_single c (fun p _ hp => Finset.sum_eq_zero fun q _ => by
      rw [if_neg (Ne.symm hp)]; ring) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single d (fun q _ hq => by rw [if_neg (Ne.symm hq)]; ring)
        (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have e1 := key (fun p q => vD (vD H q) p V) a b
  have e2 := key (fun p q => vD (vD H q) p V) b a
  change (HS.vHess H V (HS.basisAt a + HS.basisAt b) - HS.vHess H V (HS.basisAt a) -
    HS.vHess H V (HS.basisAt b)) / 2 = _
  rw [← e1, ← e2, vHess_sum hH, vHess_sum hH, vHess_sum hH]
  simp only [cmp_add, cmp_basisAt, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem vHess_eq_formMat (hH : HS.IsSmooth H) (V : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess H V B = ∑ a, ∑ b, cmp B a * cmp B b * formMat (HS.vHess H V) a b := by
  have h1 : ∑ a, ∑ b, cmp B a * cmp B b * vD (vD H a) b V = HS.vHess H V B := by
    rw [vHess_sum hH, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 := vHess_sum hH V B
  simp only [formMat_hess hH]
  have h3 : ∑ a, ∑ b, cmp B a * cmp B b * ((vD (vD H b) a V + vD (vD H a) b V) / 2) =
      (∑ a, ∑ b, cmp B a * cmp B b * vD (vD H b) a V + ∑ a, ∑ b, cmp B a * cmp B b * vD (vD H a) b V) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h3, h1, ← h2]
  ring

theorem continuous_vHess_grad (hH : HS.IsSmooth H) {Φ : Field (Torus L) (SU N) → ℝ} (hΦ : HS.IsSmooth Φ) :
    Continuous fun U => HS.vHess H U (gradField Φ U) := by
  have : (fun U => HS.vHess H U (gradField Φ U)) =
      fun U => ∑ a, ∑ b, vD Φ a U * vD Φ b U * vD (vD H b) a U := funext fun U => by
    rw [vHess_sum hH]
    simp only [cmp_gradField hΦ]
  rw [this]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    ((continuous_vD hΦ a).mul (continuous_vD hΦ b)).mul (continuous_vD (isSmooth_vD hH b) a)

end Form

/-- `|y · By'| ≤ ‖B‖ Σ|y| Σ|y'|`. -/
theorem abs_bilin_le {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (y z : ι → ℝ) :
    |∑ a, ∑ b, y a * z b * B a b| ≤ matOpNorm B * ((∑ a, |y a|) * ∑ b, |z b|) := by
  have hn : ∀ u : ι → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ ≤ ∑ a, |u a| := by
    intro u
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have e : ∑ a, ∑ b, y a * z b * B a b =
      inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ ι)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B (WithLp.toLp 2 z)) := by
    rw [Matrix.toEuclideanCLM_toLp, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  calc _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ *
        (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ (∑ a, |y a|) * (matOpNorm B * ∑ b, |z b|) :=
        mul_le_mul (hn y) (mul_le_mul_of_nonneg_left (hn z) (norm_nonneg _)) (by positivity)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by ring

/-! ### The vectors `Y` and `Y⁰` -/

section Vec

variable {L : ℕ+} {R : ℕ}

/-- The flat derivative `w_x(c)`. -/
def d0 (x c : Link ℤ × LieIdx N) : ℝ := wco x c.1 * (if c.2 = x.2 then 1 else 0)

theorem abs_d0_le {x : Link ℤ × LieIdx N} (hx : InBox R x.1) (c : Link ℤ × LieIdx N) : |d0 x c| ≤ 16 * R := by
  rw [d0, abs_mul]
  refine (mul_le_mul_of_nonneg_left (show |(if c.2 = x.2 then (1 : ℝ) else 0)| ≤ 1 by split_ifs <;> simp)
    (abs_nonneg _)).trans ?_
  rw [mul_one]; exact abs_wco_le hx c.1

/-- `Y⁰_c = Σ 𝔪(x,y)w_x(c)s_y`. -/
def y0 (R : ℕ) (m : LMat N) (s : Link ℤ × LieIdx N → ℝ) (c : Link ℤ × LieIdx N) : ℝ :=
  ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * d0 x c * s y

/-- `(𝔮A)_c = Y⁰_c` for `s = 𝒲₀A`. -/
theorem lmatApply_y0 (hT : Sixth.TreeClaims N) {m : LMat N} (hm : m.SupportedIn R)
    (A : Field ℤ (Lie N)) (c : Link ℤ × LieIdx N) :
    lmatApply (W0conj m) A c = y0 R m (fun y => gw R y.1 y.2 A) c := by
  rw [lmatApply_q hT hm, y0, sum_bI]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single c.2 (fun a _ ha => Finset.sum_eq_zero fun y _ => by
    simp [d0, Ne.symm ha]) (fun h => absurd (Finset.mem_univ _) h), sum_bI]
  refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [d0, if_true, mul_one, wco_eq hT]
  ring

/-- `⟨𝔮A, K𝔮A⟩` over the index set. -/
theorem tsum_qKq' (hT : Sixth.TreeClaims N) {m : LMat N} (hm : m.SupportedIn R) (K : Kern)
    (A : Field ℤ (Lie N)) :
    ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        lmatApply (W0conj m) A xy.1 * scalarCov K xy.1 xy.2 * lmatApply (W0conj m) A xy.2 =
      ∑ c ∈ bI N R, ∑ c' ∈ bI N R, scalarCov K c c' *
        (y0 R m (fun y => gw R y.1 y.2 A) c * y0 R m (fun y => gw R y.1 y.2 A) c') := by
  rw [tsum_eq_sum (s := bI N R ×ˢ bI N R) fun xy hxy => ?_, Finset.sum_product]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [lmatApply_y0 hT hm, lmatApply_y0 hT hm]
    ring
  · simp only [Finset.mem_product, mem_bI, not_and_or] at hxy
    rcases hxy with h | h
    · rw [lmatApply_q_eq_zero hT hm A h, zero_mul, zero_mul]
    · rw [lmatApply_q_eq_zero hT hm A h, mul_zero]

/-- `Y_c = Σ 𝔪(x,y)R_cc_x(U^♮)S_y`. -/
def yv (α : ℝ) (R : ℕ) (m : LMat N) (U : Field (Torus L) (SU N)) (c : Link ℤ × LieIdx N) : ℝ :=
  ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * vD (cfun L R x) (projLink L c.1, c.2) (rootedField 0 R U) *
    sv α R y.1 y.2 U

theorem yv_eq (hT : Sixth.TreeClaims N) (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    (α : ℝ) (U : Field (Torus L) (SU N)) (c : Link ℤ × LieIdx N) :
    yv α R m U c = Real.sqrt α * vD (Phi L R m) (projLink L c.1, c.2) (rootedField 0 R U) := by
  rw [vD_Phi' (by omega) hm, yv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 : sv α R y.1 y.2 U = Real.sqrt α * cfun L R y U := (sqrt_mul_cfun α R y U).symm
  have h2 : cfun L R y (rootedField 0 R U) = cfun L R y U :=
    cfun_gaugeAct_root hT hR hL (mem_bI.1 hy) (torusTreeGauge_root R U) U
  rw [h1, h2]
  ring

theorem vD_Phi_eq_zero (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    {c : HS.VecIdx (Link (Torus L)) N} (hc : c.1 ∉ boxT L R) (U : Field (Torus L) (SU N)) :
    vD (Phi L R m) c U = 0 := by
  rw [vD_Phi' hL hm]
  exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
    rw [vD_cfun_eq_zero hL (mem_bI.1 hx) hc, mul_zero, zero_mul]

/-- **The Hessian term at the rooted field.** -/
theorem hess_eq (hT : Sixth.TreeClaims N) (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    (hmc : m.ConjInv) {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) (hHg : GaugeInv H) {α : ℝ}
    (hα : 0 < α) (U : Field (Torus L) (SU N)) :
    HS.vHess H U (gradField (Phi L R m) U) = ∑ c ∈ bI N R, ∑ c' ∈ bI N R, yv α R m U c * yv α R m U c' *
      (α⁻¹ • formMat (HS.vHess H (rootedField 0 R U))) (projLink L c.1, c.2) (projLink L c'.1, c'.2) := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  have hΦ := isSmooth_Phi (N := N) hL2 m
  have h1 : HS.vHess H U (gradField (Phi L R m) U) =
      HS.vHess H (rootedField 0 R U) (gradField (Phi L R m) (rootedField 0 R U)) :=
    (vHess_gradField_gaugeAct hHg (gaugeInv_Phi hT hR hL hmc) (torusTreeGauge 0 R U) U).symm
  rw [h1, vHess_eq_formMat hH]
  simp only [cmp_gradField hΦ]
  rw [sum_torus_box hL2 _ fun c hc => Finset.sum_eq_zero fun b _ => by
    rw [vD_Phi_eq_zero hL2 hm hc, zero_mul, zero_mul], ← sum_bI (fun c => ∑ b,
      vD (Phi L R m) (projLink L c.1, c.2) (rootedField 0 R U) * vD (Phi L R m) b (rootedField 0 R U) *
        formMat (HS.vHess H (rootedField 0 R U)) (projLink L c.1, c.2) b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_torus_box hL2 _ fun b hb => by rw [vD_Phi_eq_zero hL2 hm hb, mul_zero, zero_mul],
    ← sum_bI (fun c' => vD (Phi L R m) (projLink L c.1, c.2) (rootedField 0 R U) *
      vD (Phi L R m) (projLink L c'.1, c'.2) (rootedField 0 R U) *
        formMat (HS.vHess H (rootedField 0 R U)) (projLink L c.1, c.2) (projLink L c'.1, c'.2))]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [yv_eq hT hR hL hm, yv_eq hT hR hL hm, Matrix.smul_apply, smul_eq_mul]
  have hs : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  field_simp
  rw [sq, hs]

end Vec

end YMFlow.M456.Proofs.QuadTransfer
