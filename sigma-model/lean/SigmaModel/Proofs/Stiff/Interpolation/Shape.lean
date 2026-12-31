module

public import SigmaModel.Proofs.Stiff.Interpolation.Forms
public import SigmaModel.Statements.Stiff.Inverse

/-!
# ConditionalInterpolation: the shape of the interpolated potential
A precision quadratic form in frame coordinates, a small remainder and convex single-site
terms.  Convexity, the Hessian range and the block gradient, P2:L2538–2542.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open SigmaModel.Compact SigmaModel.Stiff

/-- The data of an interpolated potential. -/
structure Shape (ι : Type) (d : ℕ) where
  A : Matrix ι ι ℝ
  e₀ : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)
  e₁ : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)
  t : ℝ
  R : EuclidCoords ι d → ℝ
  s : ι → Amb d → ℝ

namespace Shape

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (S : Shape ι d)

/-- The interpolated precision form. -/
@[expose] noncomputable def form : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ :=
  (1 - S.t) • precForm S.A S.e₀ + S.t • precForm S.A S.e₁

@[expose] noncomputable def W (z : EuclidCoords ι d) : ℝ :=
  S.form z z / 2 + S.R z + ∑ x, S.s x (siteL x z)

/-- The bounds used about the data. -/
structure Good (lam β β₁ M₂ : ℝ) (P : ι → ι → ℝ) : Prop where
  symm : S.A.transpose = S.A
  t_nonneg : 0 ≤ S.t
  t_le : S.t ≤ 1
  lower : ∀ f : ι → ℝ, lam * ∑ x, f x ^ 2 ≤ quadratic S.A f
  R_jets : PolyJets S.R
  R_first : ∀ z x (v : Amb d), |fderiv ℝ S.R z (ins x v)| ≤ β₁ * ‖v‖
  R_second : ∀ z x y (v w : Amb d),
    |fderiv ℝ (fderiv ℝ S.R) z (ins x v) (ins y w)| ≤ β * P x y * ‖v‖ * ‖w‖
  P_nonneg : ∀ x y, 0 ≤ P x y
  P_symm : ∀ x y, P x y = P y x
  s_jets : ∀ x, PolyJets (S.s x)
  s_convex : ∀ x u h, 0 ≤ fderiv ℝ (fderiv ℝ (S.s x)) u h h
  s_bound : ∀ x u h k, |fderiv ℝ (fderiv ℝ (S.s x)) u h k| ≤ M₂ * ‖h‖ * ‖k‖
  β_nonneg : 0 ≤ β
  β₁_nonneg : 0 ≤ β₁
  M₂_nonneg : 0 ≤ M₂

/-- The block envelope of the Hessian. -/
@[expose] noncomputable def env (β M₂ : ℝ) (P : ι → ι → ℝ) (x y : ι) : ℝ :=
  |S.A x y| + β * P x y + if x = y then M₂ else 0

variable {S} {lam β β₁ M₂ : ℝ} {P : ι → ι → ℝ}

theorem form_symm (h : S.Good lam β β₁ M₂ P) (a b : EuclidCoords ι d) :
    S.form a b = S.form b a := by
  simp only [form, add_apply, smul_apply, precForm_symm h.symm S.e₀ a b,
    precForm_symm h.symm S.e₁ a b]

private theorem convex_comb {t a b c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : |a| ≤ c)
    (hb : |b| ≤ c) : |(1-t) * a + t * b| ≤ c := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1-t), abs_of_nonneg ht0]
  have h1 := mul_le_mul_of_nonneg_left ha (by linarith : (0:ℝ) ≤ 1-t)
  have h2 := mul_le_mul_of_nonneg_left hb ht0
  linarith

theorem form_ins_le (h : S.Good lam β β₁ M₂ P) (x y : ι) (v w : Amb d) :
    |S.form (ins x v) (ins y w)| ≤ |S.A x y| * ‖v‖ * ‖w‖ :=
  convex_comb h.t_nonneg h.t_le (precForm_ins_le _ _ _ _ _ _) (precForm_ins_le _ _ _ _ _ _)

theorem form_left_le (h : S.Good lam β β₁ M₂ P) (x : ι) (v : Amb d)
    (z : EuclidCoords ι d) :
    |S.form (ins x v) z| ≤ (∑ y, |S.A x y| * ‖euclidSite z y‖) * ‖v‖ :=
  convex_comb h.t_nonneg h.t_le (precForm_left_le _ _ _ _ _) (precForm_left_le _ _ _ _ _)

theorem form_lower (h : S.Good lam β β₁ M₂ P) (a : EuclidCoords ι d) :
    lam * ∑ x, ‖euclidSite a x‖ ^ 2 ≤ S.form a a := by
  have h0 := precForm_lower h.lower S.e₀ a
  have h1 := precForm_lower h.lower S.e₁ a
  have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr h.t_le)
  have := mul_le_mul_of_nonneg_left h1 h.t_nonneg
  simp only [form, add_apply, smul_apply, smul_eq_mul]
  linarith

theorem s_smooth (h : S.Good lam β β₁ M₂ P) (x : ι) : ContDiff ℝ (⊤ : ℕ∞) (S.s x) :=
  (h.s_jets x).1

theorem polyJets (h : S.Good lam β β₁ M₂ P) : PolyJets S.W := by
  refine polyJets_add (polyJets_add (half_form_polyJets S.form) h.R_jets)
    (polyJets_sum Finset.univ fun x _ => ?_)
  exact polyJets_comp (h.s_jets x) (polyJets_clm (siteL x))

theorem smooth (h : S.Good lam β β₁ M₂ P) : ContDiff ℝ (⊤ : ℕ∞) S.W := (polyJets h).1

private theorem smooth_two (h : S.Good lam β β₁ M₂ P) : ContDiff ℝ 2 S.W :=
  (smooth h).of_le (WithTop.coe_le_coe.mpr le_top)

theorem fderiv_W (h : S.Good lam β β₁ M₂ P) (z k : EuclidCoords ι d) :
    fderiv ℝ S.W z k = S.form z k + fderiv ℝ S.R z k +
      ∑ x, fderiv ℝ (S.s x) (euclidSite z x) (euclidSite k x) := by
  have h1 : DifferentiableAt ℝ (fun z => S.form z z / 2) z :=
    (half_form_smooth S.form).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ S.R z := h.R_jets.1.differentiable (by simp) z
  have h3 : DifferentiableAt ℝ (fun z => ∑ x, S.s x (siteL x z)) z :=
    (siteSum_smooth (s_smooth h)).differentiable (by simp) z
  unfold W
  rw [fderiv_fun_add (h1.fun_add h2) h3, fderiv_fun_add h1 h2,
    half_form_fderiv (form_symm h)]
  simp only [add_apply]
  rw [siteSum_fderiv (s_smooth h)]

theorem fderiv_two_W (h : S.Good lam β β₁ M₂ P) (z a b : EuclidCoords ι d) :
    fderiv ℝ (fderiv ℝ S.W) z a b = S.form a b + fderiv ℝ (fderiv ℝ S.R) z a b +
      ∑ x, fderiv ℝ (fderiv ℝ (S.s x)) (euclidSite z x) (euclidSite a x)
        (euclidSite b x) := by
  have h1 : ContDiff ℝ 2 (fun z => S.form z z / 2) :=
    (half_form_smooth S.form).of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiff ℝ 2 S.R := h.R_jets.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have h3 : ContDiff ℝ 2 (fun z => ∑ x, S.s x (siteL x z)) :=
    (siteSum_smooth (s_smooth h)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : ∀ {f : EuclidCoords ι d → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (fderiv ℝ f) :=
    fun hf => (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e : fderiv ℝ S.W = fun w => fderiv ℝ (fun z => S.form z z / 2) w + fderiv ℝ S.R w +
      fderiv ℝ (fun z => ∑ x, S.s x (siteL x z)) w := by
    funext w
    unfold W
    rw [fderiv_fun_add ((h1.differentiable (by simp) w).fun_add (h2.differentiable (by simp) w))
      (h3.differentiable (by simp) w), fderiv_fun_add (h1.differentiable (by simp) w)
      (h2.differentiable (by simp) w)]
  rw [e, fderiv_fun_add ((hd h1 z).fun_add (hd h2 z)) (hd h3 z),
    fderiv_fun_add (hd h1 z) (hd h2 z), half_form_fderiv (form_symm h),
    ContinuousLinearMap.fderiv]
  simp only [add_apply]
  rw [siteSum_fderiv_two (s_smooth h)]

/-! ### The envelope and convexity -/

theorem env_nonneg (h : S.Good lam β β₁ M₂ P) (x y : ι) : 0 ≤ S.env β M₂ P x y := by
  have h1 := mul_nonneg h.β_nonneg (h.P_nonneg x y)
  have h2 : (0:ℝ) ≤ if x = y then M₂ else 0 := by
    split_ifs
    exacts [h.M₂_nonneg, le_rfl]
  unfold env
  exact add_nonneg (add_nonneg (abs_nonneg _) h1) h2

theorem env_symm (h : S.Good lam β β₁ M₂ P) (x y : ι) :
    S.env β M₂ P x y = S.env β M₂ P y x := by
  have hA : S.A y x = S.A x y := by
    conv_rhs => rw [← h.symm]
    rfl
  unfold env
  rw [hA, h.P_symm x y]
  simp only [eq_comm]

private theorem site_block_le (h : S.Good lam β β₁ M₂ P) (z : EuclidCoords ι d) (x y : ι)
    (v w : Amb d) :
    |∑ a, fderiv ℝ (fderiv ℝ (S.s a)) (euclidSite z a) (euclidSite (ins x v) a)
        (euclidSite (ins y w) a)| ≤ (if x = y then M₂ else 0) * ‖v‖ * ‖w‖ := by
  have hs : ∀ (a b : ι) (u : Amb d), euclidSite (ins b u) a = if a = b then u else 0 :=
    fun a b u => siteL_ins b a u
  rw [Finset.sum_eq_single x]
  · rw [hs, hs, ite_eq_left rfl]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left hxy]
      exact h.s_bound _ _ _ _
    · simp [hxy]
  · intro a _ ha
    rw [hs a x, ite_eq_right ha, map_zero, zero_apply]
  · simp

theorem block_le (h : S.Good lam β β₁ M₂ P) (z : EuclidCoords ι d) (x y : ι) (v w : Amb d) :
    |fderiv ℝ (fderiv ℝ S.W) z (ins x v) (ins y w)| ≤ S.env β M₂ P x y * ‖v‖ * ‖w‖ := by
  rw [fderiv_two_W h]
  refine (abs_add_three _ _ _).trans ?_
  refine (add_le_add (add_le_add (form_ins_le h x y v w) (h.R_second z x y v w))
    (site_block_le h z x y v w)).trans_eq ?_
  unfold env
  ring

omit [DecidableEq ι] in
/-- Schur's test for a symmetric block kernel. -/
theorem schur {P : ι → ι → ℝ} (hP : ∀ x y, 0 ≤ P x y) (hs : ∀ x y, P x y = P y x)
    {Γ : ℝ} (hΓ : ∀ x, ∑ y, P x y ≤ Γ) (a : ι → ℝ) :
    ∑ x, ∑ y, P x y * a x * a y ≤ Γ * ∑ x, a x ^ 2 := by
  have h1 : ∑ x, ∑ y, P x y * a x * a y ≤
      ∑ x, ∑ y, (P x y * a x ^ 2 / 2 + P x y * a y ^ 2 / 2) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := mul_nonneg (hP x y) (sq_nonneg (a x - a y))
    nlinarith
  have h2 : ∑ x, ∑ y, P x y * a y ^ 2 / 2 = ∑ x, ∑ y, P x y * a x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have h3 : ∑ x, ∑ y, (P x y * a x ^ 2 / 2 + P x y * a y ^ 2 / 2) =
      ∑ x, (∑ y, P x y) * a x ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine h1.trans (h3.le.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hΓ x) (sq_nonneg _)

theorem lower_two (h : S.Good lam β β₁ M₂ P) {Γ : ℝ} (hΓ : ∀ x, ∑ y, P x y ≤ Γ)
    (z a : EuclidCoords ι d) :
    (lam - β * Γ) * ∑ c, a c ^ 2 ≤ fderiv ℝ (fderiv ℝ S.W) z a a := by
  have hR : |fderiv ℝ (fderiv ℝ S.R) z a a| ≤ β * (Γ * ∑ x, ‖euclidSite a x‖ ^ 2) := by
    have e : fderiv ℝ (fderiv ℝ S.R) z a a = ∑ x, ∑ y,
        fderiv ℝ (fderiv ℝ S.R) z (ins x (euclidSite a x)) (ins y (euclidSite a y)) := by
      have hs : ∀ L : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ,
          L (∑ x, ins x (euclidSite a x)) (∑ y, ins y (euclidSite a y)) =
            ∑ x, ∑ y, L (ins x (euclidSite a x)) (ins y (euclidSite a y)) := by
        intro L
        simp only [map_sum, sum_apply]
        rw [Finset.sum_comm]
      have := hs (fderiv ℝ (fderiv ℝ S.R) z)
      rwa [sum_ins] at this
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (schur h.P_nonneg h.P_symm hΓ fun x => ‖euclidSite a x‖) h.β_nonneg)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (h.R_second z x y _ _).trans_eq ?_
    ring
  have hf := form_lower h a
  have hs : 0 ≤ ∑ x, fderiv ℝ (fderiv ℝ (S.s x)) (euclidSite z x) (euclidSite a x)
      (euclidSite a x) := Finset.sum_nonneg fun x _ => h.s_convex _ _ _
  rw [fderiv_two_W h, ← sum_sq_site]
  have := neg_le_of_abs_le hR
  nlinarith

theorem hess_le (h : S.Good lam β β₁ M₂ P) (z : EuclidCoords ι d) (x y : ι) (v w : Amb d) :
    |∑ i, ∑ j, v i * euclidHess S.W z (x,i) (y,j) * w j| ≤
      S.env β M₂ P x y * ‖v‖ * ‖w‖ := by
  rw [hess_block (smooth_two h)]
  refine (block_le h z y x w v).trans_eq ?_
  rw [env_symm h]
  ring

theorem euclidPotential (h : S.Good lam β β₁ M₂ P) {Γ γ : ℝ} (hΓ : ∀ x, ∑ y, P x y ≤ Γ)
    (hγ : 0 < γ) (hle : γ ≤ lam - β * Γ) : EuclidPotential S.W γ := by
  refine ⟨hγ, polyJets h, fun z a => ?_, ?_⟩
  · rw [hess_form (smooth_two h)]
    exact (mul_le_mul_of_nonneg_right hle
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (lower_two h hΓ z a)
  · refine ⟨∑ x, ∑ y, S.env β M₂ P x y, fun z a c => ?_⟩
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := c
    rw [euclidHess_eq (smooth_two h), ← ins_single, ← ins_single]
    refine (block_le h z y x _ _).trans ?_
    simp only [PiLp.norm_single, norm_one, mul_one]
    exact (Finset.single_le_sum (fun x _ => env_nonneg h y x) (Finset.mem_univ x)).trans
      (Finset.single_le_sum (f := fun y => ∑ x, S.env β M₂ P y x)
        (fun a _ => Finset.sum_nonneg fun b _ => env_nonneg h a b) (Finset.mem_univ y))

/-! ### The gradient -/

/-- The block gradient of the potential without the site terms. -/
theorem base_grad_le (h : S.Good lam β β₁ M₂ P) (z : EuclidCoords ι d) (x : ι) (v : Amb d) :
    |fderiv ℝ (fun z => S.form z z / 2 + S.R z) z (ins x v)| ≤
      (β₁ + ∑ y, |S.A x y| * ‖euclidSite z y‖) * ‖v‖ := by
  have h1 : DifferentiableAt ℝ (fun z => S.form z z / 2) z :=
    (half_form_smooth S.form).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ S.R z := h.R_jets.1.differentiable (by simp) z
  rw [fderiv_fun_add h1 h2, half_form_fderiv (form_symm h), add_apply,
    form_symm h]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm β₁, add_mul]
  exact add_le_add (form_left_le h x v z) (h.R_first z x v)

/-- At a reference field where every site term is critical. -/
theorem grad_le (h : S.Good lam β β₁ M₂ P) (z : EuclidCoords ι d)
    (hz : ∀ x, fderiv ℝ (S.s x) (euclidSite z x) = 0) (x : ι) (v : Amb d) :
    |fderiv ℝ S.W z (ins x v)| ≤
      (β₁ + ∑ y, |S.A x y| * ‖euclidSite z y‖) * ‖v‖ := by
  rw [fderiv_W h]
  simp only [hz, zero_apply, Finset.sum_const_zero, add_zero]
  rw [form_symm h]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm β₁, add_mul]
  exact add_le_add (form_left_le h x v z) (h.R_first z x v)

end Shape

end SigmaModel.ConditionalInterpolation
