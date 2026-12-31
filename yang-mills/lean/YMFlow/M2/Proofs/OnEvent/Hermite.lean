module

public import YMFlow.M2.Proofs.OnEvent.Kappa
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Taylor.Taylor02
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# OnEvent: Gaussian integration by parts for the remainder (09:352-356)

For a centred Gaussian vector `x` with covariance `Γ`, linear forms `z_a = τ_a · x` and a `C³` function `h` with
bounded derivatives, the expectation of the iterated derivative of `h` along the vectors `Γ τ_a` is the part
linear in `h` of `-log` of the moments of the order zero, in terms of the covariances with `h`
(`neg_linK_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset
open YMFlow.Lib.Misc (Poly1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The linear form `z = τ · x`. -/
def zf (τ : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] ℝ := ∑ i, τ i • (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)

omit [DecidableEq ι] in
theorem zf_apply (τ : ι → ℝ) (x : EuclideanSpace ℝ ι) : zf τ x = ∑ i, τ i * x i := by
  simp [zf]

/-- The vector `Γ τ`. -/
def vt (Γ : Matrix ι ι ℝ) (τ : ι → ℝ) : EuclideanSpace ℝ ι := ∑ j, (∑ i, τ i * Γ i j) • EuclideanSpace.single j 1

/-- The derivative along a vector. -/
def dd (v : EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι → ℝ := fun x => fderiv ℝ h x v

omit [DecidableEq ι] in
theorem poly1_const (c : ℝ) : Poly1 (fun _ : EuclideanSpace ℝ ι => c) :=
  ⟨contDiff_const, |c|, 0, fun x => by simp⟩

omit [DecidableEq ι] in
theorem poly1_zf (τ : ι → ℝ) : Poly1 (zf τ) := by
  refine ⟨(zf τ).contDiff, ‖zf τ‖, 1, fun x => ?_⟩
  have h0 := norm_nonneg (zf τ)
  have h1 := norm_nonneg x
  rw [(zf τ).fderiv, pow_one]
  exact ⟨((zf τ).le_opNorm x).trans (by nlinarith), by nlinarith⟩

theorem integrable_poly1 {Γ : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : Poly1 f) :
    Integrable f (multivariateGaussian 0 Γ) := by
  obtain ⟨h1, C, q, hb⟩ := hf
  exact YMFlow.Lib.Taylor.integrable_of_poly _ h1.continuous.aestronglyMeasurable C q fun x => by
    simpa using (hb x).1

theorem integrable_dd {Γ : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} (hf : Poly1 f) (v : EuclideanSpace ℝ ι) :
    Integrable (dd v f) (multivariateGaussian 0 Γ) := by
  obtain ⟨h1, C, q, hb⟩ := hf
  refine YMFlow.Lib.Taylor.integrable_of_poly _
    ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable (C * ‖v‖) q fun x => ?_
  refine ((fderiv ℝ f x).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg v)).trans ?_)
  exact le_of_eq (by ring)

/-- Integration by parts for a linear form. -/
theorem ibpL {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (τ : ι → ℝ) {h : EuclideanSpace ℝ ι → ℝ} (hh : Poly1 h) :
    ∫ x, zf τ x * h x ∂(multivariateGaussian 0 Γ) = ∫ x, dd (vt Γ τ) h x ∂(multivariateGaussian 0 Γ) := by
  obtain ⟨h1, C, q, hb⟩ := id hh
  have hI : ∀ i, ∫ x, x i * h x ∂(multivariateGaussian 0 Γ) =
      ∑ j, Γ i j * ∫ x, dd (EuclideanSpace.single j 1) h x ∂(multivariateGaussian 0 Γ) := fun i => by
    simpa [dd] using YMFlow.Lib.Gaussian.ibp 0 hΓ h h1 C q hb i
  have hi : ∀ i, Integrable (fun x : EuclideanSpace ℝ ι => x i * h x) (multivariateGaussian 0 Γ) := fun i => by
    simpa using integrable_poly1 (Γ := Γ) ((YMFlow.Lib.Misc.poly1_cc 0 i).mul hh)
  have e1 : ∀ x, zf τ x * h x = ∑ i, τ i * (x i * h x) := fun x => by
    rw [zf_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, dd (vt Γ τ) h x = ∑ j, (∑ i, τ i * Γ i j) * dd (EuclideanSpace.single j 1) h x := fun x => by
    simp only [dd, vt, map_sum, map_smul, smul_eq_mul]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _,
    integral_finsetSum _ fun j _ => (integrable_dd hh _).const_mul _]
  simp only [integral_const_mul, hI, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `E[z_a z_b]`. -/
def cc (Γ : Matrix ι ι ℝ) (τ τ' : ι → ℝ) : ℝ := ∑ j, (∑ i, τ i * Γ i j) * τ' j

theorem zf_vt (Γ : Matrix ι ι ℝ) (τ τ' : ι → ℝ) : zf τ' (vt Γ τ) = cc Γ τ τ' := by
  simp only [vt, map_sum, map_smul, smul_eq_mul, cc, zf_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp

omit [DecidableEq ι] in
theorem dd_zf_mul (τ : ι → ℝ) {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiff ℝ 1 h) (v x : EuclideanSpace ℝ ι) :
    dd v (fun x => zf τ x * h x) x = zf τ v * h x + zf τ x * dd v h x := by
  unfold dd
  rw [fderiv_fun_mul (zf τ).differentiableAt (hh.differentiable one_ne_zero x), (zf τ).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- `C^k` functions with bounded derivatives of the orders `1, …, k`. -/
def BD (k : ℕ) (h : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiff ℝ k h ∧ ∃ M : ℝ, ∀ j, 1 ≤ j → j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j h x‖ ≤ M

omit [DecidableEq ι] in
theorem BD.dd {k : ℕ} {h : EuclideanSpace ℝ ι → ℝ} (hh : BD (k + 1) h) (v : EuclideanSpace ℝ ι) :
    BD k (dd v h) := by
  obtain ⟨h1, M, hM⟩ := hh
  have h2 : ContDiff ℝ k (fderiv ℝ h) := h1.fderiv_right (by norm_cast)
  have e : OnEvent.dd v h = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ h := rfl
  refine ⟨h2.clm_apply contDiff_const, ‖ContinuousLinearMap.apply ℝ ℝ v‖ * M, fun j hj hk x => ?_⟩
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _ h2.contDiffAt (by exact_mod_cast hk)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hM _ (by omega) (by omega) x) (norm_nonneg _)

omit [DecidableEq ι] in
theorem BD.poly1 {k : ℕ} {h : EuclideanSpace ℝ ι → ℝ} (hh : BD (k + 1) h) : Poly1 h := by
  obtain ⟨h1, M, hM⟩ := hh
  have h2 : ContDiff ℝ 1 h := h1.of_le (by norm_cast; omega)
  have hb : ∀ x, ‖fderiv ℝ h x‖ ≤ M := fun x => by
    rw [← norm_iteratedFDeriv_one]; exact hM 1 le_rfl (by omega) x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  refine ⟨h2, |h 0| + M, 1, fun x => ?_⟩
  have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => h2.differentiable one_ne_zero y)
    (fun y _ => hb y) convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at h3
  have h4 : |h x| ≤ |h 0| + M * ‖x‖ := by
    have := abs_sub_abs_le_abs_sub (h x) (h 0); linarith
  have hx := norm_nonneg x
  have h0 := abs_nonneg (h 0)
  rw [pow_one]
  exact ⟨by nlinarith, (hb x).trans (by nlinarith)⟩

/-! ## The identity -/

section Herm

variable {α : Type*} (Γ : Matrix ι ι ℝ) (τ : α → ι → ℝ) (k : α → ℝ) (δ : α → α → ℝ)

/-- The functions `D_L 1` of the order zero, `w_a = z_a - k_a`. -/
def Wp : List α → EuclideanSpace ℝ ι → ℝ
  | [a], x => zf (τ a) x - k a
  | [b, a], x => -δ b a + (zf (τ a) x - k a) * (zf (τ b) x - k b)
  | [c, b, a], x => -δ c a * (zf (τ b) x - k b) - δ c b * (zf (τ a) x - k a) - δ b a * (zf (τ c) x - k c) +
      (zf (τ a) x - k a) * (zf (τ b) x - k b) * (zf (τ c) x - k c)
  | _, _ => 1

/-- The iterated derivative along the vectors `Γ τ_a`. -/
def ddL (h : EuclideanSpace ℝ ι → ℝ) : List α → EuclideanSpace ℝ ι → ℝ
  | [] => h
  | b :: L => dd (vt Γ (τ b)) (ddL h L)

variable {Γ τ k δ}

theorem integral_comb {n : ℕ} (c : Fin n → ℝ) {φ : Fin n → EuclideanSpace ℝ ι → ℝ} (hφ : ∀ i, Poly1 (φ i)) :
    ∫ x, ∑ i, c i * φ i x ∂(multivariateGaussian 0 Γ) =
      ∑ i, c i * ∫ x, φ i x ∂(multivariateGaussian 0 Γ) := by
  rw [integral_finsetSum _ fun i _ => (integrable_poly1 (hφ i)).const_mul _]
  simp only [integral_const_mul]

variable {h : EuclideanSpace ℝ ι → ℝ}

theorem int_W1 (hh : Poly1 h) (a : α) :
    ∫ x, Wp τ k δ [a] x * h x ∂(multivariateGaussian 0 Γ) =
      ∫ x, zf (τ a) x * h x ∂(multivariateGaussian 0 Γ) - k a * ∫ x, h x ∂(multivariateGaussian 0 Γ) := by
  have h1 := integral_comb (Γ := Γ) ![1, -k a] (φ := ![fun x => zf (τ a) x * h x, h]) (by
    intro i; fin_cases i; exacts [(poly1_zf _).mul hh, hh])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [show (fun x => Wp τ k δ [a] x * h x) = fun x => 1 * (zf (τ a) x * h x) + -k a * h x from
    funext fun x => by simp only [Wp]; ring, h1]
  ring

theorem int_W2 (hh : Poly1 h) (a b : α) :
    ∫ x, Wp τ k δ [b, a] x * h x ∂(multivariateGaussian 0 Γ) =
      ∫ x, zf (τ a) x * (zf (τ b) x * h x) ∂(multivariateGaussian 0 Γ) -
        k b * ∫ x, zf (τ a) x * h x ∂(multivariateGaussian 0 Γ) -
        k a * ∫ x, zf (τ b) x * h x ∂(multivariateGaussian 0 Γ) +
        (k a * k b - δ b a) * ∫ x, h x ∂(multivariateGaussian 0 Γ) := by
  have h1 := integral_comb (Γ := Γ) ![1, -k b, -k a, k a * k b - δ b a]
    (φ := ![fun x => zf (τ a) x * (zf (τ b) x * h x), fun x => zf (τ a) x * h x, fun x => zf (τ b) x * h x, h]) (by
    intro i; fin_cases i
    exacts [(poly1_zf _).mul ((poly1_zf _).mul hh), (poly1_zf _).mul hh, (poly1_zf _).mul hh, hh])
  simp only [Fin.sum_univ_four, Matrix.cons_val] at h1
  rw [show (fun x => Wp τ k δ [b, a] x * h x) = fun x => 1 * (zf (τ a) x * (zf (τ b) x * h x)) +
    -k b * (zf (τ a) x * h x) + -k a * (zf (τ b) x * h x) + (k a * k b - δ b a) * h x from
    funext fun x => by simp only [Wp]; ring, h1]
  ring

theorem int_W3 (hh : Poly1 h) (a b c : α) :
    ∫ x, Wp τ k δ [c, b, a] x * h x ∂(multivariateGaussian 0 Γ) =
      ∫ x, zf (τ a) x * (zf (τ b) x * (zf (τ c) x * h x)) ∂(multivariateGaussian 0 Γ) -
        k c * ∫ x, zf (τ a) x * (zf (τ b) x * h x) ∂(multivariateGaussian 0 Γ) -
        k b * ∫ x, zf (τ a) x * (zf (τ c) x * h x) ∂(multivariateGaussian 0 Γ) -
        k a * ∫ x, zf (τ b) x * (zf (τ c) x * h x) ∂(multivariateGaussian 0 Γ) +
        (k b * k c - δ c b) * ∫ x, zf (τ a) x * h x ∂(multivariateGaussian 0 Γ) +
        (k a * k c - δ c a) * ∫ x, zf (τ b) x * h x ∂(multivariateGaussian 0 Γ) +
        (k a * k b - δ b a) * ∫ x, zf (τ c) x * h x ∂(multivariateGaussian 0 Γ) +
        (δ c a * k b + δ c b * k a + δ b a * k c - k a * k b * k c) * ∫ x, h x ∂(multivariateGaussian 0 Γ) := by
  have h1 := integral_comb (Γ := Γ) ![1, -k c, -k b, -k a, k b * k c - δ c b, k a * k c - δ c a, k a * k b - δ b a,
      δ c a * k b + δ c b * k a + δ b a * k c - k a * k b * k c]
    (φ := ![fun x => zf (τ a) x * (zf (τ b) x * (zf (τ c) x * h x)), fun x => zf (τ a) x * (zf (τ b) x * h x),
      fun x => zf (τ a) x * (zf (τ c) x * h x), fun x => zf (τ b) x * (zf (τ c) x * h x),
      fun x => zf (τ a) x * h x, fun x => zf (τ b) x * h x, fun x => zf (τ c) x * h x, h]) (by
    have p1 : ∀ a, Poly1 fun x => zf (τ a) x * h x := fun a => (poly1_zf _).mul hh
    have p2 : ∀ a b, Poly1 fun x => zf (τ a) x * (zf (τ b) x * h x) := fun a b => (poly1_zf _).mul (p1 b)
    intro i; fin_cases i
    exacts [(poly1_zf _).mul (p2 b c), p2 a b, p2 a c, p2 b c, p1 a, p1 b, p1 c, hh])
  simp only [Fin.sum_univ_eight, Matrix.cons_val] at h1
  rw [show (fun x => Wp τ k δ [c, b, a] x * h x) = fun x => 1 * (zf (τ a) x * (zf (τ b) x * (zf (τ c) x * h x))) +
    -k c * (zf (τ a) x * (zf (τ b) x * h x)) + -k b * (zf (τ a) x * (zf (τ c) x * h x)) +
    -k a * (zf (τ b) x * (zf (τ c) x * h x)) + (k b * k c - δ c b) * (zf (τ a) x * h x) +
    (k a * k c - δ c a) * (zf (τ b) x * h x) + (k a * k b - δ b a) * (zf (τ c) x * h x) +
    (δ c a * k b + δ c b * k a + δ b a * k c - k a * k b * k c) * h x from
    funext fun x => by simp only [Wp]; ring, h1]
  ring

/-- One integration by parts against a product. -/
theorem ibp_mul (hΓ : Γ.PosSemidef) (hh : Poly1 h) (a b : α) :
    ∫ x, zf (τ a) x * (zf (τ b) x * h x) ∂(multivariateGaussian 0 Γ) =
      cc Γ (τ a) (τ b) * ∫ x, h x ∂(multivariateGaussian 0 Γ) +
        ∫ x, zf (τ b) x * dd (vt Γ (τ a)) h x ∂(multivariateGaussian 0 Γ) := by
  have h1 := ((poly1_zf (τ b)).mul hh)
  have h2 : Integrable (fun x => zf (τ b) x * dd (vt Γ (τ a)) h x) (multivariateGaussian 0 Γ) := by
    have h3 := (integrable_dd (Γ := Γ) h1 (vt Γ (τ a))).sub ((integrable_poly1 hh).const_mul (cc Γ (τ a) (τ b)))
    refine h3.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, dd_zf_mul _ hh.1, zf_vt]
    ring
  rw [ibpL hΓ _ h1]
  simp only [dd_zf_mul _ hh.1, zf_vt]
  rw [integral_add ((integrable_poly1 hh).const_mul _) h2, integral_const_mul]

theorem ibp_mul_mul (hΓ : Γ.PosSemidef) (hh : Poly1 h) (hd : ∀ v, Poly1 (dd v h)) (a b c : α) :
    ∫ x, zf (τ a) x * (zf (τ b) x * (zf (τ c) x * h x)) ∂(multivariateGaussian 0 Γ) =
      cc Γ (τ a) (τ b) * ∫ x, zf (τ c) x * h x ∂(multivariateGaussian 0 Γ) +
        cc Γ (τ a) (τ c) * ∫ x, zf (τ b) x * h x ∂(multivariateGaussian 0 Γ) +
        ∫ x, zf (τ b) x * (zf (τ c) x * dd (vt Γ (τ a)) h x) ∂(multivariateGaussian 0 Γ) := by
  rw [ibp_mul hΓ ((poly1_zf (τ c)).mul hh) a b]
  simp only [dd_zf_mul _ hh.1, zf_vt]
  rw [add_assoc, ← integral_const_mul (cc Γ (τ a) (τ c)), ← integral_add
    ((integrable_poly1 ((poly1_zf _).mul hh)).const_mul _)
    (integrable_poly1 ((poly1_zf _).mul ((poly1_zf _).mul (hd _))))]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- **The part linear in `h`** (09:352-356). -/
theorem neg_linK_eq (hΓ : Γ.PosSemidef) (hh : BD 3 h) (L : List α) (hL : L ≠ []) (hL3 : L.length ≤ 3) :
    -linK L (fun L' => ∫ x, Wp τ k δ L' x ∂(multivariateGaussian 0 Γ))
      (fun L' => ∫ x, Wp τ k δ L' x * h x ∂(multivariateGaussian 0 Γ) -
        (∫ x, Wp τ k δ L' x ∂(multivariateGaussian 0 Γ)) * ∫ x, h x ∂(multivariateGaussian 0 Γ)) =
      ∫ x, ddL Γ τ h L x ∂(multivariateGaussian 0 Γ) := by
  have p0 : Poly1 h := hh.poly1
  have p1 : ∀ a, Poly1 (dd (vt Γ (τ a)) h) := fun a => (hh.dd _).poly1
  have p2 : ∀ a b, Poly1 (dd (vt Γ (τ b)) (dd (vt Γ (τ a)) h)) := fun a b => ((hh.dd _).dd _).poly1
  have q0 : Poly1 (fun _ : EuclideanSpace ℝ ι => (1 : ℝ)) := poly1_const 1
  have d0 : ∀ v : EuclideanSpace ℝ ι, dd v (fun _ => (1 : ℝ)) = fun _ => 0 := fun v => by
    funext x; simp [dd]
  have m1 : ∀ a, ∫ x, zf (τ a) x * 1 ∂(multivariateGaussian 0 Γ) = 0 := fun a => by
    rw [ibpL hΓ _ q0, d0]; simp
  have m2 : ∀ a b, ∫ x, zf (τ a) x * (zf (τ b) x * 1) ∂(multivariateGaussian 0 Γ) = cc Γ (τ a) (τ b) := fun a b => by
    rw [ibp_mul hΓ q0, d0]; simp
  have e1 : ∀ L', ∫ x, Wp τ k δ L' x ∂(multivariateGaussian 0 Γ) =
      ∫ x, Wp τ k δ L' x * 1 ∂(multivariateGaussian 0 Γ) := fun L' => by simp only [mul_one]
  have o1 : ∫ _x : EuclideanSpace ℝ ι, (1 : ℝ) ∂(multivariateGaussian 0 Γ) = 1 := by simp
  match L with
  | [] => exact absurd rfl hL
  | [a] =>
    simp only [linK, ddL]
    rw [e1, int_W1 p0, int_W1 q0, m1, o1, ibpL hΓ _ p0]
    ring
  | [b, a] =>
    simp only [linK, ddL]
    rw [e1 [a], e1 [b], e1 [b, a], int_W1 p0, int_W1 q0, int_W1 p0, int_W1 q0, int_W2 p0, int_W2 q0, m1, m1, m2, o1,
      ibp_mul hΓ p0, ibpL hΓ _ (p1 a)]
    ring
  | [c, b, a] =>
    have m3 : ∫ x, zf (τ a) x * (zf (τ b) x * (zf (τ c) x * 1)) ∂(multivariateGaussian 0 Γ) = 0 := by
      rw [ibp_mul_mul hΓ q0 (fun v => by rw [d0]; exact poly1_const 0), m1, m1, d0]; simp
    simp only [linK, ddL]
    rw [e1 [a], e1 [b], e1 [c], e1 [b, a], e1 [c, a], e1 [c, b], e1 [c, b, a], int_W1 p0, int_W1 q0, int_W1 p0,
      int_W1 q0, int_W1 p0, int_W1 q0, int_W2 p0, int_W2 q0, int_W2 p0, int_W2 q0, int_W2 p0, int_W2 q0,
      int_W3 p0, int_W3 q0, m3, m1, m1, m1, m2, m2, m2, o1, ibp_mul_mul hΓ p0 fun v => (hh.dd v).poly1,
      ibp_mul hΓ (p1 a), ibp_mul hΓ p0, ibp_mul hΓ p0, ibp_mul hΓ p0, ibpL hΓ _ (p2 a b), ibpL hΓ _ p0, ibpL hΓ _ p0,
      ibpL hΓ _ p0, ibpL hΓ _ (p1 a), ibpL hΓ _ (p1 a), ibpL hΓ _ (p1 b)]
    ring
  | _ :: _ :: _ :: _ :: _ => simp at hL3; omega

end Herm

end YMFlow.M2.Proofs.OnEvent
