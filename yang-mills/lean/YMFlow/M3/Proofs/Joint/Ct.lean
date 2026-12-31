module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series02

/-!
# x.joint: the inverse of a coercive symmetric matrix with exponential decay

`ct_inv`: a symmetric real matrix `y` on a set of links, `|y(e,e')| ≤ Ce^{-c|e-e'|}`, with `m‖v‖² ≤ ⟨v,yv⟩` for `v` of
finite support, has a two-sided inverse with exponential decay (s:ct of M1, applied to `m⁻¹y` on `ℓ²`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Joint

open YMFlow.CombesThomas

open YMFlow.Lib

section Op

variable {I : Type} {y : I → I → ℝ} {S : ℝ}

/-- Cauchy-Schwarz for one row. -/
private theorem row_cs {a x : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (hs : Summable a) (hS : ∑' i, a i ≤ S)
    (hG : Summable fun i => a i * x i ^ 2) :
    (Summable fun i => a i * x i) ∧ (∑' i, a i * x i) ^ 2 ≤ S * ∑' i, a i * x i ^ 2 := by
  have hS0 : 0 ≤ S := (tsum_nonneg ha).trans hS
  have hG0 : 0 ≤ ∑' i, a i * x i ^ 2 := tsum_nonneg fun i => mul_nonneg (ha i) (sq_nonneg _)
  have h1 : ∀ s : Finset I, ∑ i ∈ s, a i * x i ≤ √(S * ∑' i, a i * x i ^ 2) := fun s => by
    refine Real.le_sqrt_of_sq_le ?_
    have e : ∀ i, a i * x i = √(a i) * (√(a i) * x i) := fun i => by rw [← mul_assoc, Real.mul_self_sqrt (ha i)]
    simp_rw [e]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS0)
    · simp_rw [Real.sq_sqrt (ha _)]
      exact (hs.sum_le_tsum s fun i _ => ha i).trans hS
    · simp_rw [mul_pow, Real.sq_sqrt (ha _)]
      exact hG.sum_le_tsum s fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  have h0 : ∀ i, 0 ≤ a i * x i := fun i => mul_nonneg (ha i) (hx i)
  refine ⟨summable_of_sum_le h0 h1, ?_⟩
  have h2 : ∑' i, a i * x i ≤ √(S * ∑' i, a i * x i ^ 2) := (summable_of_sum_le h0 h1).tsum_le_of_sum_le h1
  calc (∑' i, a i * x i) ^ 2 ≤ √(S * ∑' i, a i * x i ^ 2) ^ 2 := pow_le_pow_left₀ (tsum_nonneg h0) h2 2
    _ = _ := Real.sq_sqrt (mul_nonneg hS0 hG0)

/-- The estimates of Schur's test for a symmetric matrix with summable rows. -/
private theorem schur_l2 (hs : ∀ p q, y p q = y q p) (hy : ∀ p, Summable fun q => |y p q|)
    (hS : ∀ p, ∑' q, |y p q| ≤ S) (hS0 : 0 ≤ S) (x : Misc.L2 I) :
    (∀ p, Summable fun q => y p q * x q) ∧ (Summable fun p => (∑' q, y p q * x q) ^ 2) ∧
      ∑' p, (∑' q, y p q * x q) ^ 2 ≤ (S * ‖x‖) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := Resolvent.double_sum (f := fun q => x q ^ 2) (g := fun q p => |y q p|) (S' := S)
    (fun _ => sq_nonneg _) (fun _ _ => abs_nonneg _) (Misc.L2.summable_sq x) hy hS
  have e1 : ∀ p q, x q ^ 2 * |y q p| = |y p q| * |x q| ^ 2 := fun p q => by rw [hs q p, sq_abs, mul_comm]
  have hG : ∀ p, Summable fun q => |y p q| * |x q| ^ 2 := fun p =>
    ((h1.prod_symm).prod_factor p).congr fun q => e1 p q
  have hr := fun p => row_cs (S := S) (fun q => abs_nonneg (y p q)) (fun q => abs_nonneg (x q)) (hy p) (hS p) (hG p)
  have hsum : ∀ p, Summable fun q => y p q * x q := fun p =>
    ((hr p).1.congr fun q => (abs_mul _ _).symm).of_abs
  have hle : ∀ p, (∑' q, y p q * x q) ^ 2 ≤ S * ∑' q, x q ^ 2 * |y q p| := fun p => by
    simp_rw [e1 p]
    refine le_trans ?_ (hr p).2
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simp_rw [← abs_mul]
    exact norm_tsum_le_tsum_norm (hsum p).norm
  have h2' := h2.mul_left S
  have hsq : Summable fun p => (∑' q, y p q * x q) ^ 2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle h2'
  refine ⟨hsum, hsq, (hsq.tsum_le_tsum hle h2').trans ?_⟩
  rw [tsum_mul_left, mul_pow, sq S, mul_assoc, Misc.L2.norm_sq]
  exact mul_le_mul_of_nonneg_left (h3.trans_eq (mul_comm _ _)) hS0

/-- The operator of a symmetric matrix with summable rows on `ℓ²`. -/
private theorem exists_op (hs : ∀ p q, y p q = y q p) (hy : ∀ p, Summable fun q => |y p q|)
    (hS : ∀ p, ∑' q, |y p q| ≤ S) (hS0 : 0 ≤ S) :
    ∃ Y : Misc.L2 I →L[ℝ] Misc.L2 I, ∀ x p, (Y x : I → ℝ) p = ∑' q, y p q * x q := by
  have h := fun x => schur_l2 hs hy hS hS0 x
  let f : Misc.L2 I →ₗ[ℝ] Misc.L2 I :=
    { toFun := fun x => ⟨fun p => ∑' q, y p q * x q, Misc.memℓp_two_iff.2 (h x).2.1⟩
      map_add' := fun x x' => by
        ext p
        change ∑' q, y p q * (x q + x' q) = ∑' q, y p q * x q + ∑' q, y p q * x' q
        rw [← ((h x).1 p).tsum_add ((h x').1 p)]
        exact tsum_congr fun q => mul_add _ _ _
      map_smul' := fun a x => by
        ext p
        change ∑' q, y p q * (a * x q) = a * ∑' q, y p q * x q
        rw [← tsum_mul_left]
        exact tsum_congr fun q => by ring }
  refine ⟨f.mkContinuous S fun x => ?_, fun x p => rfl⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hS0 (norm_nonneg _))
  rw [Misc.L2.norm_sq]
  exact (h x).2.2

/-- The truncation of a vector of `ℓ²`. -/
private def trn [DecidableEq I] (x : Misc.L2 I) (s : Finset I) : Misc.L2 I := ∑ i ∈ s, lp.single 2 i (x i)

private theorem tendsto_trn [DecidableEq I] (x : Misc.L2 I) : Tendsto (trn x) atTop (𝓝 x) :=
  lp.hasSum_single (by norm_num) x

private theorem op_single [DecidableEq I] {Y : Misc.L2 I →L[ℝ] Misc.L2 I}
    (hY : ∀ x p, (Y x : I → ℝ) p = ∑' q, y p q * x q) (q : I) (a : ℝ) (p : I) :
    (Y (lp.single 2 q a) : I → ℝ) p = y p q * a := by
  rw [hY, tsum_eq_single q fun q' h => by rw [lp.single_apply_ne _ _ _ h, mul_zero], lp.single_apply_self]

private theorem form_trn [DecidableEq I] {Y : Misc.L2 I →L[ℝ] Misc.L2 I}
    (hY : ∀ x p, (Y x : I → ℝ) p = ∑' q, y p q * x q) (x x' : Misc.L2 I) (s : Finset I) :
    inner ℝ (trn x s) (Y (trn x' s)) = ∑ p ∈ s, x p * ∑ q ∈ s, y p q * x' q := by
  unfold trn
  rw [sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [lp.inner_single_left, op_single hY]
  simp [mul_comm]

private theorem op_symm [DecidableEq I] (hs : ∀ p q, y p q = y q p) {Y : Misc.L2 I →L[ℝ] Misc.L2 I}
    (hY : ∀ x p, (Y x : I → ℝ) p = ∑' q, y p q * x q) (x x' : Misc.L2 I) :
    inner ℝ (Y x) x' = inner ℝ x (Y x') := by
  have h1 : Tendsto (fun s => inner ℝ (Y (trn x s)) (trn x' s)) atTop (𝓝 (inner ℝ (Y x) x')) :=
    ((Y.continuous.tendsto x).comp (tendsto_trn x)).inner (tendsto_trn x')
  have h2 : Tendsto (fun s => inner ℝ (trn x s) (Y (trn x' s))) atTop (𝓝 (inner ℝ x (Y x'))) :=
    (tendsto_trn x).inner ((Y.continuous.tendsto x').comp (tendsto_trn x'))
  refine tendsto_nhds_unique h1 (h2.congr fun s => ?_)
  rw [form_trn hY, real_inner_comm, form_trn hY]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hs q p]; ring

private theorem norm_trn [DecidableEq I] (x : Misc.L2 I) (s : Finset I) : ‖trn x s‖ ^ 2 = ∑ p ∈ s, x p ^ 2 := by
  have h := lp.norm_sum_single (E := fun _ : I => ℝ) (p := 2) (by norm_num) (fun i => x i) s
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h
  exact h

private theorem op_coer [DecidableEq I] {m : ℝ}
    (hc : ∀ (s : Finset I) (v : I → ℝ), m * ∑ p ∈ s, v p ^ 2 ≤ ∑ p ∈ s, v p * ∑ q ∈ s, y p q * v q)
    {Y : Misc.L2 I →L[ℝ] Misc.L2 I} (hY : ∀ x p, (Y x : I → ℝ) p = ∑' q, y p q * x q) (x : Misc.L2 I) :
    m * ‖x‖ ^ 2 ≤ inner ℝ x (Y x) := by
  refine le_of_tendsto_of_tendsto' (((tendsto_trn x).norm.pow 2).const_mul m)
    ((tendsto_trn x).inner ((Y.continuous.tendsto x).comp (tendsto_trn x))) fun s => ?_
  rw [norm_trn]
  exact (hc s x).trans (form_trn hY x x s).ge

end Op

/-- The exponentials of the distances of links are summable. -/
theorem summable_ldist {c : ℝ} (hc : 0 < c) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (I : Set (Link ℤ)) (e : I),
    (Summable fun f : I => Real.exp (-(c * ldist (e : Link ℤ) f))) ∧
      ∑' f : I, Real.exp (-(c * ldist (e : Link ℤ) f)) ≤ S := by
  have h := fun e => Series.tsum_exp_ldist_le hc e
  have h0 : ∀ e : Link ℤ, Summable fun f : Link ℤ => Real.exp (-(c * ldist e f)) := fun e =>
    ((ENNReal.summable_toReal ((h e).trans_lt ENNReal.ofReal_lt_top).ne)).congr fun f =>
      ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨max (Series.Sρ c) 0, le_max_right _ _, fun I e => ⟨(h0 e).subtype I, ?_⟩⟩
  refine (Summable.tsum_subtype_le (fun f => Real.exp (-(c * ldist (e : Link ℤ) f))) I
    (fun f => (Real.exp_pos _).le) (h0 e)).trans ?_
  have h1 := h e
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun f => (Real.exp_pos _).le) (h0 e)] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun f => (Real.exp_pos _).le), ENNReal.toReal_ofReal'] at h2

section Inv

variable {I : Set (Link ℤ)} {y : I → I → ℝ} {C c m : ℝ}

/-- The smallness condition of s:ct for the rate `ν' = ν/(1 + 2A)`. -/
private theorem ct_small {A ν S : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) (hm : 0 < m) (hC : 0 ≤ C) (hAS : m⁻¹ * C * S ≤ A)
    (hb : ∀ e e', |y e e'| ≤ C * Real.exp (-(2 * ν * ldist (e : Link ℤ) e')))
    (hS : ∀ e : I, (Summable fun f : I => Real.exp (-(ν * ldist (e : Link ℤ) f))) ∧
      ∑' f : I, Real.exp (-(ν * ldist (e : Link ℤ) f)) ≤ S) (e : I) :
    ∑' e' : I, ENNReal.ofReal (|m⁻¹ * y e e'| *
      (Real.exp (ν / (1 + 2 * A) * (ldist (e : Link ℤ) (e' : Link ℤ) : ℝ)) - 1)) ≤ 2⁻¹ := by
  set ν' := ν / (1 + 2 * A)
  have hν' : 0 < ν' := div_pos hν (by linarith)
  have hνν : ν' ≤ ν := div_le_self hν.le (by linarith)
  have hr : ν' / ν = (1 + 2 * A)⁻¹ := by simp only [ν']; field_simp
  have h1 : ∀ e' : I, |m⁻¹ * y e e'| * (Real.exp (ν' * (ldist (e : Link ℤ) e' : ℝ)) - 1) ≤
      m⁻¹ * C * (ν' / ν) * Real.exp (-(ν * ldist (e : Link ℤ) e')) := fun e' => by
    have h2 := Resolvent.exp_sub_one_le_of_le (d := (ldist (e : Link ℤ) e' : ℝ)) hν'.le hνν hν
    have h3 : Real.exp (-(2 * ν * ldist (e : Link ℤ) e')) * Real.exp (ν * ldist (e : Link ℤ) e') =
        Real.exp (-(ν * ldist (e : Link ℤ) e')) := by rw [← Real.exp_add]; ring_nf
    have h4 : 0 ≤ Real.exp (ν' * (ldist (e : Link ℤ) e' : ℝ)) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    rw [abs_mul, abs_of_pos (inv_pos.2 hm)]
    calc m⁻¹ * |y e e'| * (Real.exp (ν' * (ldist (e : Link ℤ) e' : ℝ)) - 1)
        ≤ m⁻¹ * (C * Real.exp (-(2 * ν * ldist (e : Link ℤ) e'))) *
            (ν' / ν * Real.exp (ν * ldist (e : Link ℤ) e')) := by
          have := hb e e'
          gcongr
      _ = m⁻¹ * C * (ν' / ν) * (Real.exp (-(2 * ν * ldist (e : Link ℤ) e')) *
            Real.exp (ν * ldist (e : Link ℤ) e')) := by ring
      _ = _ := by rw [h3]
  have hK : 0 ≤ m⁻¹ * C * (ν' / ν) := by positivity
  refine (ENNReal.tsum_le_tsum fun e' => ENNReal.ofReal_le_ofReal (h1 e')).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hK (Real.exp_pos _).le) ((hS e).1.mul_left _),
    tsum_mul_left]
  have h5 : m⁻¹ * C * (ν' / ν) * ∑' f : I, Real.exp (-(ν * ldist (e : Link ℤ) f)) ≤ 2⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (hS e).2 hK).trans ?_
    have e1 : m⁻¹ * C * (ν' / ν) * S = m⁻¹ * C * S * (1 + 2 * A)⁻¹ := by rw [hr]; ring
    rw [e1, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

open scoped Classical in
/-- **The inverse of a coercive symmetric matrix with exponential decay** (s:ct). -/
theorem ct_inv (hCT : YMFlow.CombesThomas.Stmt) (hs : ∀ p q, y p q = y q p) (hC : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ e e', |y e e'| ≤ C * Real.exp (-(c * ldist (e : Link ℤ) e'))) (hm : 0 < m)
    (hco : ∀ (s : Finset I) (v : I → ℝ), m * ∑ p ∈ s, v p ^ 2 ≤ ∑ p ∈ s, v p * ∑ q ∈ s, y p q * v q) :
    ∃ z : I → I → ℝ, (∀ p q, z p q = z q p) ∧
      (∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ e e', |z e e'| ≤ C' * Real.exp (-(c' * ldist (e : Link ℤ) e'))) ∧
      ∀ p q, ∑' r, y p r * z r q = if p = q then 1 else 0 := by
  obtain ⟨S, hS0, hS⟩ := summable_ldist (c := c / 2) (by linarith)
  have hb' : ∀ e e' : I, |y e e'| ≤ C * Real.exp (-(2 * (c / 2) * ldist (e : Link ℤ) e')) := fun e e' => by
    rw [mul_div_cancel₀ c (by norm_num : (2 : ℝ) ≠ 0)]; exact hb e e'
  have hle : ∀ e f : I, |y e f| ≤ C * Real.exp (-(c / 2 * ldist (e : Link ℤ) f)) := fun e f =>
    (hb e f).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))) hC)
  have hy : ∀ p : I, Summable fun q => |y p q| := fun p =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hle p) ((hS I p).1.mul_left C)
  have hyS : ∀ p, ∑' q, |y p q| ≤ C * S := fun p => by
    refine ((hy p).tsum_le_tsum (hle p) ((hS I p).1.mul_left C)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hS I p).2 hC
  obtain ⟨Y, hY⟩ := exists_op hs hy hyS (mul_nonneg hC hS0)
  have hA : 0 ≤ m⁻¹ * C * S := by positivity
  have hent : ∀ e e', entry (m⁻¹ • Y) e e' = m⁻¹ * y e e' := fun e e' => by
    unfold entry
    rw [lp.inner_single_left]
    change inner ℝ (1 : ℝ) (m⁻¹ * (Y (lp.single 2 e' (1 : ℝ)) : I → ℝ) e) = _
    rw [op_single hY]
    simp
  obtain ⟨Z, hZ1, hZ2, hZ⟩ := hCT I (m⁻¹ • Y) (c / 2 / (1 + 2 * (m⁻¹ * C * S)))
    (fun x x' => by
      simp only [_root_.smul_apply, inner_smul_left, inner_smul_right, op_symm hs hY]
      rfl)
    (fun x => by
      rw [_root_.smul_apply, inner_smul_right]
      have := op_coer hco hY x
      rw [← div_eq_inv_mul, le_div_iff₀ hm]
      linarith)
    (div_pos (by linarith) (by linarith))
    (fun e => by
      simp_rw [hent]
      exact ct_small (by linarith) hA hm hC le_rfl hb' (hS I) e)
  have hZe : ∀ r q : I, entry Z r q = (Z (lp.single 2 q (1 : ℝ)) : I → ℝ) r := fun r q => by
    unfold entry
    rw [lp.inner_single_left]
    simp
  have hYsym : ∀ x x', inner ℝ ((m⁻¹ • Y) x) x' = inner ℝ x ((m⁻¹ • Y) x') := fun x x' => by
    simp only [_root_.smul_apply, inner_smul_left, inner_smul_right, op_symm hs hY]
    rfl
  have hZsym : ∀ x x', inner ℝ (Z x) x' = inner ℝ x (Z x') := fun x x' => by
    have e1 := hYsym (Z x) (Z x')
    have e2 : ∀ w, (m⁻¹ • Y) (Z w) = w := fun w => by
      rw [← ContinuousLinearMap.comp_apply, hZ1, ContinuousLinearMap.id_apply]
    rw [e2, e2] at e1
    exact e1.symm
  refine ⟨fun e e' => m⁻¹ * entry Z e e', fun p q => ?_, ⟨m⁻¹ * 2, _, by positivity, div_pos (by linarith : 0 < c / 2)
    (by linarith : 0 < 1 + 2 * (m⁻¹ * C * S)), fun e e' => ?_⟩, fun p q => ?_⟩
  · change m⁻¹ * inner ℝ _ (Z _) = m⁻¹ * inner ℝ _ (Z _)
    rw [← hZsym, real_inner_comm]
  · rw [abs_mul, abs_of_pos (inv_pos.2 hm), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hZ e e') (inv_pos.2 hm).le
  · have e1 : ((m⁻¹ • Y) (Z (lp.single 2 q (1 : ℝ))) : I → ℝ) p = (lp.single 2 q (1 : ℝ) : Misc.L2 I) p := by
      rw [← ContinuousLinearMap.comp_apply, hZ1, ContinuousLinearMap.id_apply]
    change m⁻¹ * (Y (Z (lp.single 2 q (1 : ℝ))) : I → ℝ) p = _ at e1
    rw [hY, ← tsum_mul_left] at e1
    refine Eq.trans (tsum_congr fun r => ?_) (e1.trans ?_)
    · rw [← hZe]; ring
    · by_cases h : p = q
      · subst h; rw [if_pos rfl, lp.single_apply_self]
      · rw [if_neg h, lp.single_apply_ne _ _ _ h]

end Inv

end YMFlow.M3.Proofs.Joint
