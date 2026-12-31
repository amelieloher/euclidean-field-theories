module

public import YMFlow.M2.Proofs.ScalingAll.One.SumC
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# Part (i) of l.scaling: bounds on the curl coefficients `Cj J p f = curl(J1_f)(p)`

`|Cj| ≤ 2C b^{-2j}` (l.lift (iii): `J1_f = A + ∇ψ`, differences of `A`, `curl ∇ψ = 0`),
`|Cj(p,f)| ≤ Σ_k |J(p_k,f)|` (decay), and the `ℓ¹` bound in `p` by interpolating the two.
Then the coefficients of `J^*F` through `𝓕`: `|J^*F(fs)| ≤ M^{l-1} (Σ_p |Cj(p,f_i)|) W`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

attribute [local instance] Lib.Resolvent.normSMulCML

theorem curl_add' (A B : Field ℤ ℝ) (p : Plaq ℤ) : curl (A + B) p = curl A p + curl B p := by
  simp only [curl, Pi.add_apply]; ring

/-- `|curl(J1_f)(p)| ≤ 2C b^{-2j}`. -/
theorem cj_sup {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (pl : Plaq ℤ) (f : Link ℤ) :
    |Cj J pl f| ≤ 2 * C * ((p.b : ℝ)⁻¹) ^ (2 * j) := by
  obtain ⟨A, ψ, -, -, hJ, -, -, -, hd⟩ := hB.1 (Finsupp.single f 1)
  rw [finsupp_single_coe, act_unitField] at hJ
  have hs : ∑ g ∈ (Finsupp.single f (1 : ℝ)).support, |(Finsupp.single f (1 : ℝ)) g| = 1 := by
    simp
  simp only [hs, mul_one] at hd
  have e : Cj J pl f = (A (pl.1 + unit pl.2.1.1, pl.2.1.2) - A (pl.1, pl.2.1.2)) -
      (A (pl.1 + unit pl.2.1.2, pl.2.1.1) - A (pl.1, pl.2.1.1)) := by
    rw [Cj, hJ, curl_add', Lib.Poly.curl_grad', add_zero, curl]; ring
  rw [e]
  have h1 := hd pl.1 pl.2.1.2 pl.2.1.1
  have h2 := hd pl.1 pl.2.1.1 pl.2.1.2
  refine (abs_sub _ _).trans ?_
  linarith

theorem cj_le_links (J : Kern) (pl : Plaq ℤ) (f : Link ℤ) :
    |Cj J pl f| ≤ ∑ k : Fin 4, |J (pl.links k) f| := by
  simp only [Cj, curl, col, Fin.sum_univ_four, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact abs_four_le _ _ _ _

theorem rpow_split {a θ : ℝ} (ha : 0 ≤ a) : a = a ^ (1 - θ) * a ^ θ := by
  rw [← Real.rpow_add' ha (by norm_num), sub_add_cancel, Real.rpow_one]

/-- `min(a, Σ x_i) ≤ Σ a^{1-θ} x_i^θ`. -/
theorem le_sum_interp {ι : Type} (s : Finset ι) {c a θ : ℝ} {x : ι → ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, 0 ≤ x i) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h1 : c ≤ a) (h2 : c ≤ ∑ i ∈ s, x i) :
    c ≤ ∑ i ∈ s, a ^ (1 - θ) * x i ^ θ := by
  by_cases h : ∃ i ∈ s, a ≤ x i
  · obtain ⟨i, hi, hai⟩ := h
    calc c ≤ a := h1
      _ = a ^ (1 - θ) * a ^ θ := rpow_split ha
      _ ≤ a ^ (1 - θ) * x i ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hai hθ0) (by positivity)
      _ ≤ ∑ i ∈ s, a ^ (1 - θ) * x i ^ θ :=
          Finset.single_le_sum (f := fun i => a ^ (1 - θ) * x i ^ θ)
            (fun i _ => by have := hx i; positivity) hi
  · simp only [not_exists, not_and, not_le] at h
    refine h2.trans (Finset.sum_le_sum fun i hi => ?_)
    have hx0 := hx i
    calc x i = x i ^ (1 - θ) * x i ^ θ := rpow_split hx0
      _ ≤ a ^ (1 - θ) * x i ^ θ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0 (h i hi).le (by linarith)) (by positivity)

/-- The pointwise interpolated bound of `|Cj|`. -/
theorem cj_interp {p : BlockParams} {c C : ℝ} (hC : 0 < C) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (pl : Plaq ℤ) (f : Link ℤ) :
    ENNReal.ofReal |Cj J pl f| ≤ ∑ k : Fin 4,
      ENNReal.ofReal ((2 * C * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (C ^ j) ^ θ) *
        ENNReal.ofReal (Real.exp (-((θ * c) * rho (p.b ^ j) (pl.links k) f))) := by
  set a := 2 * C * ((p.b : ℝ)⁻¹) ^ (2 * j)
  have ha : 0 ≤ a := by positivity
  have h := le_sum_interp Finset.univ ha (x := fun k : Fin 4 =>
      C ^ j * Real.exp (-(c * rho (p.b ^ j) (pl.links k) f))) (fun k => by positivity) hθ0.le hθ1
    (cj_sup hB pl f) ((cj_le_links J pl f).trans (Finset.sum_le_sum fun k _ => jm_decay hB _ _))
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (x := C ^ j) (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc]
  congr 3
  ring

/-- **The `ℓ¹` bound in the plaquette** of `curl(J1_f)`. -/
theorem tsum_cj_le {p : BlockParams} (hb : 1 ≤ p.b) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {Km Kmj J : Kern} {j : ℕ} (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (f : Link ℤ) :
    ∑' pl : Plaq ℤ, ENNReal.ofReal |Cj J pl f| ≤
      4 * (ENNReal.ofReal ((2 * C * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (C ^ j) ^ θ) *
        ((Fintype.card Lib.OneStep.PI : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (θ * c)) *
          (4 * (((p.b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp (θ * c)))))) := by
  refine (ENNReal.tsum_le_tsum (cj_interp hC hB hθ0 hθ1 · f)).trans ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  set A := ENNReal.ofReal ((2 * C * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (C ^ j) ^ θ)
  set T := (Fintype.card Lib.OneStep.PI : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (θ * c)) *
    (4 * (((p.b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp (θ * c))))
  calc ∑ k : Fin 4, ∑' pl : Plaq ℤ, A *
        ENNReal.ofReal (Real.exp (-((θ * c) * rho (p.b ^ j) (pl.links k) f)))
      ≤ ∑ _k : Fin 4, A * T := Finset.sum_le_sum fun k _ => ?_
    _ = 4 * (A * T) := by simp
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ((tsum_plaq_links
    (fun e => ENNReal.ofReal (Real.exp (-((θ * c) * rho (p.b ^ j) e f)))) k).trans ?_) _
  refine mul_le_mul_right ?_ _
  have h := col_sum_le (p.b ^ j) (Nat.one_le_pow _ _ hb) (a := θ * c) (by positivity) f
  push_cast at h ⊢
  exact h

/-- `Σ_ps ∏_s a_s(p_s) |𝓕(ps)| ≤ M^{l-1} (Σ_p a_i(p)) W`. -/
theorem tsum_prod_F_le {l : ℕ} (i : Fin l) (𝓕 : PForm N l) (a : Fin l → Plaq ℤ → ℝ≥0∞)
    {M W : ℝ≥0∞} (hM : ∀ s p, a s p ≤ M)
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) :
    ∑' ps, (∏ s, a s (ps s)) * (‖𝓕 ps‖₊ : ℝ≥0∞) ≤
      M ^ (Finset.univ.erase i).card * ((∑' p, a i p) * W) := by
  have h1 : ∀ ps : Fin l → Plaq ℤ, (∏ s, a s (ps s)) * (‖𝓕 ps‖₊ : ℝ≥0∞) ≤
      M ^ (Finset.univ.erase i).card * (a i (ps i) * ‖𝓕 ps‖₊) := by
    intro ps
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    calc a i (ps i) * (∏ t ∈ Finset.univ.erase i, a t (ps t)) * ‖𝓕 ps‖₊
        ≤ a i (ps i) * (∏ t ∈ Finset.univ.erase i, M) * ‖𝓕 ps‖₊ := by
          gcongr with t ht; exact hM _ _
      _ = _ := by rw [Finset.prod_const]; ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_plaq_fiber i]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  calc ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, a i (x.1 i) * ‖𝓕 x.1‖₊
      = ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, a i p * ‖𝓕 x.1‖₊ :=
        tsum_congr fun x => by rw [x.2]
    _ ≤ a i p * W := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hW p) _

/-- **Coefficients of `J^*F` through `𝓕`.** -/
theorem coef_pull_le {l : ℕ} (i : Fin l) {J : Kern} {F : Form N l} {𝓕 : PForm N l}
    (hF : PForm.Factorises F 𝓕) (fs : Fin l → Link ℤ)
    (hsum : Summable fun x : (Fin l → Link ℤ) × (Fin l → Plaq ℤ) =>
      ‖(∏ s, J (x.1 s) (fs s) * cc (x.2 s) (x.1 s)) • 𝓕 x.2‖)
    {M W : ℝ≥0∞} (hM : ∀ p f, ENNReal.ofReal |Cj J p f| ≤ M)
    (hW : ∀ p, ∑' x : {ps : Fin l → Plaq ℤ // ps i = p}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ W) :
    (‖formPullK J F fs‖₊ : ℝ≥0∞) ≤
      M ^ (Finset.univ.erase i).card * ((∑' p, ENNReal.ofReal |Cj J p (fs i)|) * W) := by
  rw [pull_curl hF fs hsum]
  refine (Lib.Resolvent.nnnorm_tsum_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _).trans ?_
  refine le_trans (le_of_eq (tsum_congr fun ps => ?_))
    (tsum_prod_F_le i 𝓕 (fun s p => ENNReal.ofReal |Cj J p (fs s)|) (fun s p => hM p (fs s)) hW)
  rw [nnnorm_smul_form, prod_ofReal_abs]

end YMFlow.M2.Proofs.ScalingAll
