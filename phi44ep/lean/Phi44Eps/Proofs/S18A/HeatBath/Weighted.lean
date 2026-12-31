module

public import Phi44Eps.Proofs.S18A.HeatBath.KernelForm
import Phi44Eps.Proofs.Foundations.HeatBath.Box
import Phi44Eps.Proofs.Foundations.HeatBath.Exp
import Phi44Eps.Proofs.Foundations.HeatBath.Kernel
import Phi44Eps.Proofs.Foundations.HeatBath.Spin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weighted row sums of the kernels, and the error of a box

Paper `paper/phi44eps.tex`, lines 9398–9407. The paper says that the rows of `I_t` have small tails and that the error of a box tends to zero, uniformly in the torus. Here is a
quantitative form with a weight `w ≥ 1` on pairs of sites with `w(x,y) ≤ w(x,z) w(z,y)`, for instance `1 + |x - y|`. If the weighted row sums of the bonds are at most `W`, then those of
`e^{sbJ}` are at most `e^{sbW}`. So
* `∑_y w(x,y) I_t(x,y) ≤ b t e^{tbW}` (`weighted_delay_le`);
* `|P_tφ(y) - P_t^Qφ(y)| ≤ 2√b b W t e^{tbW} / K` if `w(y,z) ≥ K` for all `z ∉ Q` (`box_error_le`).
-/

public section

open scoped Matrix Nat

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A weight on pairs of sites: at least one, one on the diagonal, submultiplicative, symmetric. -/
structure IsPairWeight (w : X → X → ℝ) : Prop where
  one_le : ∀ x y, 1 ≤ w x y
  self : ∀ x, w x x = 1
  mul : ∀ x y z, w x y ≤ w x z * w z y
  symm : ∀ x y, w x y = w y x

variable {w : X → X → ℝ} {W : ℝ}

private theorem weighted_pow_le (hw : IsPairWeight w) {M : Matrix X X ℝ} (hM : ∀ x y, 0 ≤ M x y) (hW : ∀ x, ∑ y, w x y * M x y ≤ W) (hW0 : 0 ≤ W) (k : ℕ) (x : X) :
    ∑ y, w x y * (M ^ k) x y ≤ W ^ k := by
  have h0 (x y : X) : 0 ≤ w x y := zero_le_one.trans (hw.one_le x y)
  induction k generalizing x with
  | zero => simp [Matrix.one_apply, hw.self]
  | succ k ih =>
    have h1 (y : X) : w x y * (M ^ (k + 1)) x y ≤ ∑ z, w x z * M x z * (w z y * (M ^ k) z y) := by
      rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      calc w x y * (M x z * (M ^ k) z y) ≤ w x z * w z y * (M x z * (M ^ k) z y) :=
            mul_le_mul_of_nonneg_right (hw.mul x y z) (mul_nonneg (hM x z) (pow_apply_nonneg hM k z y))
        _ = _ := by ring
    calc ∑ y, w x y * (M ^ (k + 1)) x y ≤ ∑ y, ∑ z, w x z * M x z * (w z y * (M ^ k) z y) := Finset.sum_le_sum fun y _ => h1 y
      _ = ∑ z, w x z * M x z * ∑ y, w z y * (M ^ k) z y := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ z, w x z * M x z * W ^ k := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (mul_nonneg (h0 x z) (hM x z))
      _ ≤ W * W ^ k := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hW x) (pow_nonneg hW0 k)
      _ = W ^ (k + 1) := (pow_succ' W k).symm

private theorem weighted_exp_le (hw : IsPairWeight w) {M : Matrix X X ℝ} (hM : ∀ x y, 0 ≤ M x y) (hW : ∀ x, ∑ y, w x y * M x y ≤ W) (hW0 : 0 ≤ W) (x : X) :
    ∑ y, w x y * NormedSpace.exp M x y ≤ Real.exp W := by
  have h1 : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * ∑ y, w x y * (M ^ k) x y) (∑ y, w x y * NormedSpace.exp M x y) := by
    have h := hasSum_sum (s := Finset.univ) fun y _ => (hasSum_exp_apply M x y).mul_left (w x y)
    refine h.congr_fun fun k => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * W ^ k) (Real.exp W) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) W
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.congr_fun fun k => by rw [div_eq_inv_mul]
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (weighted_pow_le hw hM hW hW0 k x) (by positivity)) h1 h2

variable {b : ℝ} {J : Matrix X X ℝ}

/-- The weighted rows of `e^{sbJ}`, for `0 ≤ s ≤ t`. -/
private theorem weighted_bond_exp_le (hw : IsPairWeight w) (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (hW : ∀ x, ∑ y, w x y * bondMatrix J x y ≤ W) (hW0 : 0 ≤ W) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : X) : ∑ y, w x y * NormedSpace.exp ((s * b) • bondMatrix J) x y ≤ Real.exp (t * b * W) := by
  refine (weighted_exp_le (W := s * b * W) hw (fun x y => mul_nonneg (mul_nonneg hs hb) (bondMatrix_nonneg hJ x y)) (fun x => ?_) (by positivity) x).trans
    (Real.exp_le_exp.2 (by gcongr))
  have h : ∑ y, w x y * ((s * b) • bondMatrix J) x y = s * b * ∑ y, w x y * bondMatrix J x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  refine h.trans_le ?_
  exact mul_le_mul_of_nonneg_left (hW x) (mul_nonneg hs hb)

private theorem bond_exp_symm (hJ : J.IsSymm) (s : ℝ) (x y : X) : NormedSpace.exp ((s * b) • bondMatrix J) x y = NormedSpace.exp ((s * b) • bondMatrix J) y x := by
  have h1 : (((s * b) • bondMatrix J) : Matrix X X ℝ).IsSymm := Matrix.IsSymm.ext fun x y => by rw [Matrix.smul_apply, Matrix.smul_apply, bondMatrix_symm hJ]
  exact h1.exp.apply y x

private theorem weighted_integral_le (hw : IsPairWeight w) (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (hW : ∀ x, ∑ y, w x y * bondMatrix J x y ≤ W) (hW0 : 0 ≤ W) {t : ℝ}
    (ht : 0 ≤ t) (x : X) : ∑ y, w x y * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y ≤ t * Real.exp (t * b * W) := by
  have hc (y : X) : Continuous fun s : ℝ => w x y * NormedSpace.exp ((s * b) • bondMatrix J) x y := continuous_const.mul (continuous_bond_exp b J x y)
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun y _ => (hc y).intervalIntegrable 0 t]
  refine (intervalIntegral.integral_mono_on ht ((continuous_finsetSum _ fun y _ => hc y).intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)
    fun s hs => weighted_bond_exp_le hw hb hJ hW hW0 hs.1 hs.2 x).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem integral_exp_nonneg (hb : 0 ≤ b) (hJ : IsFerromagnetic J) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    0 ≤ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y :=
  intervalIntegral.integral_nonneg ht fun _ hs => bond_exp_nonneg hb hJ hs.1 x y

/-- **The rows of `I_t` with the weight** (line 9398). -/
theorem weighted_delay_le (hw : IsPairWeight w) (hb : 0 < b) (hJ : IsFerromagnetic J) (hW : ∀ x, ∑ y, w x y * bondMatrix J x y ≤ W) (hW0 : 0 ≤ W) (h : X → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (x : X) : ∑ y, w x y * delay b J h t x y ≤ b * (t * Real.exp (t * b * W)) := by
  have h1 (y : X) : delay b J h t x y ≤ b * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y := by
    have h := (isingHeatBathKernel X b J h hb hJ t x y ht).2
    simp only [law_real_singleton _ _ hb] at h
    exact h
  calc ∑ y, w x y * delay b J h t x y ≤ ∑ y, w x y * (b * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (zero_le_one.trans (hw.one_le x y))
    _ = b * ∑ y, w x y * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_integral_le hw hb.le hJ hW hW0 ht x) hb.le

/-- **The error of the box `Q`** (lines 9401–9405), if the weight of `(y,z)` is at least `K` for every `z` outside. -/
theorem box_error_le (hw : IsPairWeight w) (hb : 0 < b) (hJ : IsFerromagnetic J) (hW : ∀ x, ∑ y, w x y * bondMatrix J x y ≤ W) (hW0 : 0 ≤ W) (h : X → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (Q : Finset X) (y : Q) {K : ℝ} (hK : 0 < K) (hQ : ∀ z ∉ Q, K ≤ w y z) (σ : X → Bool) :
    |isingMean b J h t (fun ψ => ψ y) σ - isingMean b (J.submatrix ((↑) : Q → X) (↑)) (fun x : Q => h x) t (fun ψ => ψ y) fun x => σ x| ≤
      2 * √b * (b * (W * (t * Real.exp (t * b * W)))) / K := by
  obtain ⟨h1, h2⟩ := isingHeatBathBox X b J h Q hb hJ t y σ ht
  rw [← h2]
  refine h1.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hK).2 ?_) (by positivity)
  set E : X → ℝ := fun x => ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) y x
  have hE0 (x : X) : 0 ≤ E x := integral_exp_nonneg hb.le hJ ht y x
  have hEs (x : X) : ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y = E x :=
    intervalIntegral.integral_congr fun s _ => bond_exp_symm hJ.1 s x y
  have hw0 (x z : X) : 0 ≤ w x z := zero_le_one.trans (hw.one_le x z)
  have h3 (x : X) (hx : x ∈ Q) : (∑ z ∈ Qᶜ, J x z) * K ≤ w y x * W := by
    calc (∑ z ∈ Qᶜ, J x z) * K = ∑ z ∈ Qᶜ, bondMatrix J x z * K := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z hz => by
            have hxz : x ≠ z := fun hc => Finset.mem_compl.1 hz (hc ▸ hx)
            rw [bondMatrix_of_ne J hxz]
      _ ≤ ∑ z ∈ Qᶜ, w y x * (w x z * bondMatrix J x z) := Finset.sum_le_sum fun z hz => by
          calc bondMatrix J x z * K ≤ bondMatrix J x z * (w y x * w x z) :=
                mul_le_mul_of_nonneg_left ((hQ z (Finset.mem_compl.1 hz)).trans (hw.mul y z x)) (bondMatrix_nonneg hJ x z)
            _ = _ := by ring
      _ ≤ ∑ z, w y x * (w x z * bondMatrix J x z) := Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (hw0 y x) (mul_nonneg (hw0 x z) (bondMatrix_nonneg hJ x z))
      _ ≤ w y x * W := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hW x) (hw0 y x)
  calc (∑ x ∈ Q, (b * ∑ z ∈ Qᶜ, J x z) * ∫ s in (0 : ℝ)..t, NormedSpace.exp ((s * b) • bondMatrix J) x y) * K
      = ∑ x ∈ Q, b * E x * ((∑ z ∈ Qᶜ, J x z) * K) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [hEs]; ring
    _ ≤ ∑ x ∈ Q, b * E x * (w y x * W) := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h3 x hx) (mul_nonneg hb.le (hE0 x))
    _ ≤ ∑ x, b * E x * (w y x * W) := Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (mul_nonneg hb.le (hE0 x)) (mul_nonneg (hw0 y x) hW0)
    _ = b * (W * ∑ x, w y x * E x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ b * (W * (t * Real.exp (t * b * W))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weighted_integral_le hw hb.le hJ hW hW0 ht y) hW0) hb.le

end Phi44Eps.Proofs.IsingResponse
