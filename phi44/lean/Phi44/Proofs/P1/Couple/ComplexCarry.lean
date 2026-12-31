module

public import Phi44.Proofs.P1.Couple.ActualWaveCarry
public import Phi44.Proofs.P1.Couple.WaveBudget
import Mathlib.MeasureTheory.Function.L2Space

/-! The real-direction link estimates give the complex wave budget in
paper lines 3325 and 3338–3346. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal

private theorem component_norm_le {X : Type*} [Fintype X] (q : X → ℂ)
    (part : ℂ → ℝ) (hp : ∀ z, |part z| ≤ ‖z‖) :
    Real.sqrt (∑ x, part (q x) ^ 2) ≤ Real.sqrt (∑ x, ‖q x‖ ^ 2) := by
  apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  rw [← sq_abs (part (q x))]
  exact pow_le_pow_left₀ (abs_nonneg _) (hp _) 2

private theorem carry_normSq_sum {N : ℕ} [NeZero N] (j : TorusSite N) :
    ∑ y, ‖waveCoeff j y‖ ^ 2 = 1 := by
  simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_exp_ofReal_mul_I, mul_one, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, TorusSite, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Fintype.card_fin, Nat.cast_pow]
  field_simp [show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne N)]

private theorem apply_complexMatrix_re {X Y : Type*} [Fintype X]
    (D : Matrix Y X ℝ) (v : X → ℂ) :
    D *ᵥ (fun x => (v x).re) = fun y => ((covariance_complexMatrix D) *ᵥ v) y |>.re := by
  funext y
  simp only [Matrix.mulVec, dotProduct, covariance_complexMatrix, Matrix.map_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem apply_complexMatrix_im {X Y : Type*} [Fintype X]
    (D : Matrix Y X ℝ) (v : X → ℂ) :
    D *ᵥ (fun x => (v x).im) = fun y => ((covariance_complexMatrix D) *ᵥ v) y |>.im := by
  funext y
  simp only [Matrix.mulVec, dotProduct, covariance_complexMatrix, Matrix.map_apply,
    Complex.im_sum, Complex.mul_im, Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]

private theorem sq_pair_cost {N : ℕ} [NeZero N] {P : Measure (TorusField N × TorusField N)}
    {u : TorusField N} (hm : Measurable (fun z : TorusField N × TorusField N => u ⬝ᵥ (z.1 - z.2)))
    {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm (fun z => u ⬝ᵥ (z.1 - z.2)) 2 P ≤ ENNReal.ofReal K) :
    (∫⁻ z, ENNReal.ofReal ((u ⬝ᵥ (z.1 - z.2)) ^ 2) ∂P) ≤ ENNReal.ofReal (K ^ 2) := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, show 1 / (2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hK] at hh
  have he : (∫⁻ z, ENNReal.ofReal ((u ⬝ᵥ (z.1 - z.2)) ^ 2) ∂P) =
      ∫⁻ z, ‖u ⬝ᵥ (z.1 - z.2)‖ₑ ^ (2 : ℝ) ∂P := by
    apply lintegral_congr
    intro z
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm, ENNReal.rpow_two]
  exact he.trans_le hh

/-- The covariance carries on real and imaginary parts have lengths bounded
by the length of the common complex carry. The squared wave budget follows
with a uniform factor of two. -/
public theorem coupling_wave_cost_of_carry (hChain : LevelLawChain.Stmt)
    (hPlane : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q) (hmom : SubGaussianMoments b Q M C mass g M)
    (P : Measure (TorusField (levelSide Q b M 0) × TorusField (levelSide Q b M 0)))
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (γ : ℕ → ℝ)
    (hγ : ∀ i ≤ M, 0 ≤ γ i ∧ γ i ≤ K / (g⁻¹ + i))
    (hL : ∀ v : TorusField (levelSide Q b M 0),
      eLpNorm (fun z => v ⬝ᵥ (z.1 - z.2)) 2 P ≤ ENNReal.ofReal
        (A * (K * g * Real.sqrt (∑ x, v x ^ 2) + ∑ i : Fin (M + 1), γ i *
          Real.sqrt (∑ x, (couplingLevelCarry b Q M mass g i.val (Nat.le_of_lt_succ i.isLt) *ᵥ v) x ^ 2)))) :
    let R : ℝ := 2 * b + 5
    let B := 8 * ((A * 100) * (2 * b) ^ 2) * K * R * (1 + Real.log (2 + R) + Real.log b)
    ∀ j : TorusSite (levelSide Q b M 0),
      let ρ := (Real.sqrt (omegaSymbol (torusMomentum j) + ((b : ℝ) ^ M)⁻¹ ^ 2))⁻¹
      (∫⁻ z, ENNReal.ofReal (‖wave j (z.1 - z.2)‖ ^ 2) ∂P) ≤
        ENNReal.ofReal (2 * B ^ 2 * (ρ / (g⁻¹ + Real.log (2 + ρ))) ^ 2) := by
  intro R B j ρ
  let L := levelSide Q b M 0
  let ω := omegaSymbol (torusMomentum j)
  let a (i : ℕ) := if hi : i ≤ M then A * Real.sqrt (∑ x,
    ‖(covariance_complexMatrix (couplingLevelCarry b Q M mass g i hi) *ᵥ waveCoeff j) x‖ ^ 2) else 0
  have ha (i : ℕ) (hi : i ≤ M) : 0 ≤ a i := by simp only [a, dite_eq_left hi]; positivity
  have hlo (i : ℕ) (hi : i ≤ M) (hlo : i = 0 ∨ (b : ℝ) ^ i * momNorm j ≤ 2) :
      a i ≤ (A * 100) * (b : ℝ) ^ i := by
    simp only [a, dite_eq_left hi]
    have h := (coupling_actual_carry_wave_bounds hChain hPlane hIR hg ho hQ hmom i hi j).1 hlo
    exact (mul_le_mul_of_nonneg_left h hA.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hA.le]) (by positivity))
  have hhi (i : ℕ) (hi : i ≤ M) (hω : 0 < ω) : a i ≤ (A * 100) / ((b : ℝ) ^ i * ω) := by
    have hj : j ≠ 0 := by
      intro he
      simp only [ω, he, torusMomentum, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
        zero_div, omegaSymbol, Real.cos_zero, sub_self, Finset.sum_const_zero] at hω
      linarith
    simp only [a, dite_eq_left hi]
    have h := (coupling_actual_carry_wave_bounds hChain hPlane hIR hg ho hQ hmom i hi j).2 hj
    exact (mul_le_mul_of_nonneg_left h hA.le).trans (by
      change A * ((256 / 3) / ((b : ℝ) ^ i * ω)) ≤ _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [hA.le]) (by positivity))
  have h_disp := coupling_torus_dispersion j
  have hr : 0 ≤ momNorm j := Real.sqrt_nonneg _
  have ht : 1 ≤ g⁻¹ := by
    rw [← one_div, le_div_iff₀ hg, one_mul]
    exact hg₁
  let E := B * ρ / (g⁻¹ + Real.log (2 + ρ))
  have hρ : 0 < ρ := (coupling_cutoff_length (M := M) hb hr h_disp.1 h_disp.2.1 h_disp.2.2).1
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hE : 0 ≤ E := by
    have hlog := Real.log_nonneg hb₁
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hlog' := Real.log_nonneg (show (1 : ℝ) ≤ 2 + R by linarith)
    have hlog'' := Real.log_nonneg (show (1 : ℝ) ≤ 2 + ρ by linarith)
    dsimp only [E, B]
    positivity
  have hReal (part : ℂ → ℝ) (hp : ∀ z, |part z| ≤ ‖z‖)
      (hmul : ∀ i : Fin (M + 1), couplingLevelCarry b Q M mass g i.val
        (Nat.le_of_lt_succ i.isLt) *ᵥ (fun x => part (waveCoeff j x)) =
          fun x => part ((covariance_complexMatrix
            (couplingLevelCarry b Q M mass g i.val (Nat.le_of_lt_succ i.isLt)) *ᵥ waveCoeff j) x)) :
      eLpNorm (fun z => (fun x => part (waveCoeff j x)) ⬝ᵥ (z.1 - z.2)) 2 P ≤
        ENNReal.ofReal E := by
    refine (hL _).trans (ENNReal.ofReal_le_ofReal ?_)
    apply coupling_wave_cutoff_budget hb hr h_disp.1 h_disp.2.1 h_disp.2.2 ht
      (show 0 < A * 100 by positivity) hK γ a hγ ha hlo hhi
    rw [mul_add, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · have hnorm := component_norm_le (waveCoeff j) part hp
      rw [carry_normSq_sum, Real.sqrt_one] at hnorm
      rw [div_eq_mul_inv, inv_inv]
      nlinarith only [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ A * (K * g) by positivity),
        show 0 ≤ A * K * g by positivity]
    · rw [hmul i]
      have h := component_norm_le (covariance_complexMatrix
        (couplingLevelCarry b Q M mass g i.val (Nat.le_of_lt_succ i.isLt)) *ᵥ waveCoeff j) part hp
      simp only [a, dite_eq_left (Nat.le_of_lt_succ i.isLt)]
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hA.le) (hγ _ (Nat.le_of_lt_succ i.isLt)).1
  let F (part : ℂ → ℝ) (z : TorusField L × TorusField L) :=
    (fun x => part (waveCoeff j x)) ⬝ᵥ (z.1 - z.2)
  have hMeas (part : ℂ → ℝ) : Measurable (F part) := by unfold F dotProduct; fun_prop
  have hRcost := sq_pair_cost (hMeas Complex.re) hE
    (hReal Complex.re Complex.abs_re_le_norm (fun i => apply_complexMatrix_re _ _))
  have hIcost := sq_pair_cost (hMeas Complex.im) hE
    (hReal Complex.im Complex.abs_im_le_norm (fun i => apply_complexMatrix_im _ _))
  have hWave (z : TorusField L × TorusField L) :
      ‖wave j (z.1 - z.2)‖ ^ 2 = F Complex.re z ^ 2 + F Complex.im z ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [F, wave, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, pow_two]
  simp_rw [hWave, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left ((hMeas Complex.re).pow_const 2).ennreal_ofReal]
  refine (add_le_add hRcost hIcost).trans_eq ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  dsimp only [E]
  ring

end Phi44.Proofs
