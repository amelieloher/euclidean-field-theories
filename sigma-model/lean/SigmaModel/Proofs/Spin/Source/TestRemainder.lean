module

public import SigmaModel.Proofs.Spin.Source.ScalarTaylor
public import SigmaModel.Proofs.Spin.Source.GaussianRemainder
public import SigmaModel.Proofs.Spin.Source.ActionGrowth

/-!
# Uniform scalar test remainder
L3472–L3475. The local Taylor remainder extends to an integrated
remainder on the entire free Gaussian chart.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- The polynomial family and its direction derivative have polynomial growth. -/
theorem scalar_taylor_global {I : Type} [Fintype I]
    (A : (m : Fin 5) → (Fin m.val → I) → ℝ) (K σ g : ℝ)
    (hK : 1 ≤ K) (hσ : 1 ≤ σ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hA : ∀ m, ∑ v, |A m v| ≤ K) (z h : I → ℝ) (hh : ‖h‖ ≤ K * σ ^ 20) :
    let S := fun z => ∑ m : Fin 5, g ^ m.val * spinWickEval (A m) z
    |S z| + |fderiv ℝ S z h| ≤ 25 * K * (1 + K) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4 := by
  intro S
  let B := 5 * K * (1 + K) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4
  have H (m : Fin 5) : |spinWickEval (A m) z| +
      |fderiv ℝ (spinWickEval (A m)) z h| ≤ B := by
    by_cases hm : m.val = 0
    · have he : m = 0 := Fin.ext hm
      subst m
      have hv : spinWickEval (A 0) = fun _ => ∑ v, A 0 v := by
        funext z
        simp [spinWickEval]
      rw [hv]
      have hd : fderiv ℝ (fun _ : I → ℝ => ∑ v, A 0 v) z = 0 := by simp
      rw [hd, zero_apply, abs_zero, add_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((hA 0).trans ?_)
      have h₁ : 1 ≤ (1 + K) ^ 4 := one_le_pow₀ (by linarith)
      have h₂ : 1 ≤ σ ^ 100 := one_le_pow₀ hσ
      have h₃ : 1 ≤ (1 + ‖z‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg z])
      dsimp only [B]
      calc
        K ≤ 5 * K := by linarith
        _ ≤ 5 * K * ((1 + K) ^ 4 * σ ^ 100 * (1 + ‖z‖) ^ 4) :=
          le_mul_of_one_le_right (by positivity)
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃)
        _ = _ := by ring
    · exact fine_polynomial_growth (by omega : 0 < m.val) (by omega : m.val ≤ 4)
        (A m) K σ hK hσ ((hA m).trans
          (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hσ))) h hh z
  have hd := scalar_taylor_direction A Finset.univ g z h
  change |S z| + |fderiv ℝ S z h| ≤ _
  rw [show fderiv ℝ S z h = ∑ m : Fin 5, g ^ m.val *
    fderiv ℝ (spinWickEval (A m)) z h from hd]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ m : Fin 5, B := by
      apply Finset.sum_le_sum
      intro m _
      rw [← mul_add]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg hg')).trans (H m)
    _ = _ := by simp [B]; ring

/-- A common bound for the local and global Taylor error. -/
theorem scalar_test_error (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (K : ℝ) (hK : 1 ≤ K) :
    ∃ B b₀ : ℝ, ∃ d : ℕ, 1 ≤ B ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 < σ → σ ≤ 2 * (1 + Real.log b) →
        (n : ℝ) ≤ σ ^ 2 → |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 →
        ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ) (L : Tensor n l →L[ℝ] ℝ),
          (∑ x, p x) = 1 → (∑ x, |p x|) ≤ K → ‖L‖ ≤ 1 →
          ∀ J : ScalarChartJet e σ p L, (∀ m, ∑ v, |J.scalar m v| ≤ K) →
          ∀ h : X × Fin n → ℝ, ‖h‖ ≤ K * σ ^ 20 →
          let F := fun z => L (spinLinear (n := n) l p
            (fun x => spinChartReadAmbient e (spinNoise b) σ z x))
          let err := fun z => F z - ∑ m : Fin 5, spinNoise b ^ m.val * spinWickEval (J.scalar m) z
          let R := fun z => |err z| + |fderiv ℝ err z h|
          ContDiff ℝ 1 F ∧ Continuous R ∧
            (∀ z, R z ≤ B * σ ^ d * (1 + ‖z‖) ^ 4) ∧
            (∀ z, ‖z‖ ≤ σ ^ 16 → R z ≤ B * spinNoise b ^ 5 * σ ^ d) := by
  obtain ⟨C, b₀, d₀, hC, hb₀, Hloc⟩ := scalar_chart_local n l hn hl K hK
  obtain ⟨D, hD, Hglob⟩ := chart_readout_global n l (by omega) K hK
  let d := d₀ + 120
  let B := 1 + D * K + 25 * K * (1 + K) ^ 4 + C * (1 + K)
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ D * K + 25 * K * (1 + K) ^ 4 + C * (1 + K) by positivity]
  refine ⟨B, b₀, d, hB, hb₀, ?_⟩
  intro b σ hb hσ hσ' hnσ hgsmall X _ e p L hp hpabs hL J hA h hh F err R
  have hbpos : 0 < b := by linarith
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hg' : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hσ₁ := hσ.le
  let G := fun z => spinLinear (n := n) l p
    (fun x => spinChartReadAmbient e (spinNoise b) σ z x)
  let S := fun z => ∑ m : Fin 5, spinNoise b ^ m.val * spinWickEval (J.scalar m) z
  have H := Hglob e (spinNoise b) σ (by linarith) hgsmall p hpabs
  have hF : ContDiff ℝ 1 F := L.contDiff.comp H.1
  have hS : ContDiff ℝ 1 S := ContDiff.sum fun m _ =>
    contDiff_const.mul ((scalar_wick_smooth (J.scalar m)).of_le (by norm_num))
  have he : ContDiff ℝ 1 err := hF.sub hS
  refine ⟨hF, he.continuous.abs.add
    (((he.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs), ?_, ?_⟩
  · intro z
    have hG : ‖G z‖ ≤ 1 := (H.2 z h).1
    have hGd : ‖fderiv ℝ G z h‖ ≤ D * |spinNoise b| * ‖h‖ := (H.2 z h).2
    have hf : |F z| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hG)
    have hd : |fderiv ℝ F z h| ≤ D * K * σ ^ 20 := by
      change |fderiv ℝ (L ∘ G) z h| ≤ _
      rw [fderiv_comp z L.differentiableAt (H.1.differentiable one_ne_zero z), L.fderiv,
        ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
      refine (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
        (hGd.trans ?_))
      rw [abs_of_pos hg]
      calc
        _ ≤ D * 1 * (K * σ ^ 20) := by gcongr
        _ = _ := by ring
    have hs := scalar_taylor_global J.scalar K σ (spinNoise b) hK hσ₁ hg.le hg' hA z h hh
    change |S z| + |fderiv ℝ S z h| ≤ _ at hs
    change |F z - S z| + |fderiv ℝ (F - S) z h| ≤ _
    rw [fderiv_sub (hF.differentiable one_ne_zero z) (hS.differentiable one_ne_zero z),
      sub_apply]
    have H₁ : |F z - S z| ≤ |F z| + |S z| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (F z) (S z)
    have H₂ : |fderiv ℝ F z h - fderiv ℝ S z h| ≤
        |fderiv ℝ F z h| + |fderiv ℝ S z h| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (fderiv ℝ F z h) (fderiv ℝ S z h)
    have hσd : 1 ≤ σ ^ d := one_le_pow₀ hσ₁
    have hpd : σ ^ 20 ≤ σ ^ d := pow_le_pow_right₀ hσ₁ (by dsimp [d]; omega)
    have hsd : σ ^ 100 ≤ σ ^ d := pow_le_pow_right₀ hσ₁ (by dsimp [d]; omega)
    have hz : 1 ≤ (1 + ‖z‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg z])
    have h1 : 1 ≤ σ ^ d * (1 + ‖z‖) ^ 4 := one_le_mul_of_one_le_of_one_le hσd hz
    have h2 : D * K * σ ^ 20 ≤ D * K * σ ^ d * (1 + ‖z‖) ^ 4 :=
      (mul_le_mul_of_nonneg_left hpd (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hz)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsd
      (show 0 ≤ 25 * K * (1 + K) ^ 4 by positivity))
      (pow_nonneg (show 0 ≤ 1 + ‖z‖ by positivity) 4)
    have h4 : 0 ≤ C * (1 + K) * σ ^ d * (1 + ‖z‖) ^ 4 := by positivity
    dsimp only [B]
    nlinarith only [hf, hd, hs, H₁, H₂, h1, h2, h3, h4]
  · intro z hz
    have hsite (x : X) : ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ ≤ σ ^ 18 :=
      (site_coord_norm_le (by omega : 1 ≤ n) z x).trans (calc
        (n : ℝ) * ‖z‖ ≤ σ ^ 2 * σ ^ 16 := by gcongr
        _ = σ ^ 18 := by ring)
    refine (Hloc b σ hb hσ hσ' hgsmall e p L hp hpabs hL J z h hsite).trans ?_
    have hhh : 1 + ‖h‖ ≤ (1 + K) * σ ^ 20 := by
      nlinarith only [hh, one_le_pow₀ hσ₁ (n := 20)]
    have h₁ := mul_le_mul_of_nonneg_left hhh (show 0 ≤ C * spinNoise b ^ 5 * σ ^ d₀ by positivity)
    have h₂ : σ ^ (d₀ + 20) ≤ σ ^ d := pow_le_pow_right₀ hσ₁ (by dsimp [d]; omega)
    have h₃ : C * (1 + K) ≤ B := by
      dsimp only [B]
      linarith [show 0 ≤ D * K + 25 * K * (1 + K) ^ 4 by positivity]
    calc
      _ ≤ C * (1 + K) * spinNoise b ^ 5 * σ ^ (d₀ + 20) := h₁.trans_eq (by rw [pow_add]; ring)
      _ ≤ _ := by gcongr

end SigmaModel.SpinSource
