module

public import SigmaModel.Proofs.Drift.MapFolding.Coupling
public import SigmaModel.Proofs.Drift.MapFolding.CoupledJets
import SigmaModel.Proofs.Drift.MapContraction.MatchJets

/-!
# Taylor errors with the decay of the matched coefficients

L2430–L2433. Matching determines the comparison coefficients at the
output decay rate. The rational quadratic term has order-three error.
-/

public section

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapContraction

private theorem polynomial_jet_zero (x y z u : ℝ) :
    iteratedDeriv 3 (fun t : ℝ => x + t * y + t ^ 2 * z) u = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp [iteratedDeriv_const, iteratedDeriv_mul_const_field, iteratedDeriv_fun_id,
    iteratedDeriv_pow, Nat.descFactorial]

private theorem linear_jet_zero (x y u : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => x + t * y) u = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  simp [iteratedDeriv_const, iteratedDeriv_mul_const_field, iteratedDeriv_fun_id]

theorem weighted_quadratic_taylor {f : ℝ → ℝ} {t W J B α ζ k₀ k₁ k₂ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hW : 0 < W) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hαζ : |α| + |ζ| ≤ B) (hr : 1 / 2 ≤ driftCoupling α ζ t)
    (hf : ∀ u ∈ Set.Icc 0 t, ContDiffAt ℝ 3 f u)
    (hb : ∀ u ∈ Set.Icc 0 t, ∀ j ≤ 3, W * |iteratedDeriv j f u| ≤ J)
    (hm : ∀ j : Fin 3, iteratedDeriv j.val f 0 =
      iteratedDeriv j.val (fun v => driftCoupling α ζ v *
        (k₀ + (v / driftCoupling α ζ v) * k₁ + (v / driftCoupling α ζ v) ^ 2 * k₂)) 0) :
    W * |f t - driftCoupling α ζ t *
      (k₀ + (t / driftCoupling α ζ t) * k₁ + (t / driftCoupling α ζ t) ^ 2 * k₂)| ≤
      (1 + 2 * B * (1 + B)) * J * t ^ 3 := by
  let p (v : ℝ) := k₀ + v * (k₁ + α * k₀) + v ^ 2 * (k₂ + ζ * k₀)
  have hmatch (j : ℕ) (hj : j ≤ 2) : iteratedDeriv j f 0 = iteratedDeriv j p 0 := by
    let i : Fin 3 := ⟨j, by omega⟩
    have h₁ := hm i
    have h₂ := coupling_jet k₀ k₁ k₂ α ζ i
    have h₃ := quadratic_jet k₀ (k₁ + α * k₀) (k₂ + ζ * k₀) i
    have he := h₂.trans h₃.symm
    exact h₁.trans (by simpa only [pow_one, p] using he)
  have hbound (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      |iteratedDeriv 3 f u - iteratedDeriv 3 p u| ≤ J / W := by
    rw [polynomial_jet_zero, sub_zero]
    exact (le_div_iff₀ hW).mpr (by rw [mul_comm]; exact hb u hu 3 le_rfl)
  have h := matched_taylor_bound (n := 2) ht (div_nonneg hJ hW.le)
    hf (fun u _ => by dsimp [p]; fun_prop) hmatch hbound
  have h₀ : W * |k₀| ≤ J := by
    have he := hm (0 : Fin 3)
    simp [driftCoupling, iteratedDeriv_zero] at he
    simpa only [iteratedDeriv_zero, he] using hb 0 ⟨le_rfl,ht.le⟩ 0 (by decide)
  have h₂ : W * |k₂ + ζ * k₀| ≤ J := by
    have he := (hm (2 : Fin 3)).trans (by
      simpa only [pow_one] using coupling_jet k₀ k₁ k₂ α ζ (2 : Fin 3))
    norm_num at he
    have hb' := hb 0 ⟨le_rfl,ht.le⟩ 2 (by decide)
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb'
    nlinarith [mul_nonneg hW.le (abs_nonneg (k₂ + ζ * k₀))]
  have hζ : |ζ| ≤ B := (le_add_of_nonneg_left (abs_nonneg α)).trans hαζ
  have hk₂ : W * |k₂| ≤ (1 + B) * J := by
    calc
      _ = W * |(k₂ + ζ * k₀) - ζ * k₀| := by ring_nf
      _ ≤ W * (|k₂ + ζ * k₀| + |ζ * k₀|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hW.le
      _ = W * |k₂ + ζ * k₀| + |ζ| * (W * |k₀|) := by rw [abs_mul]; ring
      _ ≤ J + B * J := add_le_add h₂
        (mul_le_mul hζ h₀ (by positivity) hB)
      _ = _ := by ring
  have hrem := coupled_quadratic_remainder hαζ ht.le ht₁ hr
    (k₀ := k₀) (k₁ := k₁) (k₂ := k₂)
  let v := driftCoupling α ζ t *
    (k₀ + (t / driftCoupling α ζ t) * k₁ + (t / driftCoupling α ζ t) ^ 2 * k₂)
  change W * |f t - v| ≤ _
  have he : f t - v = (f t - p t) + (p t - v) := by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hW.le).trans ?_
  rw [mul_add, abs_sub_comm (p t)]
  have hp : W * |f t - p t| ≤ J * t ^ 3 :=
    (mul_le_mul_of_nonneg_left h hW.le).trans_eq (by field_simp)
  have hv : W * |v - p t| ≤ (2 * B * ((1 + B) * J)) * t ^ 3 := by
    calc
      _ ≤ W * ((2 * B * |k₂|) * t ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hW.le
        simpa only [v, p, add_comm k₁, add_comm k₂] using hrem
      _ = 2 * B * (W * |k₂|) * t ^ 3 := by ring
      _ ≤ _ := by gcongr
  exact (add_le_add hp hv).trans_eq (by ring)

theorem weighted_quartic_taylor {f : ℝ → ℝ} {t W J B α ζ f₀ f₁ : ℝ}
    (ht : 0 < t) (hW : 0 < W) (hJ : 0 ≤ J)
    (hαζ : |α| + |ζ| ≤ B) (hr : 1 / 2 ≤ driftCoupling α ζ t)
    (hf : ∀ u ∈ Set.Icc 0 t, ContDiffAt ℝ 2 f u)
    (hb : ∀ u ∈ Set.Icc 0 t, ∀ j ≤ 2, W * |iteratedDeriv j f u| ≤ J)
    (hm : ∀ j : Fin 2, iteratedDeriv j.val f 0 =
      iteratedDeriv j.val (fun v => driftCoupling α ζ v * (f₀ + v / driftCoupling α ζ v * f₁)) 0) :
    W * |f t - driftCoupling α ζ t * (f₀ + t / driftCoupling α ζ t * f₁)| ≤
      (1 + B) * J * t ^ 2 := by
  let p (v : ℝ) := f₀ + v * (f₁ + α * f₀)
  have hmatch (j : ℕ) (hj : j ≤ 1) : iteratedDeriv j f 0 = iteratedDeriv j p 0 := by
    interval_cases j
    · simpa [iteratedDeriv_zero, driftCoupling, p] using hm (0 : Fin 2)
    · have h₂ := coupling_jet f₀ f₁ 0 α ζ (1 : Fin 3)
      have h₃ := quadratic_jet f₀ (f₁ + α * f₀) 0 (1 : Fin 3)
      norm_num [p, ← iteratedDeriv_one] at h₂ h₃
      have h₁ := hm (1 : Fin 2)
      exact h₁.trans (h₂.trans h₃.symm)
  have h := matched_taylor_bound (n := 1) ht (div_nonneg hJ hW.le) hf
    (fun u _ => by dsimp [p]; fun_prop) hmatch
    (fun u hu => by
      rw [linear_jet_zero, sub_zero]
      exact (le_div_iff₀ hW).mpr (by rw [mul_comm]; exact hb u hu 2 le_rfl))
  have h₀ : W * |f₀| ≤ J := by
    have he := hm (0 : Fin 2)
    simp [driftCoupling, iteratedDeriv_zero] at he
    simpa only [iteratedDeriv_zero, he] using hb 0 ⟨le_rfl,ht.le⟩ 0 (by decide)
  let v := driftCoupling α ζ t * (f₀ + t / driftCoupling α ζ t * f₁)
  have hv : v - p t = ζ * f₀ * t ^ 2 := by
    simpa only [v, p, add_comm f₁] using
      coupled_quartic_remainder (α := α) (ζ := ζ) (t := t) (f₀ := f₀) (f₁ := f₁)
        (by linarith : driftCoupling α ζ t ≠ 0)
  have hζ : |ζ| ≤ B := (le_add_of_nonneg_left (abs_nonneg α)).trans hαζ
  have hB := (abs_nonneg ζ).trans hζ
  change W * |f t - v| ≤ _
  rw [show f t-v = (f t-p t) + (p t-v) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hW.le).trans ?_
  rw [mul_add, abs_sub_comm (p t), hv, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
  have hp : W * |f t-p t| ≤ J * t ^ 2 :=
    (mul_le_mul_of_nonneg_left h hW.le).trans_eq (by field_simp)
  calc
    _ = W * |f t-p t| + |ζ| * (W * |f₀|) * t ^ 2 := by ring
    _ ≤ J * t ^ 2 + B * J * t ^ 2 := by gcongr
    _ = _ := by ring

theorem weighted_sextic_taylor {f : ℝ → ℝ} {t W J B α ζ g : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hW : 0 < W) (hJ : 0 ≤ J)
    (hαζ : |α| + |ζ| ≤ B)
    (hf : ∀ u ∈ Set.Icc 0 t, ContDiffAt ℝ 1 f u)
    (hb : ∀ u ∈ Set.Icc 0 t, ∀ j ≤ 1, W * |iteratedDeriv j f u| ≤ J)
    (hm : f 0 = g) :
    W * |f t-driftCoupling α ζ t * g| ≤ (1 + B) * J * t := by
  have h := matched_taylor_bound (n := 0) ht (div_nonneg hJ hW.le)
    hf (fun _ _ => contDiffAt_const (c := g))
    (fun j hj => by
      have hj' : j = 0 := by omega
      subst j
      exact hm)
    (fun u hu => by
      norm_num [iteratedDeriv_const]
      exact (le_div_iff₀ hW).mpr (by
        rw [mul_comm]
        simpa only [iteratedDeriv_one] using hb u hu 1 le_rfl))
  have h₀ : W * |g| ≤ J := by
    simpa only [iteratedDeriv_zero, hm] using hb 0 ⟨le_rfl,ht.le⟩ 0 (by decide)
  have hα : |α + ζ * t| ≤ B := calc
    _ ≤ |α| + |ζ * t| := abs_add_le _ _
    _ ≤ |α| + |ζ| := by
      rw [abs_mul, abs_of_nonneg ht.le]
      exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg ζ) ht₁)
    _ ≤ _ := hαζ
  have hB : 0 ≤ B := (abs_nonneg (α + ζ * t)).trans hα
  rw [show f t-driftCoupling α ζ t * g = (f t-g) - (driftCoupling α ζ t * g-g) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hW.le).trans ?_
  rw [mul_add, coupled_sextic_remainder, abs_mul, abs_mul, abs_of_nonneg ht.le]
  have hp : W * |f t-g| ≤ J * t := by
    simpa only [pow_one] using
      (mul_le_mul_of_nonneg_left h hW.le).trans_eq (by field_simp; simp)
  calc
    _ = W * |f t-g| + |α + ζ * t| * (W * |g|) * t := by ring
    _ ≤ J * t + B * J * t := by gcongr
    _ = _ := by ring

end SigmaModel.DriftMapFold

