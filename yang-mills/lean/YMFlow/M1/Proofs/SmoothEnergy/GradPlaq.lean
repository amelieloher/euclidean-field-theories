module

public import YMFlow.M1.Proofs.SmoothEnergy.Grad
public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.SUChart.SUChart07

/-!
# SmoothEnergy: the gradient inequality (source 07:302-318)

`grad_ineq`: if `Υ` has first derivatives bounded by `Cp α` in unit directions, second derivative along
curves at least `-Cp α ‖A‖²` and `Υ ≤ Cp α² 𝒩_τ`, then at every field
`min(τ,8)/(16 Cp α) Σ_e |∇Υ_e|² ≤ Cp α² 𝒩_{τ/2}(U) - Υ(U)`.
-/

@[expose] public section

open scoped ContDiff

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ}

section SUfacts

variable (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
  (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
  (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)

include hmul hconj in
theorem abs_mid_le (a g b : SU N) : absSU (a * g * b) ≤ absSU g + absSU (a * b) := by
  have : a * g * b = (a * g * a⁻¹) * (a * b) := by group
  rw [this]
  exact (hmul _ _).trans (by rw [hconj])

include hmul hconj hinv in
theorem abs_perturb4 (g₁ g₂ g₃ g₄ a₁ a₂ a₃ a₄ : SU N) :
    absSU ((g₁ * a₁) * (g₂ * a₂) * (g₃ * a₃)⁻¹ * (g₄ * a₄)⁻¹) ≤
      absSU (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) + absSU g₁ + absSU g₂ + absSU g₃ + absSU g₄ := by
  have e1 : (g₁ * a₁) * (g₂ * a₂) * (g₃ * a₃)⁻¹ * (g₄ * a₄)⁻¹ =
      (g₁ * a₁ * g₂ * a₂ * a₃⁻¹ * g₃⁻¹ * a₄⁻¹) * g₄⁻¹ := by group
  have s1 := hmul (g₁ * a₁ * g₂ * a₂ * a₃⁻¹ * g₃⁻¹ * a₄⁻¹) g₄⁻¹
  have s2 := abs_mid_le hmul hconj (g₁ * a₁ * g₂ * a₂ * a₃⁻¹) g₃⁻¹ a₄⁻¹
  have s3 := abs_mid_le hmul hconj (g₁ * a₁) g₂ (a₂ * a₃⁻¹ * a₄⁻¹)
  have s4 := hmul g₁ (a₁ * a₂ * a₃⁻¹ * a₄⁻¹)
  have e2 : g₁ * a₁ * g₂ * a₂ * a₃⁻¹ * g₃⁻¹ * a₄⁻¹ = g₁ * a₁ * g₂ * a₂ * a₃⁻¹ * g₃⁻¹ * a₄⁻¹ := rfl
  have e3 : g₁ * a₁ * g₂ * a₂ * a₃⁻¹ * a₄⁻¹ = g₁ * a₁ * g₂ * (a₂ * a₃⁻¹ * a₄⁻¹) := by group
  have e4 : g₁ * a₁ * (a₂ * a₃⁻¹ * a₄⁻¹) = g₁ * (a₁ * a₂ * a₃⁻¹ * a₄⁻¹) := by group
  rw [hinv] at s1 s2
  rw [← e3] at s3
  rw [e4] at s3
  rw [e1]
  linarith

include hmul hconj hinv in
theorem abs_hol_expMul_le (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) {R : Type} [CommRing R]
    (B : Field R (Lie N)) {m : ℝ} (hB : ∀ e, ‖B e‖ ≤ m) (U : Field R (SU N)) (p : Plaq R) :
    absSU (hol (expMul B U) p) ≤ absSU (hol U p) + 4 * m := by
  have := abs_perturb4 hmul hconj hinv (expSU (B (p.1, p.2.1.1)))
    (expSU (B (p.1 + unit p.2.1.1, p.2.1.2))) (expSU (B (p.1 + unit p.2.1.2, p.2.1.1)))
    (expSU (B (p.1, p.2.1.2))) (U (p.1, p.2.1.1)) (U (p.1 + unit p.2.1.1, p.2.1.2))
    (U (p.1 + unit p.2.1.2, p.2.1.1)) (U (p.1, p.2.1.2))
  have h1 := (hexp (B (p.1, p.2.1.1))).trans (hB _)
  have h2 := (hexp (B (p.1 + unit p.2.1.1, p.2.1.2))).trans (hB _)
  have h3 := (hexp (B (p.1 + unit p.2.1.2, p.2.1.1))).trans (hB _)
  have h4 := (hexp (B (p.1, p.2.1.2))).trans (hB _)
  have e : hol (expMul B U) p = (expSU (B (p.1, p.2.1.1)) * U (p.1, p.2.1.1)) *
      (expSU (B (p.1 + unit p.2.1.1, p.2.1.2)) * U (p.1 + unit p.2.1.1, p.2.1.2)) *
      (expSU (B (p.1 + unit p.2.1.2, p.2.1.1)) * U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ *
      (expSU (B (p.1, p.2.1.2)) * U (p.1, p.2.1.2))⁻¹ := rfl
  rw [e]
  have e' : hol U p = U (p.1, p.2.1.1) * U (p.1 + unit p.2.1.1, p.2.1.2) *
      (U (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹ := rfl
  rw [e']
  linarith

include hmul hconj hinv in
theorem plaqCount_expMul_le (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) {L : ℕ+}
    (B : Field (Torus L) (Lie N)) {m : ℝ} (hB : ∀ e, ‖B e‖ ≤ m) (U : Field (Torus L) (SU N))
    {τ s : ℝ} (hs : s ≤ τ - 4 * m) : plaqCount τ (expMul B U) ≤ plaqCount s U := by
  classical
  unfold plaqCount
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have := abs_hol_expMul_le hmul hconj hinv hexp B hB U p
  linarith [hp.2]

theorem expMul_zero' {R : Type} (U : Field R (SU N)) : expMul (0 : Field R (Lie N)) U = U := by
  funext e
  simp [expMul, Lib.SUChart.expSU_zero']

include hmul hconj hinv in
/-- The gradient inequality. -/
theorem grad_ineq (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖) {L : ℕ+}
    {Υ : Field (Torus L) (SU N) → ℝ} {Cp α τ : ℝ} (hCp : 1 ≤ Cp) (hα : 1 ≤ α) (hτ : 0 < τ)
    (hCk : ∀ U, DifferentiableAt ℝ (chartF Υ U) 0)
    (hd1 : ∀ (e : Link (Torus L)) (A : Field (Torus L) (Lie N)), IsUnitFieldAt e A →
      ∀ U, |mixedDeriv Υ (fun _ : Fin 1 => A) U| ≤ Cp * α)
    (hcurve : ∀ (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)),
      ContDiff ℝ 2 (fun t : ℝ => Υ (expMul (t • A) U)) ∧
        ∀ s, -(Cp * α * ∑ e, ‖A e‖ ^ 2) ≤ iteratedDeriv 2 (fun t : ℝ => Υ (expMul (t • A) U)) s)
    (hup : ∀ U, Υ U ≤ Cp * α ^ 2 * (plaqCount τ U : ℝ)) (U : Field (Torus L) (SU N)) :
    min τ 8 / (16 * (Cp * α)) * ∑ e, ‖lieGrad Υ U e‖ ^ 2 ≤
      Cp * α ^ 2 * (plaqCount (τ / 2) U : ℝ) - Υ U := by
  set M := Cp * α with hM
  have hM0 : 0 < M := by positivity
  set θ := min τ 8 with hθ
  have hθ0 : 0 < θ := lt_min hτ (by norm_num)
  have hθτ : θ ≤ τ := min_le_left _ _
  have hθ8 : θ ≤ 8 := min_le_right _ _
  set η := θ / (8 * M) with hη
  have hη0 : 0 < η := by positivity
  set A : Field (Torus L) (Lie N) := fun e => lieGrad Υ U e with hA
  set Q := ∑ e, ‖lieGrad Υ U e‖ ^ 2 with hQ
  have hnorm : ∀ e, ‖A e‖ ≤ M := fun e => norm_lieGrad_le (hCk U) (fun e A hA' => hd1 e A hA' U) e
  have hd0 : deriv (fun t : ℝ => Υ (expMul (t • A) U)) 0 = Q := (hasDerivAt_curve_grad (hCk U)).deriv
  obtain ⟨hc2, hsec⟩ := hcurve U A
  have hQ' : ∑ e, ‖A e‖ ^ 2 = Q := rfl
  have htay := taylor_lower hc2 (M := M * Q) (fun s => by
    have := hsec s; rw [hQ'] at this; linarith) hη0.le
  rw [hd0] at htay
  simp only [zero_smul, expMul_zero'] at htay
  have hB : ∀ e, ‖(η • A) e‖ ≤ η * M := fun e => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hη0.le]
    exact mul_le_mul_of_nonneg_left (hnorm e) hη0.le
  have h4m : 4 * (η * M) = θ / 2 := by rw [hη]; field_simp; ring
  have hcount := plaqCount_expMul_le hmul hconj hinv hexp (η • A) hB U (τ := τ) (s := τ / 2)
    (by linarith)
  have hupU := hup (expMul (η • A) U)
  have hcast : (plaqCount τ (expMul (η • A) U) : ℝ) ≤ (plaqCount (τ / 2) U : ℝ) := by
    exact_mod_cast hcount
  have hCp0 : 0 ≤ Cp * α ^ 2 := by positivity
  have hfin : Υ (expMul (η • A) U) ≤ Cp * α ^ 2 * (plaqCount (τ / 2) U : ℝ) :=
    hupU.trans (mul_le_mul_of_nonneg_left hcast hCp0)
  have hMη : M * η ≤ 1 := by
    rw [hη]; field_simp; linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun e _ => by positivity
  have h5 : η * Q / 2 ≤ η * Q - M * Q * η ^ 2 / 2 := by
    have : M * Q * η ^ 2 / 2 ≤ η * Q / 2 := by
      have := mul_le_mul_of_nonneg_left hMη (mul_nonneg hQ0 hη0.le)
      nlinarith
    linarith
  have e1 : min τ 8 / (16 * (Cp * α)) = η / 2 := by rw [hη]; field_simp; ring
  rw [e1]
  linarith

end SUfacts

end YMFlow.M1.SmoothEnergy
