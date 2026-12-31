module

public import SigmaModel.Statements.Bg.Forms.HilbertComplex
public import SigmaModel.Proofs.FormCalc.TwoRotations.Scales
import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Residual telescoping for two closed operators
TwoRotations and RotationScore, L4842–L4847 and L5935–L5938.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

open Bg

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

/-- The residuals at penalties (L^{2m}), written with respect to the initial graph. -/
structure ScaleResiduals (G : Submodule 𝕜 (WithLp 2 (E × F))) (L : ℝ) (u : E) where
  Y : ℕ → E
  T : ℕ → F
  residual : ∀ m, HilbertResidual.IsResidual G ((L ^ m) ^ 2) u (Y m) (T m)

namespace ScaleResiduals

variable {G : Submodule 𝕜 (WithLp 2 (E × F))} {L : ℝ} {u : E}
  (R : ScaleResiduals G L u)

noncomputable def size (m : ℕ) : ℝ := √(‖R.Y m‖ ^ 2 + (L ^ m) ^ 2 * ‖R.T m‖ ^ 2)

private theorem value (hL : 1 ≤ L) (m : ℕ) :
    HilbertResidual.cost G ((L ^ m) ^ 2) u =
      ‖R.Y m‖ ^ 2 + (L ^ m) ^ 2 * ‖R.T m‖ ^ 2 ∧
    ‖R.Y m‖ ≤ ‖u‖ ∧ (L ^ m) ^ 2 * ‖R.T m‖ ^ 2 ≤ ‖u‖ ^ 2 / 4 := by
  have hLp : 0 < L := by linarith
  have h := ResidualValue.proof 𝕜 E F G ((L ^ m) ^ 2) u (R.Y m) (R.T m)
    (by positivity) (R.residual m)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem size_nonneg (m : ℕ) : 0 ≤ R.size m := Real.sqrt_nonneg _

theorem residual_bounds (hL : 1 ≤ L) (m : ℕ) :
    ‖R.Y m‖ ≤ R.size m ∧ ‖R.T m‖ ≤ (L ^ m)⁻¹ * R.size m ∧
    ‖R.Y m‖ ≤ ‖u‖ ∧ ‖R.T m‖ ≤ (L ^ m)⁻¹ * ‖u‖ / 2 := by
  have h := R.value hL m
  have hp : 0 < L ^ m := pow_pos (by linarith) _
  have hs : R.size m ^ 2 = ‖R.Y m‖ ^ 2 + (L ^ m) ^ 2 * ‖R.T m‖ ^ 2 := by
    rw [size, Real.sq_sqrt (by positivity)]
  have hY : ‖R.Y m‖ ≤ R.size m := by
    apply (sq_le_sq₀ (norm_nonneg _) (R.size_nonneg m)).mp
    rw [hs]
    exact le_add_of_nonneg_right (by positivity)
  have hT : L ^ m * ‖R.T m‖ ≤ R.size m := by
    apply (sq_le_sq₀ (by positivity) (R.size_nonneg m)).mp
    rw [hs, mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ht : L ^ m * ‖R.T m‖ ≤ ‖u‖ / 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow]
    norm_num
    exact h.2.2
  refine ⟨hY, ?_, h.2.1, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
    exact hT
  · rw [inv_mul_eq_div, div_right_comm, le_div_iff₀ hp, mul_comm]
    exact ht

theorem size_mono (hL : 1 ≤ L) (m : ℕ) : R.size m ≤ R.size (m + 1) := by
  unfold size
  rw [← (R.value hL m).1, ← (R.value hL (m + 1)).1]
  apply Real.sqrt_le_sqrt
  refine (ResidualPenaltyLimit.proof 𝕜 E F G).1 u _ _ (sq_nonneg _) ?_
  have hp : 0 ≤ L ^ m := pow_nonneg (by linarith) _
  have hle : L ^ m ≤ L ^ (m + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right hp hL
  exact pow_le_pow_left₀ hp hle 2

omit [CompleteSpace E] [CompleteSpace F] in
theorem adjoint_step (m : ℕ) :
    GraphAdjoint G (R.T m - R.T (m + 1)) (R.Y (m + 1) - R.Y m) := by
  intro w hw
  have h₁ := (R.residual m).adj w hw
  have h₂ := (R.residual (m + 1)).adj w hw
  rw [inner_sub_left] at h₁ h₂
  rw [inner_sub_left, inner_sub_left]
  linear_combination h₁ - h₂

theorem step_norm (hL : 1 ≤ L) (m : ℕ) :
    ‖R.T m - R.T (m + 1)‖ ≤
      (1 + L) * (L ^ (m + 1))⁻¹ * R.size (m + 1) := by
  have hp : 0 < L := by linarith
  have hm : 0 < L ^ m := pow_pos hp _
  have hInv : (L ^ m)⁻¹ = L * (L ^ (m + 1))⁻¹ := by
    rw [pow_succ]
    field_simp
  calc
    _ ≤ ‖R.T m‖ + ‖R.T (m + 1)‖ := norm_sub_le _ _
    _ ≤ (L ^ m)⁻¹ * R.size m + (L ^ (m + 1))⁻¹ * R.size (m + 1) :=
      add_le_add (R.residual_bounds hL m).2.1 (R.residual_bounds hL (m + 1)).2.1
    _ ≤ (L ^ m)⁻¹ * R.size (m + 1) + (L ^ (m + 1))⁻¹ * R.size (m + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (R.size_mono hL m)
        (inv_nonneg.mpr hm.le)) le_rfl
    _ = _ := by rw [hInv]; ring

end ScaleResiduals

/-- A pairing admitting an adjunction bound in either factor. -/
structure ResidualPairing
    (G : Submodule 𝕜 (WithLp 2 (E × F))) (G' : Submodule 𝕜 (WithLp 2 (E' × F')))
    (e : ℝ) where
  pair : E →+ E' →+ 𝕜
  plain : ∀ x y, ‖pair x y‖ ≤ ‖x‖ * ‖y‖ * e
  left : ∀ x y t, GraphAdjoint G t x → ‖pair x y‖ ≤ ‖t‖ * ‖y‖ * e
  right : ∀ x y t, GraphAdjoint G' t y → ‖pair x y‖ ≤ ‖x‖ * ‖t‖ * e

variable {G : Submodule 𝕜 (WithLp 2 (E × F))}
  {G' : Submodule 𝕜 (WithLp 2 (E' × F'))} {L e : ℝ} {u : E} {w : E'}
  (R : ScaleResiduals G L u) (S : ScaleResiduals G' L w)
  (B : ResidualPairing G G' e)

private theorem pair_step (hL : 1 ≤ L) (he : 0 ≤ e) (m : ℕ) :
    ‖B.pair (R.Y (m + 1)) (S.Y (m + 1)) - B.pair (R.Y m) (S.Y m)‖ ≤
      2 * (1 + L) * (L ^ (m + 1))⁻¹ * (R.size (m + 1) * S.size (m + 1)) * e := by
  have hLp : 0 < L := by linarith
  have heq : B.pair (R.Y (m + 1)) (S.Y (m + 1)) - B.pair (R.Y m) (S.Y m) =
      B.pair (R.Y (m + 1) - R.Y m) (S.Y (m + 1)) +
        B.pair (R.Y m) (S.Y (m + 1) - S.Y m) := by
    simp only [map_sub, AddMonoidHom.sub_apply]
    abel
  have hR := R.step_norm hL m
  have hS := S.step_norm hL m
  have hY := (R.residual_bounds hL m).1.trans (R.size_mono hL m)
  have hY' := (S.residual_bounds hL (m + 1)).1
  have hRn := R.size_nonneg (m + 1)
  have hSn := S.size_nonneg (m + 1)
  rw [heq]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ‖R.T m - R.T (m + 1)‖ * ‖S.Y (m + 1)‖ * e +
        ‖R.Y m‖ * ‖S.T m - S.T (m + 1)‖ * e :=
      add_le_add (B.left _ _ _ (R.adjoint_step m)) (B.right _ _ _ (S.adjoint_step m))
    _ ≤ ((1 + L) * (L ^ (m + 1))⁻¹ * R.size (m + 1)) * S.size (m + 1) * e +
        R.size (m + 1) * ((1 + L) * (L ^ (m + 1))⁻¹ * S.size (m + 1)) * e := by
      gcongr
    _ = _ := by ring

private theorem pair_tail (hL : 1 ≤ L) (he : 0 ≤ e) (m : ℕ) :
    ‖B.pair u w - B.pair (R.Y m) (S.Y m)‖ ≤ (L ^ m)⁻¹ * (‖u‖ * ‖w‖) * e := by
  have hLp : 0 < L := by linarith
  have heq : B.pair u w - B.pair (R.Y m) (S.Y m) =
      B.pair (u - R.Y m) w + B.pair (R.Y m) (w - S.Y m) := by
    simp only [map_sub, AddMonoidHom.sub_apply]
    abel
  have hR := (R.residual_bounds hL m).2.2.2
  have hS := (S.residual_bounds hL m).2.2.2
  have hY := (R.residual_bounds hL m).2.2.1
  rw [heq]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ‖R.T m‖ * ‖w‖ * e + ‖R.Y m‖ * ‖S.T m‖ * e :=
      add_le_add (B.left _ _ _ (R.residual m).adj) (B.right _ _ _ (S.residual m).adj)
    _ ≤ ((L ^ m)⁻¹ * ‖u‖ / 2) * ‖w‖ * e +
        ‖u‖ * ((L ^ m)⁻¹ * ‖w‖ / 2) * e := by gcongr
    _ = _ := by ring

/-- Telescoping the two families of residuals, with the sharp last-scale tail. -/
theorem residual_pairing_le (hL : 1 ≤ L) (he : 0 ≤ e) (N : ℕ) :
    ‖B.pair u w‖ ≤ (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1),
      (L ^ m)⁻¹ * (R.size m * S.size m) + (L ^ N)⁻¹ * (‖u‖ * ‖w‖)) * e := by
  rw [← abs_of_nonneg (norm_nonneg (B.pair u w))]
  refine scale_sum hL he ‖B.pair u w‖ (fun m => ‖B.pair (R.Y m) (S.Y m)‖)
    R.size S.size R.size_nonneg S.size_nonneg ?_ ?_ ?_ N
  · rw [abs_of_nonneg (norm_nonneg _)]
    exact (B.plain _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (R.residual_bounds hL 0).1 (S.residual_bounds hL 0).1
        (norm_nonneg _) (R.size_nonneg 0)) he)
  · intro m
    exact (abs_norm_sub_norm_le _ _).trans (pair_step R S B hL he m)
  · intro m
    exact (abs_norm_sub_norm_le _ _).trans (pair_tail R S B hL he m)

end SigmaModel.FormCalc.TwoRotations
