module

public import YMFlow.M1.Proofs.Stability.Core2
import YMFlow.Lib.Misc.Misc10

/-!
# Stability: the bound of the symbols of `K̃_m - K_m` on the cube and on all of `ℝ⁴`
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open YMFlow.Stability (epsI accum Body)
open scoped ENNReal

@[expose] noncomputable def Bconst (η ν c0 ν0 θ CS : ℝ) : ℝ :=
  16 * (4 * η⁻¹ * (ν ^ 2)⁻¹) * (4 * c0⁻¹ * (ν0 ^ 2)⁻¹) * (64 * CS * Aconst η θ)

theorem Bconst_nonneg {η ν c0 ν0 θ CS : ℝ} (hη : 0 < η) (hν : 0 < ν) (hc0 : 0 < c0) (hν0 : 0 < ν0)
    (hθ : 0 < θ) (hCS : 0 < CS) : 0 ≤ Bconst η ν c0 ν0 θ CS := by
  unfold Bconst Aconst; positivity

theorem symDiff_kbox_le (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) {p : BlockParams}
    {η ν c0 ν0 θ μ CS : ℝ} {m0 : ℕ} {Kt : ℕ → Kern} (hD : CoreData p η ν c0 ν0 θ μ m0 Kt)
    (hη : 0 < η) (hν : 0 < ν) (hc0 : 0 < c0) (hν0 : 0 < ν0) (hθ : 0 < θ) (hμ : 0 < μ)
    (hCS : 0 < CS) (hC : ∀ j, Symbols.Conj p.b p.r j CS) {m : ℕ} (hm : m ≤ m0) (hm1 : 1 ≤ m)
    (hacc : accum p Kt m ≠ ⊤) {k : Dir → ℝ} (hk : k ∈ kbox) :
    mnorm ((Kt m).symbolK k - (Kseq p m).symbolK k) ≤
      Bconst η ν c0 ν0 θ CS * kEuc k ^ 4 * (accum p Kt m).toReal := by
  have hB0 := Bconst_nonneg hη hν hc0 hν0 hθ hCS
  have hX := hD.cls m hm1 hm
  have hY := hD.clsS m
  by_cases hk0 : k = 0
  · subst hk0
    rw [symbolK_zero hL hX hη hν.le, symbolK_zero hL hY hc0 hν0.le, sub_zero, mnorm_zero', Lib.Misc.kEuc_zero]
    simp
  · have h1 := symb_diff_bound hL hX hY hη hν hc0 hν0 hk hk0
    have h2 := transInv_diff_bound hL hLap hD hη hν hθ hμ hCS hC m hm hacc hk hk0
    have h3 : 0 ≤ 16 * (4 * η⁻¹ * (ν ^ 2)⁻¹) * (4 * c0⁻¹ * (ν0 ^ 2)⁻¹) * kEuc k ^ 4 := by positivity
    refine h1.trans ?_
    calc 16 * (4 * η⁻¹ * (ν ^ 2)⁻¹) * (4 * c0⁻¹ * (ν0 ^ 2)⁻¹) * kEuc k ^ 4 *
          mnorm ((Kt m).transInv k - (Kseq p m).transInv k)
        ≤ 16 * (4 * η⁻¹ * (ν ^ 2)⁻¹) * (4 * c0⁻¹ * (ν0 ^ 2)⁻¹) * kEuc k ^ 4 *
          (64 * CS * Aconst η θ * (accum p Kt m).toReal) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by unfold Bconst; ring

end YMFlow.M1.Stability
