module

public import SigmaModel.Statements.Loc.Determinant
public import SigmaModel.Proofs.Loc.PinLower.FoldedForm
public import SigmaModel.Proofs.Bg.Gauss2.Pinned.Fourier
public import SigmaModel.Proofs.Bg.Lattice.Green.Diagonal

/-! LocPinnedCovariance: cofactor and diagonal and trace bounds, L3164–L3174. -/

public section

open Finset
open scoped Matrix

namespace SigmaModel

open Bg Bg.TorusGreenLemmas LocPin

private theorem elliptic_torus {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {t w : ℕ} [NeZero t] [NeZero w] (k : Site t w) :
    F.lower * latticeOmega (torusMomentum k) ≤ formSymbol κ (torusMomentum k) := by
  rw [← symbol_eq_omega]
  exact (hκ.elliptic _ (momentum_bound k)).1

private theorem symbol_zero {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {t w : ℕ} [NeZero t] [NeZero w] :
    formSymbol κ (torusMomentum (0 : Site t w)) = 0 := by
  have hp : torusMomentum (0 : Site t w) = 0 := by
    funext i
    fin_cases i <;> simp [torusMomentum]
  rw [hp]
  have h := hκ.elliptic 0 (fun _ => by simp [Real.pi_nonneg])
  simp [latticeSymbol] at h
  exact le_antisymm h.2 h.1

private theorem inverse_sum_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {t w : ℕ} [NeZero t] [NeZero w] :
    4 / (Fintype.card (Site t w) : ℝ) *
        ∑ k ∈ univ.erase (0 : Site t w), (formSymbol κ (torusMomentum k))⁻¹ ≤
      (4 / F.lower) * torusGreen (0 : Site t w) := by
  rw [site_card]
  have hg : torusGreen (0 : Site t w) = ((t : ℝ) * w)⁻¹ *
      ∑ k ∈ univ.erase (0 : Site t w), (latticeOmega (torusMomentum k))⁻¹ := by
    simp only [torusGreen, wave_zero, Complex.one_re, one_div]
  rw [hg]
  calc
    _ ≤ 4 / ((t : ℝ) * w) *
        ∑ k ∈ univ.erase (0 : Site t w),
          (F.lower * latticeOmega (torusMomentum k))⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun k hk =>
        inv_anti₀ (mul_pos F.lower_pos (omega_pos k (mem_erase.mp hk).1))
          (elliptic_torus hκ k)
    _ = _ := by simp_rw [mul_inv, ← mul_sum]; ring

theorem LocPinnedCovariance.proof : LocPinnedCovariance.Stmt := by
  intro F r₀ r₁ hr₀ _
  let R := max 1 (max r₁ r₀⁻¹)
  obtain ⟨_, _, _, hG⟩ := TorusGreenDiagonal.proof
  obtain ⟨B, hB, hbound⟩ := hG R (le_max_left _ _)
  refine ⟨4 / F.lower * B, mul_pos (div_pos (by norm_num) F.lower_pos) hB, ?_⟩
  intro κ hκ t w _ _ ht hw hratio
  have hwp : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have htp : 0 < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hr : (t : ℝ) ≤ R * w :=
    ((div_le_iff₀ hwp).mp hratio.2).trans
      (mul_le_mul_of_nonneg_right ((le_max_left r₁ _).trans (le_max_right _ _)) hwp.le)
  have hl : (w : ℝ) ≤ R * t := by
    have h := (le_div_iff₀ hwp).mp hratio.1
    have h' : (w : ℝ) ≤ r₀⁻¹ * t := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr₀]
      rwa [mul_comm]
    exact h'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right r₁ _).trans (le_max_right _ _)) htp.le)
  let T := Periods.square t w
  let M : Matrix (Site t w) (Site t w) ℝ := foldKernel T.lift T.proj (convKer κ)
  let f (k : Site t w) := formSymbol κ (torusMomentum k)
  have hpos : ∀ k ≠ 0, 0 < f k := fun k hk =>
    (mul_pos F.lower_pos (omega_pos k hk)).trans_le (elliptic_torus hκ k)
  have hs := ObsEdgeLift.weighted_summable F.rate_pos.le
    (by simpa [FormDistLe] using hκ.decay : FormDistLe κ 0 F.rate F.upper)
  obtain ⟨hpd, hdet, hdiag, htrace⟩ := PinnedGaussianFourier.proof t w M 0 f
    (form_fold_posSemidef T hκ) (symbol_zero hκ) hpos
    (fold_eigen hs (ObsEdgeLift.form_even hκ))
  have hlog : Real.log (2 * (min t w : ℕ)) ≤ Real.log (2 * (w : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.mul_le_mul_left 2 (min_le_right t w)
  have hv := (inverse_sum_bound hκ (t := t) (w := w)).trans
    ((mul_le_mul_of_nonneg_left (hbound t w ht hw hr hl)
      (div_nonneg (by norm_num) F.lower_pos.le)).trans
      (show 4 / F.lower * (B * Real.log (2 * (min t w : ℕ))) ≤
          4 / F.lower * B * Real.log (2 * w) by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hB.le)
          (div_nonneg (by norm_num) F.lower_pos.le)))
  have hprod : Real.exp (locReducedLog κ t w) = ∏ k ∈ univ.erase 0, f k := by
    unfold locReducedLog
    rw [Real.exp_sum]
    exact prod_congr rfl fun k hk => Real.exp_log (hpos k (mem_erase.mp hk).1)
  intro K
  change (pinnedMatrix M 0).PosDef ∧ _ 
  refine ⟨hpd, ?_, fun x => (hdiag x).2.trans hv, ?_⟩
  · rw [hprod, ← site_card (t := t) (w := w)]
    exact hdet
  · have htr := htrace 1
    simp only [Nat.cast_one, one_mul] at htr
    have hn : 0 ≤ (Fintype.card (Site t w) : ℝ) - 1 := by
      exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
    have hh := htr.trans (mul_le_mul_of_nonneg_left hv hn)
    rw [site_card] at hh
    have hln : 0 ≤ 4 / F.lower * B * Real.log (2 * (w : ℝ)) := by
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) F.lower_pos.le) hB.le)
        (Real.log_nonneg (by exact_mod_cast show 1 ≤ 2 * w by omega))
    exact hh.trans (by nlinarith)
    
end SigmaModel
