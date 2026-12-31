module

public import SigmaModel.Proofs.Mob.Telescope.Window

/-!
# MobDerivativeTelescope

Paper L5335–L5342. The local derivative estimate uses L5308–L5311 and
direction closeness at the original and narrower mollification widths.
The inverse-power barrier sums the derivative-product recurrence.
-/

public section

namespace SigmaModel

open MeasureTheory MobTelescope
open scoped ENNReal Matrix.Norms.L2Operator

theorem MobDerivativeTelescope.proof_of
    (hClose : MobDirectionCloseness.Stmt) (hProj : MobProjectionGram.Stmt) :
    MobDerivativeTelescope.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁, hL₁, hclose⟩ := hClose n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₂, hL₂, hproj⟩ := hProj n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L iL hL hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  have hL1 := (le_max_left L₁ L₂).trans hL
  have hL2 := (le_max_right L₁ L₂).trans hL
  have hL' : 2 ≤ L := by omega
  obtain ⟨H₁, hH₁, hclose⟩ :=
    hclose L hL1 hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨H₂, hH₂, hproj⟩ :=
    hproj L hL2 hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), ?_⟩
  intro H hH
  obtain ⟨c₁, hc₁, hclose⟩ := hclose H ((le_max_left H₁ H₂).trans hH)
  obtain ⟨c₂, hc₂, hproj⟩ := hproj H ((le_max_right H₁ H₂).trans hH)
  refine ⟨max (4 * c₁) c₂, hc₂.trans_le (le_max_right _ _), ?_⟩
  intro c hc ρ hρ p M hp hM
  have hc' : 0 < c := hc₂.trans_le ((le_max_right _ _).trans hc)
  have hcc₁ : c₁ ≤ c := by linarith [(le_max_left (4 * c₁) c₂).trans hc]
  have hcc₁' : c₁ ≤ c / 4 := by linarith [(le_max_left (4 * c₁) c₂).trans hc]
  have hcc₂ : c₂ ≤ c := (le_max_right _ _).trans hc
  let γ := stiffGamma n L
  have hγ : 0 < γ := SpinPredictionBounds.gamma_pos hn hL'
  obtain ⟨R, hR⟩ := exists_nat_ge (max M ((6 * c + 2) / γ))
  have hRM : M ≤ (R : ℝ) := (le_max_left _ _).trans hR
  have hRγ : 6 * c + 2 ≤ R * γ := (div_le_iff₀ hγ).mp ((le_max_right _ _).trans hR)
  have hp' : 2 ≤ 2 * p := by linarith
  have hR' : 0 < (R : ℝ) + 2 := by positivity
  obtain ⟨C₁, P₁, hC₁, hP₁, hclose₁⟩ := hclose c hcc₁ ρ hρ (2 * p) (R + 2) hp' hR'
  obtain ⟨C₂, P₂, hC₂, hP₂, hclose₂⟩ :=
    hclose (c / 4) hcc₁' ρ hρ (2 * p) (R + 2) hp' hR'
  obtain ⟨T, P₃, hT, hP₃, hproj⟩ := hproj c hcc₂ ρ hρ (2 * p) 1 hp' le_rfl
  let C := max C₁ C₂
  let F' := 4 * (40 + 32 / c) * C
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have hF' : 0 ≤ F' := by dsimp [F']; positivity
  refine ⟨2 * T * F', max (max P₁ P₂) P₃, by positivity,
    hP₃.trans_le (le_max_right _ _), ?_⟩
  intro Pper hPper
  have hPper₁ : P₁ ≤ Pper := (le_max_left _ _).trans ((le_max_left _ _).trans hPper)
  have hPper₂ : P₂ ≤ Pper := (le_max_right _ _).trans ((le_max_left _ _).trans hPper)
  have hPper₃ : P₃ ≤ Pper := (le_max_right _ _).trans hPper
  obtain ⟨B₁, hB₁, hclose₁⟩ := hclose₁ Pper hPper₁
  obtain ⟨B₂, hB₂, hclose₂⟩ := hclose₂ Pper hPper₂
  obtain ⟨B₃, hB₃, hproj⟩ := hproj Pper hPper₃
  obtain ⟨B₄, hB₄, hsmall⟩ := small_epsilon c hc'
  let Bmin := max (max (max B₁ B₂) B₃) (max B₄ (2 * γ * Pper / Real.log L))
  refine ⟨Bmin, hB₁.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))), ?_⟩
  intro β b B Y
  dsimp only
  intro hsetup j hj t w it iw hwindow a
  have hrem : ∀ i ≤ j, IsRemaining n β ((L : ℝ) ^ i) (B i) :=
    fun i hi => (hsetup.strength i (hi.trans hwindow.1)).2.1
  have hanti : ∀ i k, i ≤ k → k ≤ j → B k ≤ B i :=
    fun i k hik hk => SpinPredictionBounds.remaining_anti hn hL'
      (hrem i (hik.trans hk)) (hrem k hk) hik
  have hstrong : ∀ i ≤ j, Bmin ≤ B i := fun i hi => hj.trans (hanti i j hi le_rfl)
  have hBi : ∀ i ≤ j, 1 < B i := fun i hi => hB₄.trans_le
    ((le_max_left B₄ _).trans ((le_max_right _ _).trans (hstrong i hi)))
  have hwin : ∀ i ≤ j, MobRectWindow L (gridTop n L H β) i t w (B i) Pper := by
    intro i hi
    apply window_down hn hL' hrem (hBi j le_rfl).le (hP₃.le.trans hPper₃) _ hwindow i hi
    apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < L by omega)))).mp
    exact (le_max_right B₄ _).trans ((le_max_right _ _).trans hj)
  let data : CellData n L t w ρ c B j :=
    ⟨hL', hρ, hc', fun i hi => ⟨hBi i hi,
      hsmall (B i) ((le_max_left B₄ _).trans ((le_max_right _ _).trans (hstrong i hi)))⟩,
      hanti, fun i hi => ⟨by linarith [(hwin i hi).2.2.2.1], (hwin i hi).2.2.2.2.1⟩⟩
  have hβ : 0 < β := by linarith [hsetup.beta_ge, hsetup.h_large]
  have hB0 := remaining_zero hn (hrem 0 (Nat.zero_le j))
  have hgap : ∀ i k, i ≤ k → k ≤ j → γ * (k - i : ℕ) ≤ B i - B k :=
    fun i k hik hk => (SpinPredictionBounds.remaining_spacing hn hL'
      (hrem i (hik.trans hk)) (hrem k hk) hik (hBi k hk).le).1
  let μ := torusLaw β t w n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β t w
  have hC₁' (i : ℕ) (hi : i ≤ j) (a' : Site t w) :
      eLpNorm (fun q => cellY (L := L) ρ c B i a' q - cellE L i a' q)
        (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * (B i)⁻¹ ^ (R + 2)) := by
    have hh := hclose₁ β b B Y hsetup i
      ((le_max_left B₁ B₂).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        (hstrong i hi)))) t w (hwin i hi) a'
    rw [show -(↑R + 2 : ℝ) = -((R + 2 : ℕ) : ℝ) by push_cast; ring,
      inv_pow_rpow (by linarith [hBi i hi])] at hh
    unfold cellE cellY
    simp_rw [lifted_dir a' _ (data.width i hi).1 (data.width i hi).2]
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left C₁ C₂) (by have := hBi i hi; positivity)))
  have hC₂' (i : ℕ) (hi : i ≤ j) (a' : Site t w) :
      eLpNorm (fun q => cellY (L := L) ρ (c / 4) B i a' q - cellE L i a' q)
        (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * (B i)⁻¹ ^ (R + 2)) := by
    have hh := hclose₂ β b B Y hsetup i
      ((le_max_right B₁ B₂).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        (hstrong i hi)))) t w (hwin i hi) a'
    rw [show -(↑R + 2 : ℝ) = -((R + 2 : ℕ) : ℝ) by push_cast; ring,
      inv_pow_rpow (by linarith [hBi i hi])] at hh
    unfold cellE cellY
    simp_rw [lifted_dir a' _ (data.width i hi).1 (data.width i hi).2]
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right C₁ C₂) (by have := hBi i hi; positivity)))
  have hProd (i : ℕ) (hi : i ≤ j) (a' : Site t w) :
      spatialNorm μ (2 * p) (cellP (L := L) ρ c B i a') ≤ ENNReal.ofReal T := by
    have hh := hproj β b B Y hsetup i
      ((le_max_right (max B₁ B₂) B₃).trans ((le_max_left _ _).trans (hstrong i hi)))
      t w (hwin i hi) a'
    exact hh.1
  have hDelta (i : ℕ) (hi : i ≤ j) (hi0 : i ≠ 0) (a' : Site t w) :=
    cellDelta_power data hi hi0 a' (by linarith : 1 ≤ 2 * p) C hC R hC₁' hC₂'
  have he := cellErr_power data hβ hB0 (by linarith : 1 ≤ p) hγ R hRγ hgap
    T F' hT hF' hProd hDelta j le_rfl a
  refine he.trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← inv_pow_rpow (by linarith [hBi j le_rfl])]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hBi j le_rfl).le
    (by linarith)) (by positivity)

end SigmaModel


