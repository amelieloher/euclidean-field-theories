module

public import YMFlow.M1.Proofs.PolyZero.Total
public import YMFlow.M1.Proofs.PolyZero.Final
public import YMFlow.M1.Proofs.PolyZero.One

/-!
# PolyZero, helper: the first claim (`PartPoly`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open Filter

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Statement 6.14, first claim. -/
theorem partPoly (hF : _root_.YMFlow.Fluctuation.Stmt N ε K) (hK : _root_.YMFlow.KForm.Stmt N ε K)
    (hC : _root_.YMFlow.CondLaw.Stmt N ε K) (hJ : _root_.YMFlow.Jensen.Stmt N ε K)
    (hB : _root_.YMFlow.Byparts.Stmt N ε K) (hI : _root_.YMFlow.Interpolation.Stmt N ε K)
    (hFe : _root_.YMFlow.Fe.Stmt N ε K) : _root_.YMFlow.PolyZero.PartPoly N ε K := by
  intro c₁ hL χ₀ hχ D hD ν hν d ε₁ hε
  obtain ⟨Cg, hCg⟩ := fe_apply hFe d
  obtain ⟨C, hC'⟩ := hCg D hD
  obtain ⟨C₁, hC₁, hGJ⟩ := gamma_jmap_sums hF hK
  obtain ⟨A₁, hA₁, hBy⟩ := hB c₁ hL χ₀ hχ D hD (ε₁ / 2) (half_pos hε)
  obtain ⟨A₂, hA₂, hO⟩ := partOne hC hJ c₁ hL χ₀ hχ D hD
  have hev := total_small (Fintype.card (LieIdx N) : ℝ) (max C 0) (max Cg 0) C₁ (cs ν)
    (cs (ν / 2)) ν ε₁ D d (Nat.cast_nonneg _) (le_max_right _ _) (le_max_right _ _) hC₁
    (cs_nonneg _) hν hε hD
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hev
  refine ⟨max (max (max 3 A₁) A₂) (Real.exp (max x₀ (2 * (K.b : ℝ)))), ?_, ?_⟩
  · exact le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
  intro F m hm1 S 𝒴 f hα hadm hdeg hloc
  set A₀ := max (max (max 3 A₁) A₂) (Real.exp (max x₀ (2 * (K.b : ℝ)))) with hA₀
  have hα3 : 3 ≤ F.βs m :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hα))
  have hαA₁ : A₁ ≤ F.βs m :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hα))
  have hαA₂ : A₂ ≤ F.βs m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hα)
  have hαe : Real.exp (max x₀ (2 * (K.b : ℝ))) ≤ F.βs m := le_trans (le_max_right _ _) hα
  have hα0 : 0 < F.βs m := by linarith
  have hx : max x₀ (2 * (K.b : ℝ)) ≤ Real.log (F.βs m) := (Real.le_log_iff_exp_le hα0).2 hαe
  have hxb : 2 * (K.b : ℝ) ≤ Real.log (F.βs m) := le_trans (le_max_right _ _) hx
  have hxx₀ : x₀ ≤ Real.log (F.βs m) := le_trans (le_max_left _ _) hx
  obtain ⟨hRG, hZ⟩ := hC' ν hν c₁ χ₀ F m hm1 S 𝒴 f hadm hdeg hloc
  have hBp : 0 ≤ F.βs m ^ (-(1 / 2 : ℝ) + ε₁ / 2) := Real.rpow_nonneg hα0.le _
  have hq := quant_total hI hL hχ hC.1 S hα3 hxb 𝒴 hadm C d ν hν hRG hBp
    (fun e he hnear g Fb hfun => hBy F m hm1 S hαA₁ e he hnear g Fb hfun) hC₁
    (fun e => (hGJ F m hm1 e).1) (fun e => (hGJ F m hm1 e).2) hZ (hO F m hm1 S hαA₂)
  refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := hx₀ _ hxx₀
  have e1 : F.βs m ^ (-(1 / 2 : ℝ) + ε₁ / 2) =
      Real.exp (Real.log (F.βs m) * (-(1 / 2) + ε₁ / 2)) := Real.rpow_def_of_pos hα0 _
  have e2 : F.βs m ^ (-(1 / 2 : ℝ) + ε₁) =
      Real.exp (Real.log (F.βs m) * (-(1 / 2) + ε₁)) := Real.rpow_def_of_pos hα0 _
  rw [e2, e1]
  exact h1

end YMFlow.M1.PolyZero
