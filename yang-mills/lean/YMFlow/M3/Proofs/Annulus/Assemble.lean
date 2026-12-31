module

public import YMFlow.M3.Proofs.Annulus.Integ
public import YMFlow.Lib.Ward.PH1

/-!
# l.annulus, helper: the assembly (steps 0-1)

l.reduction gives the derivative `D` and `|D R - red R| ≤ C₁R⁻¹`; with the estimate `|red R - ∫𝔄_R| ≤ C R⁻¹(log R)³`
for one unit vector (`Core`) and the uniqueness of the unit vector of the families (`Uniq`), the statement follows
with one constant for all `X` (B:6, R20).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The right side of (e.reduction) (B:834), as in l.reduction (Slope.lean:73-81). -/
def redF {q : ℕ} (Fd : M2.PertFlow K q) (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N) (R : ℝ) : ℝ :=
  let W0 := (Fd.Winf 0).toLocalTerms
  let chiG := fun R => (GdotKer X).cutoff linkSites linkSites (chiR χ R)
  let chiN := fun R => (NdotKer X).cutoff ptSites linkSites (chiR χ R)
  functionalPsi W0 X (fun x => -2 * chiBr χ R 1 x) (G R) (M3.nOf X (S R)) 2 +
    functionalPsiVar W0 X (chiR χ R) (G R) (M3.nOf X (S R)) (GdotKer X) (NdotKer X) 2 -
    functionalPsiVar W0 X (fun _ => 1) (G R) (M3.nOf X (S R)) (chiG R) (chiN R) 2 +
    functionalPsiVar W0 X (fun _ => 1) (G R) (M3.nOf X (S R)) (GchiKer χ X R) (NchiKer W0 χ X R) 2

/-- The uniqueness of the unit vector of the families (`YMFlow.Lib.Ward.adMat_eq_of_fund`, from l.reduction). -/
def Uniq (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (Fd : M2.PertFlow K q) (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ))
    (X X' : Lie N), IsFundSol (Fd.Winf 0).toLocalTerms X G S → IsFundSol (Fd.Winf 0).toLocalTerms X' G S → X = X'

theorem uniq : Uniq N ε K := fun _ _ _ _ _ _ h h' => YMFlow.Lib.Ward.adMat_eq_of_fund h h'

/-- The estimate for one unit vector (steps 3-8; the integrability of step 2 is
`integrable_Aint`), given the absolute convergence of the sums of (e.reduction) (first clause of l.reduction). -/
def Core (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ →
    ∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N), ‖X‖ = 1 →
    IsFundSol (Fd.Winf 0).toLocalTerms X G S →
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      ((oneLatticePhi (Fd.Winf 0).toLocalTerms X).PsiAbsConv (fun x => -2 * chiBr χ R 1 x) (G R).labFF
          (M3.nOf X (S R)).labGF ∧
        (oneLatticePhi (Fd.Winf 0).toLocalTerms X).PsiVarAbsConv (chiR χ R) (G R).labFF (M3.nOf X (S R)).labGF
          (GdotKer X).labFF (M3.NdotKer X).labGF ∧
        (oneLatticePhi (Fd.Winf 0).toLocalTerms X).PsiVarAbsConv (fun _ => 1) (G R).labFF (M3.nOf X (S R)).labGF
          ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF
          ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF ∧
        (oneLatticePhi (Fd.Winf 0).toLocalTerms X).PsiVarAbsConv (fun _ => 1) (G R).labFF (M3.nOf X (S R)).labGF
          (GchiKer χ X R).labFF (NchiKer (Fd.Winf 0).toLocalTerms χ X R).labGF) →
      |redF Fd χ G S X R - ∫ x, Aint χ X R x| ≤ C * R⁻¹ * Real.log R ^ 3

private lemma rpow_le_log {R c : ℝ} (hR : 2 ≤ R) :
    c * R ^ (-((1 : ℕ) : ℝ)) ≤ |c| / Real.log 2 ^ 3 * R⁻¹ * Real.log R ^ 3 := by
  have hR0 : 0 < R := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have h1 : R ^ (-((1 : ℕ) : ℝ)) = R⁻¹ := by simp [Real.rpow_neg_one]
  rw [h1]
  have hp : 1 ≤ Real.log R ^ 3 / Real.log 2 ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ l2.le lR 3
  calc c * R⁻¹ ≤ |c| * R⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * R⁻¹ * (Real.log R ^ 3 / Real.log 2 ^ 3) :=
        le_mul_of_one_le_right (by positivity) hp
    _ = |c| / Real.log 2 ^ 3 * R⁻¹ * Real.log R ^ 3 := by ring

/-- **The assembly**: l.reduction, the uniqueness of the unit vector and the estimate for one unit vector give
l.annulus. -/
theorem assemble (hR : M3.Reduction.Stmt N ε K) (hU : Uniq N ε K) (hC : Core N ε K) :
    M3.Annulus.Stmt N ε K := by
  intro q hq Fd χ hχ G S
  obtain ⟨Cr, hCr⟩ := hR q hq Fd χ hχ G S
  by_cases hex : ∃ X₀ : Lie N, ‖X₀‖ = 1 ∧ IsFundSol (Fd.Winf 0).toLocalTerms X₀ G S
  · obtain ⟨X₀, h0, h1⟩ := hex
    obtain ⟨C₀, hC₀⟩ := hC q hq Fd χ hχ G S X₀ h0 h1
    refine ⟨|Cr 1| / Real.log 2 ^ 3 + C₀, fun X hX hF => ?_⟩
    obtain rfl := hU q Fd G S X₀ X h1 hF
    refine ⟨fun R hR2 => integrable_Aint hχ (by linarith) X₀, fun H => ?_⟩
    obtain ⟨hcv, hRX⟩ := hCr X₀ hX hF
    obtain ⟨D, hD1, hD2⟩ := hRX 1 H
    refine ⟨D, hD1, fun R hR2 => ?_⟩
    have e1 : |D R - redF Fd χ G S X₀ R| ≤ Cr 1 * R ^ (-((1 : ℕ) : ℝ)) := hD2 R hR2
    have e2 := hC₀ R hR2 (hcv R hR2)
    have e3 := rpow_le_log (c := Cr 1) hR2
    have t := abs_sub_le (D R) (redF Fd χ G S X₀ R) (∫ x, Aint χ X₀ R x)
    have : (|Cr 1| / Real.log 2 ^ 3 + C₀) * R⁻¹ * Real.log R ^ 3 =
        |Cr 1| / Real.log 2 ^ 3 * R⁻¹ * Real.log R ^ 3 + C₀ * R⁻¹ * Real.log R ^ 3 := by ring
    rw [this]
    exact t.trans (add_le_add (e1.trans e3) e2)
  · exact ⟨0, fun X hX hF => absurd ⟨X, hX, hF⟩ hex⟩

end YMFlow.M3.Proofs.Annulus
