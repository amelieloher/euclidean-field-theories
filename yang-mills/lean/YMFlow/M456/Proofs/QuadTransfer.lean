module

public import YMFlow.M456.Statements.Restrict
public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Laws
public import YMFlow.M456.Proofs.QuadTransfer.Level
public import YMFlow.M456.Proofs.QuadTransfer.Side

/-!
# Lemma 13.5 (l.quadtransfer)

`Φ_R = ½⟨c, 𝔪_R c⟩` with `c_x = Σ_s ε_s pr(U^♮(p_s))·u_a` the signed sums of the plaquette variables in the tree gauge.
The residual of `F̃ = ½|pr U^♮(p₀)|²` is computed at a level in `core` and that of `F` in `level`; here the constants are
chosen, the exponent `ς = 319` first.
-/

public section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

/-- **Lemma 13.5 (l.quadtransfer).** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M456.QuadApprox.Stmt N ε K) → (_root_.YMFlow.M456.MovingMoments.Stmt N ε K) → (_root_.YMFlow.M456.Sixth.Stmt N ε K) → (_root_.YMFlow.M456.RootComparisons.Stmt N ε K) → (_root_.YMFlow.M456.GaussianEnergy.Stmt N ε K) → (_root_.YMFlow.M2.FVariance.Stmt N ε K) → (_root_.YMFlow.M2.HSForm.Stmt N) → (_root_.YMFlow.M2.HSSquare.Stmt N) → (_root_.YMFlow.M2.Composed.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.GradInv.Stmt N) → (_root_.YMFlow.Hinv.Stmt N ε K) → _root_.YMFlow.M456.QuadTransfer.Stmt N ε K := by
  intro N ε K hQA hMM hSix hRC hGE _ hHS hSq hCo hKm hSU _ hHi
  obtain ⟨Cq, hQA⟩ := hQA
  obtain ⟨-, -, c, ν, CK, -, -, hν, hCK, hbody, -⟩ := hKm
  obtain ⟨Cρ, hCρ, hρ⟩ := rho_taylor hSU K.two_le_N
  obtain ⟨Cs, hCs, hside⟩ := exists_side K
  refine ⟨319, by norm_num, fun θ hθ Cx hCx => ?_⟩
  obtain ⟨Cm, hCm, hMM⟩ := hMM θ hθ Cx hCx
  obtain ⟨C6, hC6, hSix'⟩ := hSix.2 θ hθ Cx hCx
  obtain ⟨Cr, hCr, hRC⟩ := hRC θ hθ Cx hCx
  have pb : PB 1 fun R => Cr * (1 + (R : ℝ)) := ⟨Cr, hCr.le, fun R => ⟨by positivity, by rw [pow_one]⟩⟩
  have pM : PB 2 fun R => |Cq| * (R : ℝ) ^ 2 := ⟨|Cq|, abs_nonneg _, fun R => ⟨by positivity,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (abs_nonneg _)⟩⟩
  obtain ⟨T, hT0, hT⟩ := pb_eCore (N := N) pM hCK.le hC6.le hCm.le pb pb
  have hCq := abs_nonneg Cq
  have hp6 : 0 ≤ Cρ ^ 2 * C6 ^ 6 := by positivity
  refine ⟨2 * |Cq| + 2 * T + 2 * (Cρ ^ 2 * C6 ^ 6) + Cs + Cm, by linarith, fun βss δ j βbar hX β hβ M hM Fl hF m hmM => ?_⟩
  obtain ⟨hm, hBd⟩ := hSix' βss δ j βbar hX β hβ M hM Fl hF m hmM
  obtain ⟨_, hmom⟩ := hMM βss δ j βbar hX β hβ M hM Fl hF m hmM
  obtain ⟨_, hroot⟩ := hRC βss δ j βbar hX β hβ M hM Fl hF m hmM
  refine ⟨hm, fun hC R hR hRα => ?_⟩
  have hL := hside Fl m hm (by linarith) R hRα
  have hα : 1 ≤ Fl.βs m := by linarith
  have hR1 : 1 ≤ R := by omega
  have hL4 : 4 * R < ((Fl.side m : ℕ+) : ℕ) := by omega
  obtain ⟨mR, hms, hmS, hmc, hmh, -, hres⟩ := hQA m R hR
  obtain ⟨Ω₀, iΩ, P, A, hP, hA⟩ := hGE.1 m
  obtain ⟨-, -, hσ, hG⟩ := hGE.2 m Ω₀ iΩ P A hP hA
  have hmm := (hmom (by linarith) 0 Ω₀ iΩ P A hP hA).1
  obtain ⟨-, hRD, hRM⟩ := hroot 0 R hR1 hL
  have hcg : ∀ V, Fl.cgm m hm V = HS.vHess (Fl.energyAt m hm) V := fun V => funext (hCo.2.1 Fl m hm V)
  simp only [hcg] at hRM
  have hmM := abs_entry_le_hs hmS (by positivity : (0 : ℝ) ≤ |Cq| * (R : ℝ) ^ 2) (hmh.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cq) (by positivity))))
  have hKk : ∀ e e', |Kseq K.params m e e'| ≤ CK := fun e e' =>
    ((hbody m 0).1.2.2.1 e e').trans (mul_le_of_le_one_right hCK.le (Real.exp_le_one_iff.2 (by
      have : 0 ≤ 3 * ν * (ldist e e' : ℝ) := by positivity
      linarith)))
  obtain ⟨g, hg, h⟩ := level hHS.2.2.2.2.2.1 hSq hSix.1 Fl m hm (hHi.2 Fl m hm).2.2.1 hR1 hL4 hα hCK.le
    (by positivity) hC6.le (by positivity) hCm.le hCρ.le hρ (pairMom_of hR1 hL4 hRα hmm)
    (fourMom_of hR1 hL4 hRα (plaqWithin_p0 hR1) hmm) hBd hRD hRM hKk hms hmS hmc hmM hσ hG (hres Ω₀ iΩ P A hP hA).2
  have hL2 : 2 * R < ((Fl.side m : ℕ+) : ℕ) := by omega
  refine ⟨Phi (Fl.side m) R mR, dependsOn_Phi hL2 mR, isCk_of_isSmooth (isSmooth_Phi hL2 mR) _,
    gaugeInv_Phi hSix.1 hR1 hL4 hmc, g, hg, ?_⟩
  have hs : 0 ≤ Fl.βs m ^ (-theta0) := Real.rpow_nonneg (by linarith) _
  have e319 : (1 + (R : ℝ)) ^ (319 : ℝ) = (1 + (R : ℝ)) ^ 319 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e319]
  exact assemble_arith h le_rfl (mul_le_mul_of_nonneg_left (hT R).2 hs) (mul_le_mul_of_nonneg_right (le_abs_self Cq)
    (by positivity)) le_rfl hs (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R])) hp6
    (by linarith [le_abs_self Cq]) (by linarith)

end YMFlow.M456.Proofs.QuadTransfer
