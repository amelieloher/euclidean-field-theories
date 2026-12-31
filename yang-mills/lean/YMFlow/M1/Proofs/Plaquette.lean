module

public import YMFlow.M1.Proofs.Plaquette.Leading
public import YMFlow.M1.Proofs.Plaquette.Gamma
public import YMFlow.M1.Proofs.Plaquette.Hyp
public import YMFlow.M1.Statements.Basics
public import YMFlow.Defs.Group
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
import YMFlow.Lib.Gaussian.PJ1
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart09

/-!
# Statement 8.9 (s:plaquette, note:1951-1970)

The covariance: Statement 8.8 applied to `F_0`, `F_R` (`k = 2`) and `F_0 F_R` (`k = 4`) on the eight links
`X` of the two plaquettes; the leading terms are `g_j = (N²-1) c(p_j,p_j)/2` and
`g_4 = ((N²-1)² c(p_0,p_0) c(p_R,p_R) + 2(N²-1) c(p_0,p_R)²)/4` (helper `Leading`), so that
`g_4 - g_0 g_R = (N²-1)/2 γ_M(R)²`; the errors combine since `β_M ≥ εβ ≥ 1` and the `g_j` are bounded
uniformly in `M` (`qform_le`). The last claim is `partGamma` (helper `Gamma`).
-/

public section

noncomputable section

namespace YMFlow.M1.Plaquette

open YMFlow MeasureTheory

/-- The combination of the three errors. -/
theorem combine {x0 xR x4 g0 gR g4 C0 C1 C4 G δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : |x0 - g0| ≤ C0 * δ) (hR : |xR - gR| ≤ C1 * δ) (h4 : |x4 - g4| ≤ C4 * δ)
    (hg0 : |g0| ≤ G) (hgR : |gR| ≤ G) :
    |x4 - x0 * xR - (g4 - g0 * gR)| ≤ (C4 + C0 * (G + C1) + G * C1) * δ := by
  have hC0 : 0 ≤ C0 := by
    by_contra h
    have h' := lt_of_not_ge h
    nlinarith [abs_nonneg (x0 - g0)]
  have hC1 : 0 ≤ C1 := by
    by_contra h
    have h' := lt_of_not_ge h
    nlinarith [abs_nonneg (xR - gR)]
  have hG : 0 ≤ G := (abs_nonneg _).trans hg0
  have hxR : |xR| ≤ G + C1 := by
    have : |xR| ≤ |gR| + |xR - gR| := by
      have := abs_add_le gR (xR - gR)
      rwa [add_sub_cancel] at this
    nlinarith
  have e : x4 - x0 * xR - (g4 - g0 * gR) = (x4 - g4) - ((x0 - g0) * xR + g0 * (xR - gR)) := by ring
  rw [e]
  have t1 : |(x0 - g0) * xR| ≤ C0 * δ * (G + C1) := by
    rw [abs_mul]
    exact mul_le_mul h0 hxR (abs_nonneg _) (by positivity)
  have t2 : |g0 * (xR - gR)| ≤ G * (C1 * δ) := by
    rw [abs_mul]
    exact mul_le_mul hg0 hR (abs_nonneg _) hG
  calc |(x4 - g4) - ((x0 - g0) * xR + g0 * (xR - gR))|
      ≤ |x4 - g4| + (|(x0 - g0) * xR| + |g0 * (xR - gR)|) :=
        (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C4 * δ + (C0 * δ * (G + C1) + G * (C1 * δ)) := by gcongr
    _ = (C4 + C0 * (G + C1) + G * C1) * δ := by ring

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem card_lieIdx (hN : N ≠ 0) : (Fintype.card (LieIdx N) : ℝ) = (N : ℝ) ^ 2 - 1 := by
  rw [Fintype.card_fin, Lib.SUChart.finrank_lie]
  have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hN)
  push_cast [Nat.cast_sub h1]
  ring

theorem partCov (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) (hL : _root_.YMFlow.Legendre.Stmt)
    (hK : _root_.YMFlow.Km.Stmt N ε K) (hLap : _root_.YMFlow.Facts.LaplacianStmt)
    (hLoc : _root_.YMFlow.LocalFn.Stmt N ε K) : _root_.YMFlow.Plaquette.PartCov N ε K := by
  intro cstar hcs βbar1 hlev R _hR
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  set p0 := plaqJ 0 with hp0def
  set pR := plaqJ R with hpRdef
  set X : Finset (Link ℤ) := Finset.univ.image p0.links ∪ Finset.univ.image pR.links with hX
  have hp0 : ∀ s, p0.links s ∈ X := fun s =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hpR : ∀ s, pR.links s ∈ X := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  obtain ⟨b0, C0, h0⟩ := hLoc cstar hcs βbar1 hlev (wilsonCoverTerm p0) X 2 (Or.inl rfl)
    (Lib.Gaussian.dependsOn_wil _ X hp0) (Lib.Gaussian.isCk_wil _ X) (Lib.OneStep.gauge_wilsonCoverTerm _) (wil_one hN _)
    (fun j hj1 hj2 => by
      obtain rfl : j = 1 := by omega
      exact derivForm_wil_one hN _ X)
  obtain ⟨bR, C1, h1⟩ := hLoc cstar hcs βbar1 hlev (wilsonCoverTerm pR) X 2 (Or.inl rfl)
    (Lib.Gaussian.dependsOn_wil _ X hpR) (Lib.Gaussian.isCk_wil _ X) (Lib.OneStep.gauge_wilsonCoverTerm _) (wil_one hN _)
    (fun j hj1 hj2 => by
      obtain rfl : j = 1 := by omega
      exact derivForm_wil_one hN _ X)
  obtain ⟨b4, C4, h4⟩ := hLoc cstar hcs βbar1 hlev
    (fun U => wilsonCoverTerm p0 U * wilsonCoverTerm pR U) X 4 (Or.inr rfl)
    (dependsOn_mul _ _ X hp0 hpR) (isCk_mul _ _ X) (gauge_mul _ _)
    (by simp only [wil_one hN, mul_zero])
    (fun j _ hj2 => derivForm_mul_low hN _ _ X j hj2)
  obtain ⟨Cq, hCq, hgood⟩ := Lib.SUChart.goodSym_transInv hL hK hLap
  set B : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹) *
    (∑ s : Fin 4, |plaqSign s|) ^ 2 with hB
  set d : ℝ := (Fintype.card (LieIdx N) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨max (max b0 bR) (max b4 (max βbar1 (1 / ε))),
    C4 + C0 * (d * B / 2 + C1) + d * B / 2 * C1, ?_⟩
  intro β hβ L hLdiv F hF hMdef
  set M := K.levelM β with hMd
  have hβ0 : b0 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : bR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ4 : b4 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ1 : βbar1 ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hβ
  have hβε : 1 / ε ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hβ
  have hεM : ε * β ≤ F.βs M :=
    (((hlev.2 β hβ1).2.2.2.2.2.2.2 L hLdiv F hF).2.1 M (Nat.le_add_right _ _)).1
  have hbM : 1 ≤ F.βs M := by
    have hε := K.ε_pos
    have : 1 ≤ ε * β := by
      rw [div_le_iff₀ hε] at hβε
      linarith
    linarith
  set δ := F.βs M ^ (-(1 / 3 : ℝ)) with hδd
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbM (by norm_num)
  have e0 := h0 β hβ0 L hLdiv F hF hMdef
  have e1 := h1 β hβR L hLdiv F hF hMdef
  have e4 := h4 β hβ4 L hLdiv F hF hMdef
  simp only [show (2 : ℕ) / 2 = 1 from rfl, show (4 : ℕ) / 2 = 2 from rfl, pow_one] at e0 e1 e4
  have hS := covX_psd (N := N) (hgood M) X
  have hG := fun l es => covMat_psd (N := N) (hgood M) l es
  have g0 : gaussLeading K.params M 2 (wilsonCoverTerm (N := N) p0) X = d * curlCov (covKernel (Kseq K.params M).transInv) p0 p0 / 2 := by
    unfold gaussLeading
    rw [Lib.Gaussian.formGauss_two hM hS hG p0 hp0, ← hd]
    norm_num [Nat.factorial]
  have g1 : gaussLeading K.params M 2 (wilsonCoverTerm (N := N) pR) X = d * curlCov (covKernel (Kseq K.params M).transInv) pR pR / 2 := by
    unfold gaussLeading
    rw [Lib.Gaussian.formGauss_two hM hS hG pR hpR, ← hd]
    norm_num [Nat.factorial]
  have g4 : gaussLeading K.params M 4 (fun U => wilsonCoverTerm (N := N) p0 U * wilsonCoverTerm pR U) X =
      6 * (d ^ 2 * curlCov (covKernel (Kseq K.params M).transInv) p0 p0 * curlCov (covKernel (Kseq K.params M).transInv) pR pR + 2 * d * curlCov (covKernel (Kseq K.params M).transInv) p0 pR ^ 2) / 24 := by
    unfold gaussLeading
    rw [formGauss_four hN hM hS hG p0 pR hp0 hpR, ← hd]
    norm_num [Nat.factorial]
  have hc : ∀ p : Plaq ℤ, 0 ≤ curlCov (covKernel (Kseq K.params M).transInv) p p ∧ curlCov (covKernel (Kseq K.params M).transInv) p p ≤ B := fun p =>
    ⟨Lib.SUChart.qform_nonneg (hgood M) p.links plaqSign, Lib.SUChart.qform_le (hgood M) hCq.le hLap.2.2.1 p.links plaqSign⟩
  have hb0 : |d * curlCov (covKernel (Kseq K.params M).transInv) p0 p0 / 2| ≤ d * B / 2 := by
    rw [abs_of_nonneg (by have := (hc p0).1; positivity)]
    have := (hc p0).2
    gcongr
  have hbR : |d * curlCov (covKernel (Kseq K.params M).transInv) pR pR / 2| ≤ d * B / 2 := by
    rw [abs_of_nonneg (by have := (hc pR).1; positivity)]
    have := (hc pR).2
    gcongr
  rw [g0] at e0
  rw [g1] at e1
  rw [g4] at e4
  have key := combine hδ hδ1 e0 e1 e4 hb0 hbR
  have hγ : gammaM K.params M R = curlCov (covKernel (Kseq K.params M).transInv) p0 pR := rfl
  have hdN : ((N : ℝ) ^ 2 - 1) = d := (card_lieIdx hN).symm
  show |F.βs M ^ 2 * covM F M hMdef (wilsonCoverTerm p0) (wilsonCoverTerm pR) -
    ((N : ℝ) ^ 2 - 1) / 2 * gammaM K.params M R ^ 2| ≤ _
  rw [hγ, hdN]
  unfold covM
  convert key using 2
  ring

/-- **Statement 8.9** (s:plaquette, note:1951-1970). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
      _root_.YMFlow.Facts.LaplacianStmt) →
    (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
      _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
      _root_.YMFlow.Facts.Gauss.RealizeStmt) →
    (_root_.YMFlow.Mixed.Stmt N) → (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Km.Stmt N ε K) →
    (_root_.YMFlow.LocalFn.Stmt N ε K) → _root_.YMFlow.Plaquette.Stmt N ε K := by
  intro N ε K hF hG _hMix hL hK hLoc
  exact ⟨partCov hG.1 hL hK hF.2.2 hLoc, partGamma hL hK hF.2.2⟩

end YMFlow.M1.Plaquette
