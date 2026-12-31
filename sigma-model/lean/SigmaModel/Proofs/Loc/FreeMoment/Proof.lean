module

public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Loc.FreeMoment.LocalEstimate
import SigmaModel.Proofs.Loc.ActionDerivative.Action
import SigmaModel.Proofs.Loc.ActionDerivative.Block
import SigmaModel.Proofs.Loc.History.Kernels
import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Obs.Law.BlockKernel
import SigmaModel.Proofs.Obs.Fold.NormalEquations

/-! `LocFreeMoment`, conditional integration by parts and weighted residual moments, L3078–L3089. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace SigmaModel

namespace LocFreeMoment

private theorem testPowerBounds {b B K Ca Cb : ℝ} {E : ℕ}
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hK : 1 ≤ K) (ha : 0 ≤ Ca) (hc : 0 ≤ Cb)
    (hz : 2 + 4 * B ≤ b) (hs : (2 * B) * K * (2 * (Ca + Cb) + 1) ≤ b) :
    let N := max 1 E + 1
    (2 + 4 * B) * b ≤ b ^ N ∧
      (2 * B) * (K * (2 * (Ca * b + Cb * b ^ E) + 1)) ≤ b ^ N := by
  intro N
  have h₁ : b ≤ b ^ max 1 E := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (le_max_left 1 E)
  have h₂ : b ^ E ≤ b ^ max 1 E := pow_le_pow_right₀ hb (le_max_right 1 E)
  have hp : 1 ≤ b ^ max 1 E := hb.trans h₁
  have hb' : 0 ≤ b := by linarith
  have hK' : 0 ≤ K := by linarith
  dsimp only [N]
  rw [pow_succ]
  refine ⟨mul_le_mul (hz.trans h₁) le_rfl hb' (by positivity), ?_⟩
  calc
    _ ≤ (2 * B) * K * (2 * (Ca + Cb) + 1) * b ^ max 1 E := by
      have h : 2 * (Ca * b + Cb * b ^ E) + 1 ≤
          (2 * (Ca + Cb) + 1) * b ^ max 1 E := by
        linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hc,
          show (2 * (Ca + Cb) + 1) * b ^ max 1 E =
            2 * (Ca * b ^ max 1 E) + 2 * (Cb * b ^ max 1 E) + b ^ max 1 E by ring]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h
        (mul_nonneg (by positivity : 0 ≤ 2 * B) hK')
    _ ≤ _ := by
      rw [mul_comm (b ^ max 1 E) b]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

private theorem proofAux (hScore : LocChordScore.Stmt) (hCov : Covariance.Stmt) :
    LocFreeMoment.Stmt := by
  classical
  obtain ⟨D, hD, hScore⟩ := hScore
  refine ⟨D, hD, ?_⟩
  intro n hn φ Areg F L _ hL hDy K CL σ κ C hreg hform hκ hfree
  obtain ⟨Es, hscore⟩ := hScore n hn φ Areg F L hL hDy K CL σ κ C hreg hform hκ hfree
  obtain ⟨B, hB, hRows⟩ := uniformKernelRows hCov Areg F (ordinaryGrid φ L) hreg.1
  obtain ⟨K₁, hK₁, hChart⟩ := exists_chartBounds
  have hQ : 1 ≤ 4 + 2 * stiffGamma n L := by
    unfold stiffGamma
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hh := div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL'))
      (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  obtain ⟨Ca, hCa, hAct⟩ := LocActionDerivative.proof n hn Areg
    (4 + 2 * stiffGamma n L) hQ 1 (by norm_num)
  obtain ⟨E, Cb, hCb, hBlk⟩ := LocBlockDerivative.proof n hn Areg 1 (by norm_num)
  intro P Dlog Cstrength hP hCstrength
  obtain ⟨cs, Ks, bs, hcs, hKs, hbs, hscore⟩ := hscore P Dlog Cstrength hP hCstrength
  let N := max 1 E + 1
  let A₀ := 4 * (1 + Real.sqrt ((2 * B) * K₁))
  let A₁ := 4 * Real.sqrt Ks
  let Kc := max 1 (max A₀ A₁)
  have hKspos : 0 < Ks := zero_lt_one.trans_le hKs
  have hEv : ∀ᶠ b : ℝ in atTop,
      max 2 bs ≤ b ∧
      1 ≤ Real.log b ∧ 8 * (N : ℝ) / cs ≤ Real.log b ∧
      Ks * Real.log b ^ Es ≤ 1 * b ∧ Ks ^ 2 * Real.log b ^ 60 ≤ (1 / 4) * b ∧
      2 + 4 * B ≤ b ∧ (2 * B) * K₁ * (2 * (Ca + Cb) + 1) ≤ b := by
    filter_upwards [eventually_ge_atTop (max 2 bs),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (8 * (N : ℝ) / cs),
      smallLogPower Es hKspos (by norm_num : (0 : ℝ) < 1),
      smallLogPower 60 (pow_pos hKspos 2) (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop (2 + 4 * B),
      eventually_ge_atTop ((2 * B) * K₁ * (2 * (Ca + Cb) + 1))]
      with b h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hEv
  refine ⟨cs / 4, Kc, max 2 b₀, by positivity, le_max_left _ _, by
    exact (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro H hH s β b Bseq Y J t w _ _ hsc X hAdm hAvail i hSides hbi μ x y hy pole s₀
    d hd hdt W hW hW₂ hW₀ p hp hp₂ hpmax Z
  obtain ⟨hb₁, hlog, hlog', hsmall, hchart, hz, hsb⟩ :=
    hb₀ (b i) ((le_max_right _ _).trans hbi)
  obtain ⟨_, hb, hratio⟩ := chordStrengthBounds hn hL hsc hH hAdm.le
  have hgrid (k : ℕ) : (K.grid k).IsRegular Areg := by rw [hreg.2.1]; exact hreg.1
  have hregular (k : ℕ) (hk : k < J) : (K.grid k).IsRegular Areg ∧ 0 < b k :=
    ⟨hgrid k, zero_lt_one.trans_le (hb k hk.le)⟩
  have hMarg := LocHistoryMarginals.proof n hn K.grid Areg b β J X hAdm.compatible hregular
  let : IsProbabilityMeasure μ := hMarg.1
  have hcont (k : ℕ) (hk : k ≤ J) : Continuous (X.locDensity (n := n) K.grid b β k) :=
    (hMarg.2 ⟨k, Nat.lt_succ_of_le hk⟩).1
  have hpos (k : ℕ) (hk : k ≤ J) :
      ∀ q, 0 < X.locDensity (n := n) K.grid b β k q :=
    (hMarg.2 ⟨k, Nat.lt_succ_of_le hk⟩).2.1
  have hKern := (LocHistoryKernels.proof n hn K.grid Areg b β J X hAdm.compatible hregular i).2
  have hAct' (j : X.Grp i) (R : Amb n →L[ℝ] Amb n) (hR : Bg.SpinSkew R)
      (hR₁ : ‖R‖ ≤ 1) (q : Config (X.Grp i) n) :
      |locWordDeriv [(j, R)] (X.locAction K.grid b β i) q| ≤ Ca * b i := by
    have hunit : LocWord.IsUnit [(j, R)] := by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact ⟨hR, hR₁⟩
    have h := hAct K.grid X b β J hAdm.compatible hsc.2.2.1 hb
      (fun k hk => ⟨hgrid k, (hratio k hk).1⟩) i.val i.isLt.le [(j, R)] rfl hunit
    simpa only [pow_one] using (h.2 q).2
  have hBlk' (j : (K.grid i.val).block) (R : Amb n →L[ℝ] Amb n) (hR : Bg.SpinSkew R)
      (hR₁ : ‖R‖ ≤ 1) (q : Config ((K.grid i.val).block ⊕ Unit) n) :
      |locWordDeriv [(.inl j, R)] (fun p => Real.log (ambientBlock (K.grid i) (b i)
        (Bg.ambientConfig p))) q| ≤ Cb * b i ^ E := by
    have hunit : LocWord.IsUnit (G := (K.grid i.val).block ⊕ Unit) [(.inl j, R)] := by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact ⟨hR, hR₁⟩
    exact hBlk (K.grid i) (b i) (hgrid i) (hb i i.isLt.le) [(.inl j, R)] rfl hunit q
  have hgi : K.grid i = ordinaryGrid φ L := congrFun hreg.2.1 i.val
  obtain ⟨hSym, hRowsC, hRowsP⟩ := hRows (κ i) (C i) (hform i)
    (by rw [← hgi]; exact hfree.cov i)
  have hT := hAdm.compatible i i.isLt
  have hInv (γ : Lattice) (hγ : (X.per i.val).proj γ = 0) (a b : Lattice) :
      C i (a + γ) (b + γ) = C i a b := by
    obtain ⟨z, _, rfl⟩ := (hT γ).mp hγ
    exact ObsFold.cov_translate (hgrid i) (hform i) (hfree.cov i) z a b
  have hCrows := truncatedCovRow_sum (X := X) (C i) i x y (s₀ ^ 14) hB hRowsC hSym hInv
  obtain ⟨good, hg, hδ, hchartGood⟩ :=
    hscore H hH s β b Bseq Y J t w hsc hAdm hAvail i hSides
      ((le_max_right _ _).trans hb₁) x y hy
  have hbpos : 0 < b i := (hregular i i.isLt).2
  have hGood (q : X.LocHistory J n) (hq : q ∈ good) (j : X.Grp i)
      (hj : ((X.per i.val).graphDist x j : ℝ) ≤ s₀ ^ 14) :
      3 / 4 < inner ℝ (pole q : Amb n) (q i.castSucc j : Amb n) := by
    obtain ⟨hξ, hZ⟩ := (hchartGood q hq).1 j (by linarith [pow_nonneg (show 0 ≤ s₀ by linarith) 14])
    apply chartPole_lower (pole q) (q i.castSucc j) hξ hbpos hZ
    rw [mul_pow, ← pow_mul]
    norm_num only
    linarith only [hchart]
  have hScoreGood (q : X.LocHistory J n) (hq : q ∈ good) :
      |locConditionalScore K.grid b β i.val (pole q)
        (locScoreDirection (C i) i x y (s₀ ^ 14) (d (pole q))) (q i.castSucc) (q i.succ) -
          Z q| ≤ 1 := by
    have h := (hchartGood q hq).2 (d (pole q)) (hdt _).1 (hdt _).2
    refine h.trans ?_
    have hs : Ks * (b i)⁻¹ * s₀ ^ Es = (Ks * s₀ ^ Es) / b i := by ring
    rw [hs, div_le_iff₀ hbpos]
    exact hsmall
  have hpw := testPowerBounds (E := E) (hb i i.isLt.le) hB hK₁ hCa.le hCb.le hz hsb
  have hM : 1 ≤ b i ^ N := one_le_pow₀ (hb i i.isLt.le)
  have hLocal := localEstimate (X := X) (g := K.grid) (b := b) (β := β)
    (Areg := Areg) BlockKernel.proof hn i hregular hT hcont hpos μ hKern (C i) x y
    (s₀ ^ 14) p hp hp₂ d hd hdt W hW hW₂ hW₀ good hg E Ca Cb B K₁ (b i ^ N)
    hCa.le hCb.le hB hK₁ hM (hb i i.isLt.le) (hratio i i.isLt).2 hpw.1 hpw.2
    hCrows (by rw [hgi]; exact hRowsP) hChart hAct' hBlk' hGood hScoreGood
  have herr := exceptionalRootBound hcs hKs (N := N) (p := p) (by omega)
    hlog hlog' hbpos hpmax hM le_rfl hδ
  refine hLocal.trans (add_le_add ?_ (mul_le_mul' (herr.trans ?_) le_rfl))
  · apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right ((le_max_left A₀ A₁).trans (le_max_right 1 _))
      (Real.sqrt_nonneg _)
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right ((le_max_right A₀ A₁).trans (le_max_right 1 _))
      (Real.exp_pos _).le

end LocFreeMoment

theorem LocFreeMoment.proof_of (hScore : LocChordScore.Stmt) (hCov : Covariance.Stmt) :
    LocFreeMoment.Stmt :=
  LocFreeMoment.proofAux hScore hCov

end SigmaModel
