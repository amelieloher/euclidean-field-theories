module

public import SigmaModel.Proofs.FieldLimit.ValueGamma.Estimate
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Window
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Scales
public import SigmaModel.Proofs.FieldLimit.ValueApprox.DirectionPrefix
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Excess.Slope.Bump

/-! FieldValueGamma, the second estimate of l.field.values (L7933,
L7959–L7964). The common direction comparison uses the zero-mass part
of FieldValueAnchor (L7937). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace FieldValueGamma

open scoped Matrix.Norms.Frobenius in
private theorem hs_equiv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {p : ℝ} (hp : 2 ≤ p) (F : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hF : Measurable F) :
    eLpNorm F (ENNReal.ofReal p) μ =
      eLpNorm (fun q => Bg.completionHS (F q)) (ENNReal.ofReal p) μ := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hHS : Measurable (Bg.completionHS : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    unfold Bg.completionHS
    fun_prop
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  let _ : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hFm : AEStronglyMeasurable F μ := hF.aestronglyMeasurable
  have hHSm : AEStronglyMeasurable (fun q => Bg.completionHS (F q)) μ :=
    (hHS.comp hF).aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top hFm,
    eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top hHSm]
  apply eLpNorm'_congr_norm_ae
  filter_upwards [] with q
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Bg.completionHS,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.L2Operator

private theorem gram_scale {L m b K Cg Cm Cd : ℝ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (hmesh : m ≤ L * b ^ (1 / 6 : ℝ))
    (hK : 0 ≤ K) (hg : 0 ≤ Cg) (hm' : 0 ≤ Cm) (hd : 0 ≤ Cd) :
    K * (Cg * mobEpsilon b + 2 * (Cm / Real.sqrt b) + 2 * (Cd * b ^ (-(1 : ℝ)))) ≤
      K * (Cg + 2 * Cm + 2 * Cd) * L ^ 2 / m ^ 2 := by
  have he := (error_scales hL hm hb hmesh).1
  have hε := MobTrialGradientProof.epsilon_bounds hb
  have h1 := MobTrialGradientProof.finer_error_scales hb (le_refl b)
  have h2 : b ^ (-(1 : ℝ)) ≤ mobEpsilon b := by
    rw [Real.rpow_neg_one]
    exact h1.1.trans (by nlinarith [mul_le_mul_of_nonneg_left hε.2.1 hε.1.le])
  have hc : Cm / Real.sqrt b ≤ Cm * mobEpsilon b := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1.2.1 hm'
  calc
    _ ≤ K * (Cg * mobEpsilon b + 2 * (Cm * mobEpsilon b) +
        2 * (Cd * mobEpsilon b)) := by gcongr
    _ = K * (Cg + 2 * Cm + 2 * Cd) * mobEpsilon b := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

private theorem assemble (hGram : MobDirectionGram.Stmt) (hDirection : MobDirectionCloseness.Stmt)
    (hTransfer : FieldTransfer.Stmt) (hAnchor : FieldValueAnchor.Stmt) :
    FieldValueGamma.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lg, hLg, gram⟩ := hGram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld, hLd, dir⟩ := hDirection n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, mean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨La, hLa, anch⟩ := hAnchor n hn
  obtain ⟨_, _, scale⟩ := FieldScale.proof n hn
  let L₀ := max Ls (max Lg (max Ld (max Lm La)))
  refine ⟨L₀, by dsimp [L₀]; omega, ?_⟩
  intro L _ hL hdy a ha
  have hL₄ : 4 ≤ L := by dsimp [L₀] at hL; omega
  have hL₂ : 2 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨K, A, σ, κ, Cfree, O, ε, hA, rules, P₀, hP₀, setup⟩ :=
    setup L (by dsimp [L₀] at hL; omega) hdy
  obtain ⟨D₀, _, setup⟩ := setup P₀ le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D₀ le_rfl
  obtain ⟨Hg, hHg, gram⟩ := gram L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hd, hHd, dir⟩ := dir L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hm, hHm, mean⟩ := mean L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  let H := max Hs (max Hg (max Hd Hm))
  have hH : 2 ≤ H := hHs.trans (le_max_left ..)
  obtain ⟨cg₀, hcg₀, gram⟩ := gram H (by simp [H, le_max_iff])
  obtain ⟨cd₀, hcd₀, dir⟩ := dir H (by simp [H, le_max_iff])
  obtain ⟨βa, ca₀, hβa, hca₀, anch⟩ := anch L (by dsimp [L₀] at hL; omega) hdy a ha
  obtain ⟨βt, Ct, hβt, hCt, transfer⟩ := hTransfer n hn a ha
  let β₀ := max H (max βa βt)
  let c₀ := max cg₀ (max cd₀ ca₀)
  refine ⟨β₀, c₀, by dsimp [β₀]; linarith [le_max_left H (max βa βt)],
    hcg₀.trans_le (le_max_left ..), ?_⟩
  intro c hc ζ h ρ hζ hh hρ p hp
  have hc' : 0 < c := hcg₀.trans_le ((le_max_left ..).trans hc)
  obtain ⟨Cg, Pg, hCg, hPg, gram⟩ :=
    gram c (by dsimp [c₀] at hc; simp only [max_le_iff] at hc; exact hc.1) ρ hρ (4*p) (by linarith)
  obtain ⟨Cd, Pd, hCd, hPd, dir⟩ :=
    dir c (by dsimp [c₀] at hc; simp only [max_le_iff] at hc; exact hc.2.1)
      ρ hρ (4*p) 1 (by linarith) one_pos
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ := mean H (by simp [H, le_max_iff]) (4*p) (by linarith)
  obtain ⟨Ca, Ma, hCa, hMa, anch⟩ :=
    anch c (by dsimp [c₀] at hc; simp only [max_le_iff] at hc; exact hc.2.2) ζ h ρ hζ hh hρ p hp
  let Pper := max 1 (max Pg (max Pd Pm))
  obtain ⟨Bg, hBg, gram⟩ := gram Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bd, hBd, dir⟩ := dir Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bm, hBm, mean⟩ := mean Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bp, hBp, patch⟩ := patch_window hn hL₄ hdy hH ha (le_max_left .. : 1 ≤ Pper)
  obtain ⟨Be, hBe, small⟩ := MobTelescope.small_epsilon c hc'
  let M := max (8 ^ 6) (max H (max Ma (max Bp (max Bg (max Bd (max Bm Be))))))
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 8 ^ 6).trans (le_max_left ..)
  let G := Ct * (Cg + 2 * Cm + 2 * Cd) * (L : ℝ) ^ 2
  let D := 68 * Ca * (L : ℝ) ^ 3
  obtain ⟨C, hC, estimate⟩ := fixed_estimate (L := L) hn ζ h hζ hh G D
    (by dsimp [G]; positivity) (by dsimp [D]; positivity)
  refine ⟨C, M, hC, hM, ?_⟩
  intro β R _ r B range S hS k m e Y f g hf hg hjf hjg
  obtain ⟨hβ₀, hR, hRa, hr, hB, hrem⟩ := range
  have hβH : H ≤ β := (le_max_left ..).trans hβ₀
  have hβ : 0 < β := by linarith only [hβH, hH]
  have hβt' : βt ≤ β := (show βt ≤ β₀ by simp [β₀, le_max_iff]).trans hβ₀
  have hBH : H ≤ B := (show H ≤ M by simp [M, le_max_iff]).trans hB
  obtain ⟨hkN, hmlo, _, b, hb, _, hBb, _, hmesh⟩ := scale L hL₂ H hH β r B hBH hrem
  have hbS : b = S k := isRemaining_unique hn hb (hS k le_rfl)
  subst b
  have hb1 : 1 ≤ S k := (hM.trans hB).trans hBb
  have hbpos : 0 < S k := zero_lt_one.trans_le hb1
  have hm8 : 8 ≤ m := by
    have hB8 : (8 : ℝ) ^ 6 ≤ B := (le_max_left .. : (8 : ℝ) ^ 6 ≤ M).trans hB
    have hr8 : 8 ≤ r := by
      have h := (le_max_left .. : (8 : ℝ) ^ 6 ≤ M).trans hr
      norm_num at h
      linarith
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (8 : ℝ) ^ 6) hB8 (by norm_num : 0 ≤ (1/6:ℝ))
    rw [← Real.rpow_natCast (8 : ℝ) 6, ← Real.rpow_mul (by norm_num : 0 ≤ (8 : ℝ))] at h
    norm_num at h
    exact (le_min hr8 h).trans hmlo
  have hm : 1 ≤ m := by linarith only [hm8]
  obtain ⟨b, Bs, V, hs⟩ := setup H (by simp [H, le_max_iff]) β hβH
  have hprefix (i : ℕ) (hi : i ≤ k) : Bs i = S i :=
    isRemaining_unique hn (hs.strength i (hi.trans hkN)).2.1 (hS i hi)
  have hSi (i : ℕ) (hi : i ≤ k) : B ≤ S i := hBb.trans
    (SpinPredictionBounds.remaining_anti hn hL₂ (hS i hi) (hS k le_rfl) hi)
  obtain ⟨P, hP, hPd, hlo, hhi, hfit, hfitAll, hwin⟩ :=
    patch ((show Bp ≤ M by simp [M, le_max_iff]).trans hB) hrem hR hRa (hS k le_rfl)
  let : NeZero P := ⟨by omega⟩
  have hwin' : MobRectWindow L (gridTop n L H β) k P P (Bs k) Pper := by
    rw [hprefix k le_rfl]
    exact hwin
  have hcut (X : ℝ) (hX : X ≤ M) : X ≤ Bs k := by
    rw [hprefix k le_rfl]
    exact hX.trans (hB.trans hBb)
  have hsmall (i : ℕ) (hi : i ≤ k) : 1 < S i ∧ 3 * c * mobEpsilon (S i) < 1 / 2 := by
    have hE : Be ≤ S i := (show Be ≤ M by simp [M, le_max_iff]).trans (hB.trans (hSi i hi))
    exact ⟨hBe.trans_le hE, small _ hE⟩
  obtain ⟨hy, hyn⟩ := MobDirectionSmooth.proof n L hL₂ ρ hρ c hc' S k hsmall
  have hgm (a : Site P P) := gram β b Bs V hs k (hcut Bg (by simp [M, le_max_iff])) P P hwin' a
  have hdm (a : Site P P) := dir β b Bs V hs k (hcut Bd (by simp [M, le_max_iff])) P P hwin' a
  have hmm (a : Site P P) := (mean β b Bs V hs k (hcut Bm (by simp [M, le_max_iff])) P P hwin' a).2
  simp only [FieldValueProof.mobDirection_prefix ρ c k hprefix, hprefix k le_rfl] at hgm hdm hmm
  have hLocal (o : Site R R) := local_gram_transfer (n := n) (R := R) (P := P)
    (by linarith : 1 ≤ p) hCt.le (show 0 ≤ Cg * mobEpsilon (S k) by unfold mobEpsilon; positivity)
    (show 0 ≤ Cm / Real.sqrt (S k) by positivity) (show 0 ≤ Cd * S k ^ (-(1 : ℝ)) by positivity)
    _ hy (fun q => (hyn q).1) (fun o F hF =>
      transfer β hβt' R P hR hP hRa hPd hlo hhi o (L^k) hfit F p hF (by linarith))
    hgm hmm hdm o
  have hLocal' (o : Site R R) := (hLocal o).trans (ENNReal.ofReal_le_ofReal
    (gram_scale hLr hm hb1 hmesh hCt.le hCg hCm hCd))
  have rangeA : IsFieldRange n a βa Ma β R r B :=
    ⟨(show βa ≤ β₀ by simp [β₀, le_max_iff]).trans hβ₀, hR, hRa,
      (show Ma ≤ M by simp [M, le_max_iff]).trans hr,
      (show Ma ≤ M by simp [M, le_max_iff]).trans hB, hrem⟩
  have hZero := (anch β R r B rangeA S hS).2.2
  have hInner := inner_chord ρ c S k (show 4 ≤ m by linarith) (by linarith : 0 < S k)
    hζ (torusLaw β R R n) (ENNReal.ofReal p)
    (show 0 ≤ Ca * Real.sqrt (Real.log (2*m)) by positivity)
    hZero
  have hChord (z : Lattice) (hz : ∀ i, |(z i : ℝ)| ≤ 3*m^2) :=
    (extend_chord hn β ρ c S k hy.continuous hm8 (ENNReal.ofReal p)
      (ENNReal.one_le_ofReal.mpr (by linarith))
      (show 0 ≤ 2 * (Ca * Real.sqrt (Real.log (2*m))) / Real.sqrt (S k) by positivity)
      hInner z hz).trans (ENNReal.ofReal_le_ofReal (show
        17 * (2 * (Ca * Real.sqrt (Real.log (2*m))) / Real.sqrt (S k)) ≤ D / m^2 from by
      have h := (error_scales hLr hm hb1 hmesh).2
      dsimp [D]
      calc
        _ = (34 * Ca) * (Real.sqrt (Real.log (2*m)) / Real.sqrt (S k)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)))
  obtain ⟨hMeas, hBound⟩ := estimate R β r hβ ρ c S k (by linarith) m hm rfl hfitAll
    (ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr (by linarith)) hy (fun q => (hyn q).1)
    hLocal' hChord f g hf hg hjf hjg
  rw [hs_equiv (torusLaw β R R n) hp _ hMeas]
  exact hBound

end FieldValueGamma

theorem FieldValueGamma.proof_of (hGram : MobDirectionGram.Stmt)
    (hDirection : MobDirectionCloseness.Stmt) (hTransfer : FieldTransfer.Stmt)
    (hAnchor : FieldValueAnchor.Stmt) : FieldValueGamma.Stmt :=
  FieldValueGamma.assemble hGram hDirection hTransfer hAnchor

end SigmaModel
