module

public import SigmaModel.Proofs.FieldLimit.ValueApprox.Profiles
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Telescope
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Coefficients
public import SigmaModel.Proofs.FieldLimit.ValueApprox.CellComparison
public import SigmaModel.Proofs.FieldLimit.ValueApprox.WeightedComparison
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Period
public import SigmaModel.Proofs.FieldLimit.ValueApprox.DirectionPrefix
public import SigmaModel.Proofs.FieldLimit.Scale.Scale
public import SigmaModel.Proofs.FieldLimit.Patch.Patch
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Excess.Slope.Bump

/-! # FieldValueApprox (L7932, L7947–L7952)

Combine the level telescope with the period-independent terminal cell comparison.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

namespace FieldValueProof

private theorem endpoint_budget {a b m Ct Cm Cd K : ℝ}
    (hCt : 0 ≤ Ct) (hCm : 0 ≤ Cm) (hCd : 0 ≤ Cd)
    (h1 : a / b ≤ K / m) (h2 : Real.sqrt b / b ≤ K / m)
    (h3 : |a - Real.sqrt b| ≤ K / m) :
    Ct * (a * (Cm / b) + Real.sqrt b * (Cd / b) + |a - Real.sqrt b|) ≤
      Ct * (Cm + Cd + 1) * K / m := by
  have he : a * (Cm / b) + Real.sqrt b * (Cd / b) =
      Cm * (a / b) + Cd * (Real.sqrt b / b) := by ring
  rw [he]
  calc
    _ ≤ Ct * (Cm * (K / m) + Cd * (K / m) + K / m) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hCm)
          (mul_le_mul_of_nonneg_left h2 hCd)) h3) hCt
    _ = _ := by ring

private theorem combine_norms {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (F G Y : Ω → E)
    {A D m J : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hm : 0 < m) (hJ : 0 ≤ J)
    (h₁ : eLpNorm (F - G) p μ ≤ ENNReal.ofReal (A / m * J))
    (h₂ : eLpNorm (G - Y) p μ ≤ ENNReal.ofReal (D / m * J)) :
    eLpNorm (F - Y) p μ ≤ ENNReal.ofReal ((A + D) / m * J) := by
  have he : F - Y = F - G + (G - Y) := by abel
  rw [he]
  calc
    _ ≤ eLpNorm (F - G) p μ + eLpNorm (G - Y) p μ := eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (A / m * J) + ENNReal.ofReal (D / m * J) := add_le_add h₁ h₂
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end FieldValueProof

open FieldValueProof in
theorem FieldValueApprox.proof_of (hSplit : FieldSplit.Stmt)
    (hDirection : MobDirectionCloseness.Stmt) (hTransfer : FieldTransfer.Stmt) :
    FieldValueApprox.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lm, hLm, mean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ld, hLd, dir⟩ := hDirection n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lsp, hLsp, split⟩ := hSplit n hn
  obtain ⟨Q, hQ, scale⟩ := FieldScale.proof n hn
  let L₀ := max Ls (max Lm (max Ld Lsp))
  refine ⟨L₀, by dsimp [L₀]; omega, ?_⟩
  intro L _ hL hdy a ha
  have hL₄ : 4 ≤ L := by dsimp [L₀] at hL; omega
  have hL₂ : 2 ≤ L := by omega
  have hLr : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨K, A, σ, κ, Cfree, O, ε, hA, rules, P₀, hP₀, setup⟩ :=
    setup L (by dsimp [L₀] at hL; omega) hdy
  obtain ⟨D₀, hD₀, setup⟩ := setup P₀ le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D₀ le_rfl
  obtain ⟨Hm, hHm, mean⟩ := mean L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  obtain ⟨Hd, hHd, dir⟩ := dir L (by dsimp [L₀] at hL; omega) hdy
    K A σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  let H := max Hs (max Hm Hd)
  have hH : 2 ≤ H := hHs.trans (le_max_left ..)
  obtain ⟨c₀, hc₀, dir⟩ := dir H (by simp [H, le_max_iff])
  obtain ⟨βt, Ct, hβt, hCt, transfer⟩ := hTransfer n hn a ha
  obtain ⟨βs, hβs, split⟩ := split L (by dsimp [L₀] at hL; omega) hdy a ha
  let β₀ := max H (max βt βs)
  refine ⟨β₀, c₀, by dsimp [β₀]; linarith [le_max_left H (max βt βs)], hc₀, ?_⟩
  intro c hc ζ h ρ hζ hh hρ p hp
  have hc' : 0 < c := hc₀.trans_le hc
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ := mean H (by simp [H, le_max_iff]) (4*p) (by linarith)
  obtain ⟨Cd, Pd, hCd, hPd, dir⟩ := dir c hc ρ hρ (4*p) 1 (by linarith) one_pos
  let Pper := max 1 (max Pm Pd)
  have hPper : 1 ≤ Pper := le_max_left .. 
  obtain ⟨Bm, hBm, mean⟩ := mean Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bd, hBd, dir⟩ := dir Pper (by simp [Pper, le_max_iff])
  obtain ⟨Bpatch, hBpatch, window⟩ :=
    cell_window FieldPatch.proof hn hL₄ hdy hH ha hPper
  obtain ⟨Be, hBe, small⟩ := MobTelescope.small_epsilon c hc'
  obtain ⟨Cs, Ms, hCs, hMs, split⟩ := split 1 one_pos p hp
  obtain ⟨D, hD, profile⟩ := localized_profile ζ h hζ hh
  obtain ⟨Kc, hKc, coeff⟩ := terminal_coefficients n hn L hL₄ Q hQ
  let M := max (max H Bpatch) (max (max Ms Bm) (max Bd Be))
  let A₁ := 2 * Cs * (1 + 2 * stiffGamma n L) * D
  let A₂ := Ct * (Cm + Cd + 1) * Kc * D
  have hγ := (SpinPredictionBounds.gamma_pos hn hL₂).le
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 < A₂ := by dsimp [A₂]; positivity
  have hM : 1 ≤ M := by
    have hHM : H ≤ M := by simp [M, le_max_iff]
    linarith
  refine ⟨A₁ + A₂, M, by positivity, hM, ?_⟩
  intro β R _ r B range S hS k m f hf hj
  obtain ⟨hβ₀, hR, hRa, hr, hB, hrem⟩ := range
  have hβH : H ≤ β := (le_max_left ..).trans hβ₀
  have hβ : 0 < β := by linarith
  have hβt' : βt ≤ β := (show βt ≤ β₀ by simp [β₀, le_max_iff]).trans hβ₀
  have hB1 : 1 ≤ B := hM.trans hB
  have hr1 : 1 ≤ r := hM.trans hr
  have hBH : H ≤ B := (show H ≤ M by simp [M, le_max_iff]).trans hB
  obtain ⟨hkN, hmlo, hmhi, b, hb, _, hBb, hgap, _⟩ := scale L hL₂ H hH β r B hBH hrem
  have hbS : b = S k := isRemaining_unique hn hb (hS k le_rfl)
  subst b
  have hm : 1 ≤ m := (show 1 ≤ fieldMin r B from
    le_min hr1 (Real.one_le_rpow hB1 (by norm_num))).trans hmlo
  have hmp : 0 < m := by linarith
  have hmesh : m ≤ (L : ℝ) * B ^ (1 / 6 : ℝ) :=
    hmhi.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hkr : (L : ℝ) ^ k ≤ r := by
    have he : m = r / (L : ℝ) ^ k := rfl
    exact (one_le_div (by positivity : 0 < (L : ℝ) ^ k)).mp (he ▸ hm)
  obtain ⟨b, Bs, Y, hs⟩ := setup H (by simp [H, le_max_iff]) β hβH
  have hprefix (i : ℕ) (hi : i ≤ k) : Bs i = S i :=
    isRemaining_unique hn (hs.strength i (hi.trans hkN)).2.1 (hS i hi)
  have hSi (i : ℕ) (hi : i ≤ k) : B ≤ S i := hBb.trans
    (SpinPredictionBounds.remaining_anti hn hL₂ (hS i hi) (hS k le_rfl) hi)
  obtain ⟨P, hP, hPdy, hPlo, hPhi, hfit, hwin⟩ :=
    window ((show Bpatch ≤ M by simp [M, le_max_iff]).trans hB) hrem hR hRa (hS k le_rfl)
  let : NeZero P := ⟨by omega⟩
  have hwin' : MobRectWindow L (gridTop n L H β) k P P (Bs k) Pper := by
    rw [hprefix k le_rfl]; exact hwin
  have hmcut : Bm ≤ Bs k := by
    rw [hprefix k le_rfl]
    exact (show Bm ≤ M by simp [M, le_max_iff]).trans (hB.trans hBb)
  have hdcut : Bd ≤ Bs k := by
    rw [hprefix k le_rfl]
    exact (show Bd ≤ M by simp [M, le_max_iff]).trans (hB.trans hBb)
  have hmom (o : Site P P) := (mean β b Bs Y hs k hmcut P P hwin' o).1
  have hdmom (o : Site P P) := dir β b Bs Y hs k hdcut P P hwin' o
  simp only [hprefix k le_rfl] at hmom
  simp only [mobDirection_prefix ρ c k hprefix, hprefix k le_rfl, Real.rpow_neg_one,
    ← div_eq_mul_inv] at hdmom
  have hsmall (i : ℕ) (hi : i ≤ k) : 1 < S i ∧ 3 * c * mobEpsilon (S i) < 1 / 2 := by
    have hE : Be ≤ S i := (show Be ≤ M by simp [M, le_max_iff]).trans (hB.trans (hSi i hi))
    exact ⟨hBe.trans_le hE, small _ hE⟩
  let amp := Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β (S k)
  obtain ⟨hamp, h₁, h₂, h₃⟩ := coeff β B (S k) m hβ hB1 hBb hm hgap hmesh
  obtain ⟨hBV, hsup, hmass⟩ := profile m hm f hf hj
  let g := fieldLocalize ζ h m f
  let J := (fieldJet 1 f).toReal
  let V := D * J
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hBV' : IsFieldBV g (max 1 (2*m)) V := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hBV
    exact ⟨h1, h2, h3, h4, fun x hx => h5 x ((le_max_right ..).trans_lt hx), h6, h7⟩
  have hrange : IsFieldRange n a βs Ms β R r B :=
    ⟨(show βs ≤ β₀ by simp [β₀, le_max_iff]).trans hβ₀, hR, hRa,
      (show Ms ≤ M by simp [M, le_max_iff]).trans hr,
      (show Ms ≤ M by simp [M, le_max_iff]).trans hB, hrem⟩
  have ht := split_telescope hn hL₄ hR hβ (by linarith : 0 < r) (by linarith : 0 < B)
    hCs.le hS (hB1.trans hBb) hBV' hp (split β R r B hrange k le_rfl hkr S hS g V hBV')
  have ht' : eLpNorm (fun q => fieldSpinValue β r B g q -
      fieldLevelAverage L β r B S k g q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (A₁ / m * J) := by
    convert ht using 2
    dsimp [A₁, V, m, fieldSide]
    ring
  let E := Ct * (Cm + Cd + 1) * Kc / m
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hfitR : 4 * L ^ k ≤ R := hfit
  have hcell (z : Lattice) := (terminal_cell_transfer hn hL₂ hp hCt.le hCm hCd hamp
    ρ hρ c hc' S hsmall (by omega : L ^ k ≤ R) hwin.2.2.2.2.1
    (fun o t ht => transfer β hβt' R P hR hP hRa hPdy hPlo hPhi o (L^k) hfit t p ht
      (by linarith)) hmom hdmom (fieldCorner R R (L^k) z)).mono
      (endpoint_budget hCt.le hCm hCd h₁ h₂ h₃)
  have hmesh' : (L : ℝ)^k / r = m⁻¹ := by rw [show m = r / (L : ℝ)^k by rfl, inv_div]
  have hw := terminal_weighted hp hE S ρ c ζ h f hmesh' hsup amp rfl hcell
  have hw' : eLpNorm (fun q => fieldLevelAverage L β r B S k g q -
      fieldSmooth (L := L) ρ c S k m ζ h f q) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (A₂ / m * J) := by
    refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ E * (D * J) := mul_le_mul_of_nonneg_left hmass hE
      _ = _ := by dsimp [E, A₂]; ring
  have hfinal := combine_norms (torusLaw β R R n)
    (ENNReal.one_le_ofReal.mpr (show 1 ≤ p by linarith)) _ _ _ hA₁.le hA₂.le hmp hJ ht' hw'
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hj.ne] at hfinal
  exact hfinal

end SigmaModel
