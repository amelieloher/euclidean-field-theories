module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec08.Tails
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec09a.Deficit
import Mathlib.Analysis.Complex.ExponentialBounds
import KPZ.Proofs.Sec09a.Attachment.Arith
import KPZ.Proofs.Sec09a.Attachment.Growth
import KPZ.Proofs.Sec09a.Attachment.Setup

/-!
# Lemma 9.7: short attachments

Proof of Lemma 9.7 from the statements it
uses: `SampledInterval.partII` (Lemma 9.5(ii)), `PrescribedEnds.partI` and `partII`
(Lemma 9.6(i), (ii)), `Deficit` and `RoughBounds` (through `AttachGrowth.growth_bound`:
`B_N ≤ C N^{3/5}`).

The crossing has length `r = s - 2a` in `N = s⁴`, with `k` on the run of `⌊N/4⌋` integers from
`⌈N/8⌉`, which is an `IsCutRun` (the paper's run `[N/3, N/2]` is one choice among them; only
`IsCutRun` is used). Lemma 9.6(ii) at `4^i ≤ rb < 4^{i+1}` bounds the mean squared displacement
by `C r b`, Lemma 9.5(ii) at `4^i ≤ θab/4 < 4^{i+1}` bounds `I_i ≤ log(s/a) + C`, and
Lemma 9.6(i) with `s' = a` gives the law `P'`. The integrability of `𝔉_s` under `P'` is part of
the conclusion of Lemma 9.6(i). The statements `SampledInterval.partI` and
`ConcavityTails.partHeight` are not needed.
-/

open MeasureTheory

namespace KPZ

open AttachArith in
/-- **Lemma 9.7** (short attachments), from the statements it uses. -/
public theorem shortAttachment_of (h1 : KPZ.SampledInterval.partII.Stmt)
    (h2 : KPZ.PrescribedEnds.partI.Stmt) (h3 : KPZ.PrescribedEnds.partII.Stmt)
    (h4 : KPZ.Deficit.Stmt) (h5 : KPZ.RoughBounds.Stmt) : KPZ.ShortAttachment.Stmt := by
  intro η Cw hCw C₀ hC₀ θ hθ0 hθ1
  obtain ⟨CB, hCB, hG⟩ := AttachGrowth.growth_bound h4 h5 η Cw hCw
  obtain ⟨CS, hCS, hS⟩ := h1 η Cw hCw
  obtain ⟨CT1, hCT1, hT1⟩ := h2 η Cw hCw
  obtain ⟨CT2, hCT2, hT2⟩ := h3 η Cw hCw (6 * C₀ + (CB + 4)) (by linarith)
  set Cmax : ℝ := max (max 3 (Real.log (2 + CB)))
    (max (CS + Real.log (1 + 16 * CT2 / θ)) (CT1 * (8 + CB))) with hCmax
  have hC3 : 3 ≤ Cmax := (le_max_left _ _).trans (le_max_left _ _)
  have hCL : Real.log (2 + CB) ≤ Cmax := (le_max_right _ _).trans (le_max_left _ _)
  have hC1 : CS + Real.log (1 + 16 * CT2 / θ) ≤ Cmax :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : CT1 * (8 + CB) ≤ Cmax := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cmax, by linarith, ?_⟩
  intro Ω _ P _ ξ hξ d v hw a s ha has hCs b hb hθab hH
  obtain ⟨hA1, hhat, hAle, hmax⟩ := hG Ω P ξ hξ d v hw
  have hs4 : 4 ≤ s := by omega
  have hsR3 : (3 : ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
  have hsR0 : (0 : ℝ) < s := by linarith only [hsR3]
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  obtain ⟨r, hr⟩ : ∃ r, r + 2 * a = s := ⟨s - 2 * a, by omega⟩
  obtain ⟨N, hN, hr4, hrs, hN256, hrN, hrun⟩ := AttachSetup.exists_size a s r ha has hr
  have hrR : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hrR4 : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hrR0 : (0 : ℝ) < r := by linarith only [hrR4]
  have hNs : (N : ℝ) = (s : ℝ) ^ 4 := by rw [hN]; push_cast; ring
  have hlogN : Real.log N = 4 * Real.log s := by rw [hNs, Real.log_pow]; norm_num
  have hlog1 : 1 ≤ Real.log s := by
    have h3' : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact h3'.trans (Real.log_le_log (by norm_num) hsR3)
  have hNge : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hN35 : ((N : ℝ)) ^ (3 / 5 : ℝ) ≤ (s : ℝ) ^ 3 := by
    rw [hNs]; exact rpow_four_le _ (by linarith)
  have hAN : twoEndedGrowthSize η d v P ξ N ≤ CB * (s : ℝ) ^ 3 :=
    (hAle N hNge).trans (mul_le_mul_of_nonneg_left hN35 hCB.le)
  have hAmaxN : hatGrowthSizeMax η d v P ξ N ≤ CB * (s : ℝ) ^ 3 :=
    (hmax N hNge).trans (mul_le_mul_of_nonneg_left hN35 hCB.le)
  have hAN1 : 1 ≤ twoEndedGrowthSize η d v P ξ N := hA1 N (by linarith)
  -- the information hypothesis, for every mesh
  have hlc : ∀ i : ℕ, (r : ℝ) * Real.log (2 + ((4 : ℝ) ^ i)⁻¹ * N *
      twoEndedGrowthSize η d v P ξ N) ≤ N := by
    intro i
    have hx0 : (0 : ℝ) ≤ ((4 : ℝ) ^ i)⁻¹ := by positivity
    have hx1 : ((4 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have := log_cond CB s r (((4 : ℝ) ^ i)⁻¹) _ hCB hsR3 (hCL.trans hCs) hrR hx0 hx1
      (by linarith) hAN
    rw [congrArg (fun z : ℝ => ((4 : ℝ) ^ i)⁻¹ * z * twoEndedGrowthSize η d v P ξ N) hNs]
    exact this.trans hNs.ge
  obtain ⟨hBN, hBN2⟩ := bn_arith CB s r _ N hCB hsR3 hrR hrR0 hAmaxN hNs hlog1 hlogN
  -- consequences of the hypothesis on `Â`
  have hhat1 : ∀ t : ℝ, 4 ≤ t → 1 ≤ hatGrowthSize η d v P ξ t := fun t ht =>
    (hA1 t (by linarith)).trans (le_max_left _ _)
  have hlogsb : Real.log s ≤ C₀ * b := by
    have := hH 4 le_rfl (by omega)
    have h41 := hhat1 ((4 : ℕ) : ℝ) (by norm_num)
    linarith only [this, h41]
  have hDr : deficit η d v P ξ r ≤ C₀ * b := by
    have := hH r hr4 (by omega)
    have h41 : 1 + deficit η d v P ξ r ≤ hatGrowthSize η d v P ξ r := le_max_right _ _
    linarith only [this, h41, hlog1]
  have h3r : hatGrowthSize η d v P ξ (3 * (r : ℝ)) ≤ C₀ * b := by
    have := hH (3 * r) (by omega) (by omega)
    push_cast at this
    linarith only [this, hlog1]
  have hb1 : (1 : ℝ) ≤ b := by linarith only [hb]
  -- the displacement at `4^{i₁} ≤ rb < 4^{i₁+1}`
  obtain ⟨i₁, hi1a, hi1b⟩ := exists_index ((r : ℝ) * b)
    ((by linarith only [hrR4] : (1 : ℝ) ≤ r).trans (le_mul_of_one_le_right hrR0.le hb1))
  have hcond : Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * (r : ℝ) / N +
      deficit η d v P ξ r + hatGrowthSize η d v P ξ (3 * (r : ℝ)) ≤
        (6 * C₀ + (CB + 4)) * b := by
    have hCBb := le_mul_of_one_le_right (by positivity : 0 ≤ CB + 4) hb1
    linarith only [hCBb, hlogN, hlogsb, hBN, hDr, h3r]
  obtain ⟨-, hmsd⟩ := hT2 Ω P ξ hξ d v hw N ((N + 7) / 8) (N / 4) hrun r hr4 hrN i₁ (hlc i₁) b
    hb1 hi1a hi1b hcond
  have hmsd0 : 0 ≤ meanSquaredDisplacement η d v P ξ N ((N + 7) / 8) (N / 4) r := by
    unfold meanSquaredDisplacement runAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      integral_nonneg fun p => by positivity)
  -- the mesh `4^{i₂} ≤ θab/4 < 4^{i₂+1}` and the information `I_{i₂}`
  obtain ⟨i₂, hi2a, hi2b⟩ := exists_index (θ * a * b / 4) (by linarith only [hθab])
  have hpow : (4 : ℝ) ^ (i₂ + 1) = 4 * 4 ^ i₂ := by ring
  have has' : (a : ℝ) ≤ s := by exact_mod_cast (by omega : a ≤ s)
  have hinfo := info_arith θ a b s r CT2 CS _ ((4 : ℝ) ^ i₂) hθ0 haR (by linarith) hCT2 has' hrR
    hmsd0 hmsd (by linarith only [hi2b, hpow])
  obtain ⟨-, hpast, -⟩ := hS Ω P ξ hξ d v hw N ((N + 7) / 8) (N / 4) hrun r hr4 hrN i₂ (hlc i₂)
  obtain ⟨P', hP', hkl, hint, hmean⟩ := hT1 Ω P ξ hξ d v hw N ((N + 7) / 8) (N / 4) hrun r hr4 hrN
    i₂ (hlc i₂) a ha (by omega)
  rw [hr] at hint hmean
  refine ⟨P', hP', hkl.trans (hpast.trans (ENNReal.ofReal_le_ofReal (hinfo.trans ?_))), hint, ?_⟩
  · exact add_le_add le_rfl hC1
  have h4a : (4 : ℝ) ^ (i₂ + 1) / a ≤ θ * b := by
    rw [div_le_iff₀ haR, hpow]
    linarith only [hi2a]
  have hq : 0 ≤ meanSquaredDisplacement η d v P ξ N ((N + 7) / 8) (N / 4) r / (2 * r) := by
    positivity
  have hC : CT1 * (Real.log N + (hatGrowthSizeMax η d v P ξ N + Real.log N) * (r : ℝ) / N) ≤
      Cmax * Real.log s :=
    calc _ ≤ CT1 * ((8 + CB) * Real.log s) := mul_le_mul_of_nonneg_left hBN2 hCT1.le
      _ = CT1 * (8 + CB) * Real.log s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (by linarith only [hlog1])
  linarith only [hmean, hq, h4a, hC]

end KPZ
