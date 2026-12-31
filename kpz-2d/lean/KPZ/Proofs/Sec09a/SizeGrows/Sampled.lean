module

public import KPZ.Proofs.Sec09a.SizeGrows.Run
import KPZ.Proofs.Closed.CutDefect
import KPZ.Proofs.Closed.SampledIntervalPartI
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper comparison using the sampled cuts

Equation (9.17) of Step 1 of the proof of Proposition 9.17. The cut defect is
integrable, and its expectation is controlled by its absolute first moment.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SizeGrowsProof

private theorem sampled_error {M L s sb N ε b : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hsb : s ≤ sb) (hN : 0 < N) (hsN : 16 * s ≤ N)
    (hLε : L ≤ ε * b) (hM : sb * M ≤ ε * b * N) :
    L + (M + L) * s / N ≤ 3 * (ε * b) := by
  have hMs : M * s ≤ ε * b * N := by
    rcases le_total 0 M with hm | hm
    · exact by simpa only [mul_comm M s] using (mul_le_mul_of_nonneg_right hsb hm).trans hM
    · exact (mul_nonpos_of_nonpos_of_nonneg hm hs).trans (mul_nonneg (hL.trans hLε) hN.le)
  have hLs : L * s ≤ ε * b * N := by
    calc
      L * s ≤ L * N := mul_le_mul_of_nonneg_left (by linarith) hL
      _ ≤ ε * b * N := mul_le_mul_of_nonneg_right hLε hN.le
  have hsum : (M + L) * s / N ≤ 2 * (ε * b) := by
    rw [div_le_iff₀ hN, add_mul, two_mul, add_mul]
    exact add_le_add hMs hLs
  linarith only [hLε, hsum]

/-- The expected full height with its free value, bounded using the sampled exterior. -/
theorem sampled_upper (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ (ε d v : ℝ) (N s a : ℕ) (b ℓ : ℝ), IsLevelBase η Cw ε P ξ d v N s a b ℓ →
      (∫ ω, freeHeight η d v ξ 0 N 0 0 ω ∂P) ≤
        levelRunAverage N (fun k => ∫ p, sampledExteriorValue η d v ξ N k s (levelSbar s ℓ) p
          ∂heightSampledLaw η d v P ξ N) + velocity η d v P ξ * s + C * (ε * b) := by
  obtain ⟨K, hK, hcut⟩ := cutDefect η Cw hCw
  obtain ⟨L, hL, hsamp⟩ := sampledInterval_partI η Cw hCw
  refine ⟨4 * K + 3 * L, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ ε d v N s a b ℓ hlev
  obtain ⟨hε, _, hw, hN, hs, _, hb, hℓ, _, _, _, _, _, hℓb, hsbN, hsbM, _⟩ := hlev
  have hℓ0 : 0 ≤ ℓ := (one_div_pos.mpr hε).le.trans hℓ
  have hsb := levelSbar_ge (s := s) hℓ0
  have hsbN' : 16 * levelSbar s ℓ ≤ N := by
    have h := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (Nat.cast_nonneg N)
    have h' : (16 : ℝ) * (levelSbar s ℓ : ℝ) ≤ N := by linarith only [hsbN, h]
    exact_mod_cast h'
  have hN64 : 64 ≤ N := by omega
  have hsN : 16 * s ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hLN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hLε : Real.log N ≤ ε * b := by linarith only [hℓb, hℓ0]
  have hErr := sampled_error hLN (Nat.cast_nonneg s) (Nat.cast_le.2 hsb) hN0
    (by exact_mod_cast hsN) hLε hsbM
  let E (k : ℕ) := ∫ p, sampledExteriorValue η d v ξ N k s (levelSbar s ℓ) p
    ∂heightSampledLaw η d v P ξ N
  let H (k : ℕ) := ∫ p : Ω × Path, freeHeight η d v ξ k ((k + s : ℕ) : ℝ)
    (p.2 k) (p.2 ((k + s : ℕ) : ℝ)) p.1 ∂heightSampledLaw η d v P ξ N
  have hpoint (k : ℕ) (hk : k ∈ levelRun N) :
      (∫ ω, freeHeight η d v ξ 0 N 0 0 ω ∂P) ≤ E k + H k + K * 4 * Real.log N := by
    let μ := heightSampledLaw η d v P ξ N
    let r := levelCutTimes N k s (levelSbar s ℓ)
    have hr := levelCutTimes_spacing hk hs hsb hsbN'
    have hmono : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i => by
      have := hr i
      change r i.castSucc < r i.succ
      linarith only [this]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hr0 : r 0 = 0 := by unfold r levelCutTimes; rfl
    have hrN : r (Fin.last 5) = (N : ℝ) := by unfold r levelCutTimes; rfl
    have hpos := SampledIntervalProof.sampled_cut_positions (η := η) hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise
      (N := (N : ℝ)) (m := 4) r hr0 hrN hmono h2N
    have hfst := SampledIntervalProof.heightSampledLaw_map_fst (η := η) (P := P) (ξ := ξ) (N := (N : ℝ))
      hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise h2N
    let f (i : Fin 5) (p : Ω × Path) := freeHeight η d v ξ (r i.castSucc) (r i.succ)
      (p.2 (r i.castSucc)) (p.2 (r i.succ)) p.1
    let F (ω : Ω) := freeHeight η d v ξ 0 N 0 0 ω
    let Ex := sampledExteriorValue η d v ξ N k s (levelSbar s ℓ)
    let Mid := f 2
    let D (p : Ω × Path) := F p.1 - ∑ i, f i p
    obtain ⟨hf, hD, hDb⟩ := hcut Ω P ξ hξ d v hw N hN64 4 r hr0 hrN hr
    change (∀ i, Integrable (f i) μ) at hf
    change Integrable D μ at hD
    change (∫ p, |D p| ∂μ) ≤ _ at hDb
    have heq : (fun p => ∑ i, f i p) =ᵐ[μ] fun p => Ex p + Mid p := by
      filter_upwards [hpos] with p hp
      have h0 : p.2 0 = 0 := (hp 0).symm
      have ht : p.2 N = 0 := (hp (Fin.last 5)).symm
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change f 0 p + (f 1 p + (f 2 p + (f 3 p + f 4 p))) = Ex p + f 2 p
      change freeHeight η d v ξ 0 (k - levelSbar s ℓ : ℕ) (p.2 0)
          (p.2 (k - levelSbar s ℓ : ℕ)) p.1 +
        (freeHeight η d v ξ (k - levelSbar s ℓ : ℕ) k
          (p.2 (k - levelSbar s ℓ : ℕ)) (p.2 k) p.1 +
        (f 2 p + (freeHeight η d v ξ (k + s : ℕ) (k + s + levelSbar s ℓ : ℕ)
          (p.2 (k + s : ℕ)) (p.2 (k + s + levelSbar s ℓ : ℕ)) p.1 +
        freeHeight η d v ξ (k + s + levelSbar s ℓ : ℕ) N
          (p.2 (k + s + levelSbar s ℓ : ℕ)) (p.2 N) p.1))) = _
      rw [h0, ht]
      dsimp only [Ex, sampledExteriorValue]
      ring
    have hE : Integrable Ex μ := by
      have hEi := (integrable_finsetSum' Finset.univ fun i _ => hf i).sub (hf 2)
      apply hEi.congr
      filter_upwards [heq] with p hp
      change (∑ i, f i p) - Mid p = Ex p
      rw [hp, add_sub_cancel_right]
    have hF : Integrable F P :=
      ((Foundations.twoEndedIntegrable η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ
        hξ.toIsWhiteNoise 0 N (by simpa only [zero_add] using h2N) 0 0 1
        ENNReal.one_ne_top).integrable le_rfl).add (integrable_const _)
    have hdef : (fun p : Ω × Path => F p.1) =ᵐ[μ] fun p => (Ex p + Mid p) + D p := by
      filter_upwards [heq] with p hp
      change F p.1 = Ex p + Mid p + (F p.1 - ∑ i, f i p)
      rw [hp]
      ring
    change (∫ ω, F ω ∂P) ≤ (∫ p, Ex p ∂μ) + (∫ p, Mid p ∂μ) + _
    have hm : AEStronglyMeasurable F (μ.map Prod.fst) := hfst ▸ hF.aestronglyMeasurable
    have hMid : Integrable Mid μ := hf 2
    rw [← hfst, integral_map measurable_fst.aemeasurable hm, integral_congr_ae hdef]
    have hi : (∫ p, Ex p + Mid p + D p ∂μ) =
        (∫ p, Ex p + Mid p ∂μ) + ∫ p, D p ∂μ := integral_add (hE.add hMid) hD
    rw [hi, integral_add hE hMid]
    have hDle : (∫ p, D p ∂μ) ≤ ∫ p, |D p| ∂μ :=
      integral_mono hD hD.abs fun _ => le_abs_self _
    exact add_le_add_right (hDle.trans (by simpa only [Nat.cast_ofNat] using hDb)) _
  have hmean := levelRunAverage_mono fun k hk =>
    hpoint k hk
  change levelRunAverage N (fun _ => ∫ ω, freeHeight η d v ξ 0 N 0 0 ω ∂P) ≤
    levelRunAverage N (fun k => (E k + H k) + K * 4 * Real.log N) at hmean
  rw [levelRunAverage_const hN64, levelRunAverage_add, levelRunAverage_add,
    levelRunAverage_const hN64] at hmean
  have hH := (hsamp Ω P ξ hξ d v hw N _ _ (levelRun_isCutRun hN64) s hs hsN).2
  change |runAverage ((N + 2) / 3) (levelRun N).card H - velocity η d v P ξ * s| ≤ _ at hH
  rw [← levelRunAverage_eq_runAverage hN64] at hH
  have hHle := (le_abs_self _).trans (hH.trans (mul_le_mul_of_nonneg_left hErr hL.le))
  have hKle := mul_le_mul_of_nonneg_left hLε (show 0 ≤ K * 4 by positivity)
  change _ ≤ levelRunAverage N E + velocity η d v P ξ * s + _
  linarith only [hmean, hHle, hKle]

end KPZ.SizeGrowsProof
