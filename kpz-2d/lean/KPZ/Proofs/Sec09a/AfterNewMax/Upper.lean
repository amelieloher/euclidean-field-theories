module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Foundations.Probability.MeasurableArgmax
import KPZ.Proofs.Sec09a.AfterNewMax.Cut
import KPZ.Proofs.Sec09a.AfterNewMax.PathBound
import KPZ.Proofs.Sec09a.AfterNewMax.SecondPiece
import KPZ.Proofs.Sec09a.AfterNewMax.UpperEvent

/-!
# Lemma 9.16: the upper bound on `𝔉°_{0,t}(0,0)` through the first piece

From the proof of Lemma 9.16: "Let `S` be the maximum of `𝔉°_{0,t-s}(0,·)` on
this disk. By Lemma 9.4 with `B = 4D²h` the maximum of `𝔉°_{t-s,t}(·,0)` there exceeds
`γ̄ s + Ch` with probability at most `0.05` … Use the uniform density on the disk in (8.13) …
Markov's inequality at `e^h` gives `P[𝔉°_{0,t}(0,0) ≤ S + γ̄ s + (C+2)h] ≥ 3/4`."

Here the disk is the closed square of side `2D√(sh)` (the shape of Lemma 9.4), the
failure probabilities are `1/8` each, and `S` is attained at a measurable point `xh ω` of the
square (`Foundations.MeasurableArgmax`). The conclusion is an event `G` with
`P[G] ≥ 5/8`, on which `𝔉°_{0,t}(0,0) ≤ 𝔉°_{0,t-s}(0,xh) + γ̄ s + (C₁+2)h`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

theorem exp_neg_le_eighth {h : ℝ} (hh : 3 ≤ h) : Real.exp (-h) ≤ 1 / 8 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [sq_nonneg (Real.exp 1)]
  have h4 : Real.exp 3 ≤ Real.exp h := Real.exp_le_exp.2 hh
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h3.trans h4)

theorem norm_sq_le_of_mem_closedSquare {a : ℝ} {x : Plane} (hx : x ∈ closedSquare (0 : Plane) a) :
    ‖x‖ ^ 2 ≤ 2 * (a / 2) ^ 2 := by
  have h0 : |x 0| ≤ a / 2 := by simpa using hx 0
  have h1 : |x 1| ≤ a / 2 := by simpa using hx 1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have e0 : x 0 ^ 2 ≤ (a / 2) ^ 2 :=
    sq_le_sq.2 (by simpa [abs_of_nonneg (le_trans (abs_nonneg _) h0)] using h0)
  have e1 : x 1 ^ 2 ≤ (a / 2) ^ 2 :=
    sq_le_sq.2 (by simpa [abs_of_nonneg (le_trans (abs_nonneg _) h0)] using h1)
  linarith

/-- **The upper event.** -/
theorem upper_event (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ D C₁ : ℝ, 1 ≤ D ∧ 0 < C₁ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ (s : ℕ) (t h : ℝ), 4 ≤ s → 2 * (s : ℝ) ≤ t →
      twoEndedGrowthSize η d v P ξ t ≤ h → hatGrowthSize η d v P ξ s ≤ h →
      3 ≤ h → Real.log s ≤ h → Real.log (4 * D ^ 2 * s * h) ≤ h →
    ∃ xh : Ω → Plane, Measurable xh ∧
      (∀ ω, xh ω ∈ closedSquare (0 : Plane) (2 * D * Real.sqrt (s * h))) ∧
      ∃ G : Set Ω, MeasurableSet G ∧ 5 / 8 ≤ P.real G ∧
        ∀ ω ∈ G, freeHeight η d v ξ 0 t 0 0 ω ≤
          freeHeight η d v ξ 0 (t - s) 0 (xh ω) ω + velocity η d v P ξ * s + (C₁ + 2) * h := by
  obtain ⟨C₂, c₂, hC₂, hc₂, Hout⟩ := outside_square
  obtain ⟨D, hD1, hD⟩ := exists_D hC₂ hc₂
  obtain ⟨Cb, cb, hCb, hcb, HB⟩ := KPZ.boxUpper η Cw hCw 1 le_rfl
  obtain ⟨z, hz0, hz⟩ := exists_z hCb hcb
  refine ⟨D, 4 * D ^ 2 * z + 1, hD1, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s t h hs ht hA hhat h3 hlogs hlogD
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hξw := hξ.toIsWhiteNoise
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have h0 : 0 < h := by linarith
  have hst : (t - s) + 2 ≤ t := by linarith
  have hs2 : (2 : ℝ) ≤ t - s := by linarith
  have hts : t - (t - s) = s := by ring
  set a : ℝ := 2 * D * Real.sqrt (s * h) with hadef
  have ha0 : 0 < a := by positivity
  have ha2 : a ^ 2 = 4 * D ^ 2 * s * h := by
    rw [hadef, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  set Q := closedSquare (0 : Plane) a with hQ
  have h0Q : (0 : Plane) ∈ Q := fun j => by simp; linarith
  have h00 : (0 : Plane) ∈ closedSquare (0 : Plane) 0 := fun j => by simp
  -- the sampled law
  obtain ⟨hprob, hfst, hends, hcut⟩ := sampled_cut_bound (η := η) hd hv hξ hs2 hst ha0 h
  set R := heightSampledLaw η d v P ξ t with hR
  have hends0 : ∀ᵐ p ∂R, p.2 0 = 0 := hends.mono fun p hp => hp.1
  have hout := Hout hd hv hξ (s' := t - s) (t := t) (by linarith) hst hends0 hA
    (by linarith : (0 : ℝ) ≤ D)
  rw [hts] at hout
  have hout' : R {p | p.2 (t - s) ∉ Q} ≤ ENNReal.ofReal (1 / 8) :=
    hout.trans (ENNReal.ofReal_le_ofReal hD)
  have hcut' := (hcut.trans (ENNReal.ofReal_le_ofReal (exp_neg_le_eighth h3)))
  -- the maximiser
  obtain ⟨xh, hxm, hxmax⟩ := Foundations.measurableArgmax.1 Ω Plane Q
    (isCompact_closedSquare_zero a) ⟨0, h0Q⟩
    (fun ω y => freeHeight η d v ξ 0 (t - s) 0 y ω)
    (fun y _ => measurable_freeHeight_left hd hv.le hξw (by linarith) 0 y)
    (fun ω => (continuous_freeHeight_right hd hv.le hξw (by linarith) 0 ω).continuousOn)
  -- the box event
  set B : ℝ := 4 * D ^ 2 * h with hB
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
  have hDh : h ≤ D ^ 2 * h := le_mul_of_one_le_left h0.le hD2
  have hB1 : 1 ≤ B := by
    rw [hB, mul_assoc]
    linarith only [hDh, h3]
  have hBox := HB Ω P ξ hξ d v hw (s : ℝ) B hsR hB1
    (by rw [hB, one_mul, mul_assoc]; linarith only [hhat, hlogs, hDh, h0]) 0 0 a 0 ha0.le (by
      rw [← Real.sqrt_sq ha0.le]
      exact Real.sqrt_le_sqrt (le_of_eq (by rw [ha2, hB]; ring))) le_rfl
    (Real.sqrt_nonneg _) z hz0
  set L : ℝ := velocity η d v P ξ * s + z * B with hL
  set U : Set (Plane × Plane) := Q ×ˢ closedSquare (0 : Plane) 0 with hU
  have hUne : U.Nonempty := ⟨(0, 0), h0Q, h00⟩
  have hsh := shift_exceed_prob (η := η) hd hv.le hξw (s := (s : ℝ)) (by linarith) (t - s) U hUne L
  rw [sub_add_cancel] at hsh
  set Bset : Set Ω := {ω | ∃ zz ∈ U, L < twoEndedHeight η d v ξ (t - s) t zz.1 zz.2 ω} with hBset
  have hPB : P Bset ≤ ENNReal.ofReal (1 / 8) := by
    rw [hBset, hsh]
    have hset : {ω | ∃ zz ∈ U, L < twoEndedHeight η d v ξ 0 s zz.1 zz.2 ω} =
        {ω | ∃ x ∈ closedSquare (0 : Plane) a, ∃ y ∈ closedSquare (0 : Plane) 0,
          velocity η d v P ξ * s + z * B < twoEndedHeight η d v ξ 0 s x y ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hU, Set.mem_prod, hL]
      exact ⟨fun ⟨zz, hz, hlt⟩ => ⟨zz.1, hz.1, zz.2, hz.2, hlt⟩,
        fun ⟨x, hx, y, hy, hlt⟩ => ⟨(x, y), ⟨hx, hy⟩, hlt⟩⟩
    rw [hset, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hBox.trans hz)
  have hRB : R (Prod.fst ⁻¹' Bset) ≤ ENNReal.ofReal (1 / 8) := by
    calc R (Prod.fst ⁻¹' Bset) ≤ R (Prod.fst ⁻¹' toMeasurable P Bset) :=
          measure_mono (Set.preimage_mono (subset_toMeasurable P Bset))
      _ = P (toMeasurable P Bset) := by
          rw [← Measure.map_apply measurable_fst (measurableSet_toMeasurable P Bset), hfst]
      _ = P Bset := measure_toMeasurable Bset
      _ ≤ _ := hPB
  -- the good event
  set G : Set Ω := {ω | freeHeight η d v ξ 0 t 0 0 ω ≤
      freeHeight η d v ξ 0 (t - s) 0 (xh ω) ω + velocity η d v P ξ * s +
        ((4 * D ^ 2 * z + 1) + 2) * h}
    with hG
  have hGm : MeasurableSet G := by
    refine measurableSet_le (measurable_freeHeight_left hd hv.le hξw (by linarith) 0 0) ?_
    exact ((measurable_freeHeight_of hd hv.le hξw (s := 0) (t := t - s) (by linarith)
      (measurable_const (a := (0 : Plane))) hxm).add_const _).add_const _
  have hcover : (Set.univ : Set (Ω × Path)) ⊆ ({p | p.2 (t - s) ∉ Q} ∪
      {p | p.2 (t - s) ∈ closedSquare (0 : Plane) a ∧ Real.log (a ^ 2) + h <
        freeHeight η d v ξ 0 t 0 0 p.1 - (freeHeight η d v ξ 0 (t - s) 0 (p.2 (t - s)) p.1 +
          freeHeight η d v ξ (t - s) t (p.2 (t - s)) 0 p.1)} ∪ Prod.fst ⁻¹' Bset) ∪
      Prod.fst ⁻¹' G := by
    intro p _
    by_contra hcon
    simp only [Set.mem_union, Set.mem_preimage, not_or, Set.mem_ofPred_eq, not_not,
      not_and, not_lt] at hcon
    obtain ⟨⟨⟨hY, hc⟩, hnB⟩, hnG⟩ := hcon
    have hcQ := hc hY
    have hnB' : ¬ L < twoEndedHeight η d v ξ (t - s) t (p.2 (t - s)) 0 p.1 :=
      fun hlt => hnB ⟨(p.2 (t - s), 0), ⟨hY, h00⟩, hlt⟩
    have hmax := (hxmax p.1).2 (p.2 (t - s)) hY
    have hk := log_heatKernel_nonpos (τ := t - (t - s)) (by
      rw [hts]
      have hp := mul_le_mul Real.pi_gt_three.le hsR (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le
      linarith only [hp]) (0 - p.2 (t - s))
    apply hnG
    show freeHeight η d v ξ 0 t 0 0 p.1 ≤ _
    have e1 : freeHeight η d v ξ (t - s) t (p.2 (t - s)) 0 p.1 ≤
        twoEndedHeight η d v ξ (t - s) t (p.2 (t - s)) 0 p.1 := by
      unfold freeHeight
      linarith only [hk]
    have e2 : Real.log (a ^ 2) ≤ h := by rw [ha2]; exact hlogD
    simp only [hL, hB] at hnB'
    linarith only [hcQ, hmax, e1, e2, not_lt.mp hnB', h0]
  have hu : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) +
      ENNReal.ofReal (1 / 8) + P G := by
    have h1 : R Set.univ ≤ _ := measure_mono hcover
    rw [hprob.measure_univ] at h1
    refine h1.trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hout' hcut')) hRB)
    · rw [← Measure.map_apply measurable_fst hGm, hfst]
  have hu' := ENNReal.toReal_mono (by finiteness) hu
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by norm_num)] at hu'
  refine ⟨xh, hxm, fun ω => (hxmax ω).1, G, hGm, ?_, fun ω hω => hω⟩
  rw [Measure.real]
  simp only [ENNReal.toReal_one] at hu'
  linarith only [hu']

end KPZ.AfterNewMax
