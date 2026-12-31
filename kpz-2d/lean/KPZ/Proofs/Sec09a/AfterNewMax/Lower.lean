module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sec09a.AfterNewMax.Cut
import KPZ.Proofs.Sec09a.AfterNewMax.Join
import KPZ.Proofs.Sec09a.AfterNewMax.SecondPiece
public import KPZ.Proofs.Sec09a.AfterNewMax.Splice
import KPZ.Proofs.Sec09a.AfterNewMax.UpperEvent
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 9.16: the height of the spliced noise exceeds the original by `2h`

From the proof of Lemma 9.16: "Replace the noise on `[t-s,t]` by an independent
copy, denoting the new heights by tildes. Given the original noise, Lemma 9.9 at
`z = C+6+D²/2` and shear give `P[𝔉̃°_{t-s,t}(x̂,0) ≥ γ̄ s + (C+5)h | ξ] ≥ c`, since the free
value is at least `-D²h/2 - log(2πs)`. The join (8.14) through `x̂` loses more than `h` with
probability at most `Ce^{-h}`. Hence `𝔉̃_t - 𝔉_t ≥ 2h` with probability at least `c/2`."

On `Ω × Ω` with `P ⊗ P` the first coordinate carries the original noise and the second the
independent copy (`spliceNoise`, file `Splice`). The conditioning on `ξ` is Fubini
(`Measure.prod_apply`), the conditional bound is the shear (`shear_prob`) at each fixed `x̂ ω`.
Here the point `x̂` lies in a square, so the free value is at least `-D²h - log(2πs)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

theorem lower_event (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ (s : ℕ) (t h D C₁ z c : ℝ), 4 ≤ s → 2 * (s : ℝ) ≤ t → 3 ≤ h →
      Real.log (2 * Real.pi * s) ≤ h → C₁ + D ^ 2 + 7 ≤ z → 0 < c → C * Real.exp (-h) ≤ c / 8 →
      c ≤ P.real {ω | velocity η d v P ξ * s + z * h ≤ twoEndedHeight η d v ξ 0 s 0 0 ω} →
    ∀ (xh : Ω → Plane), Measurable xh → (∀ ω, ‖xh ω‖ ^ 2 ≤ 2 * D ^ 2 * s * h) →
    ∀ G : Set Ω, MeasurableSet G → 5 / 8 ≤ P.real G →
      (∀ ω ∈ G, freeHeight η d v ξ 0 t 0 0 ω ≤
        freeHeight η d v ξ 0 (t - s) 0 (xh ω) ω + velocity η d v P ξ * s + (C₁ + 2) * h) →
      c / 2 ≤ (P.prod P).real {q | 2 * h ≤
        twoEndedHeight η d v (spliceNoise ξ (t - s)) 0 t 0 0 q - twoEndedHeight η d v ξ 0 t 0 0 q.1} := by
  obtain ⟨C, hC, HJ⟩ := join_event η Cw hCw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s t h D C₁ z c hs ht h3 hlog hz hc hCh hcP xh hxm hxn G hGm hPG hG
  have hd := hw.d_pos
  have hv := hw.v_pos
  have hξw := hξ.toIsWhiteNoise
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hst : (t - s) + 2 ≤ t := by linarith
  have hs2 : (2 : ℝ) ≤ t - s := by linarith
  have hts : t - (t - s) = s := by ring
  set ζ := spliceNoise ξ (t - s) with hζdef
  have hζ : IsRegularWhiteNoise ⊤ ζ (P.prod P) := regular_splice hξ (t - s)
  -- the join event
  have hJ := HJ (Ω × Ω) (P.prod P) ζ hζ d v hw (t - s) t hs2 hst (fun q => xh q.1) h (by linarith)
  set Jb : Set (Ω × Ω) := {w | freeHeight η d v ζ 0 t 0 0 w < freeHeight η d v ζ 0 (t - s) 0
    (xh w.1) w + freeHeight η d v ζ (t - s) t (xh w.1) 0 w - 1 / 6 - h} with hJb
  have hJ' : (P.prod P) Jb ≤ ENNReal.ofReal (c / 8) := hJ.trans (ENNReal.ofReal_le_ofReal hCh)
  -- the identification of the heights
  have hL := height_splice_left (η := η) hd hv.le hξ (t₀ := t - s) (a := 0) (b := t - s) (by linarith)
  have hR := height_splice_right (η := η) hd hv.le hξ (t₀ := t - s) (a := t - s) (b := t) le_rfl
  -- the event of the second piece
  set Lv : ℝ := velocity η d v P ξ * s + z * h with hLv
  set E2 : Set (Ω × Ω) := {q | Lv ≤ twoEndedHeight η d v ξ (t - s) t (xh q.1) 0 q.2} with hE2
  have hE2m : MeasurableSet E2 := by
    have hm := (KPZ.measurable_twoEndedHeight_endpoints η hξw hd hv.le (t - s) t hst).comp
      (((hxm.comp measurable_fst).prodMk (measurable_const (a := (0 : Plane)))).prodMk measurable_snd)
    exact measurableSet_le measurable_const hm
  set E : Set (Ω × Ω) := Prod.fst ⁻¹' G ∩ E2 with hE
  have hEm : MeasurableSet E := (measurable_fst hGm).inter hE2m
  have hEfib : ∀ ω ∈ G, ENNReal.ofReal c ≤ P (Prod.mk ω ⁻¹' E2) := by
    intro ω _
    have hshear := shear_prob (η := η) hd hv.le hξw (s := (s : ℝ)) (by linarith) (t - s) (xh ω) 0 Lv
    rw [sub_add_cancel] at hshear
    have : Prod.mk ω ⁻¹' E2 = {ω' | Lv ≤ twoEndedHeight η d v ξ (t - s) t (xh ω) 0 ω'} := rfl
    rw [this, hshear]
    exact ENNReal.ofReal_le_of_le_toReal hcP
  have hPE : ENNReal.ofReal c * P G ≤ (P.prod P) E := by
    rw [Measure.prod_apply hEm]
    calc ENNReal.ofReal c * P G = ∫⁻ ω, G.indicator (fun _ => ENNReal.ofReal c) ω ∂P := by
          rw [lintegral_indicator hGm, setLIntegral_const]
      _ ≤ _ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ G
          · rw [Set.indicator_of_mem hω]
            refine (hEfib ω hω).trans (measure_mono ?_)
            intro ω' hω'
            exact ⟨hω, hω'⟩
          · rw [Set.indicator_of_notMem hω]; exact zero_le
  -- the pointwise implication
  have hpt : E \ Jb ≤ᵐ[P.prod P] {q | 2 * h ≤ twoEndedHeight η d v ζ 0 t 0 0 q -
      twoEndedHeight η d v ξ 0 t 0 0 q.1} := by
    filter_upwards [hL, hR] with q hq1 hq2 hmem
    obtain ⟨⟨hqG, hqE⟩, hnJ⟩ := hmem
    have hqE' : Lv ≤ twoEndedHeight η d v ξ (t - s) t (xh q.1) 0 q.2 := hqE
    have hnJ' : ¬ freeHeight η d v ζ 0 t 0 0 q < freeHeight η d v ζ 0 (t - s) 0
        (xh q.1) q + freeHeight η d v ζ (t - s) t (xh q.1) 0 q - 1 / 6 - h := hnJ
    have hGq := hG q.1 hqG
    have e1 : twoEndedHeight η d v ζ 0 (t - s) 0 (xh q.1) q =
        twoEndedHeight η d v ξ 0 (t - s) 0 (xh q.1) q.1 := hq1 0 (xh q.1)
    have e2 : twoEndedHeight η d v ζ (t - s) t (xh q.1) 0 q =
        twoEndedHeight η d v ξ (t - s) t (xh q.1) 0 q.2 := hq2 (xh q.1) 0
    have hk := KPZ.log_heatKernel (t := t - (t - s)) (by rw [hts]; exact hs0) (0 - xh q.1)
    have hn0 : ‖(0 : Plane) - xh q.1‖ = ‖xh q.1‖ := by rw [zero_sub, norm_neg]
    rw [hts, hn0] at hk
    have hnorm := hxn q.1
    have hq3 : ‖xh q.1‖ ^ 2 / (2 * s) ≤ D ^ 2 * h := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hq4 : (t - (t - s)) = s := hts
    unfold freeHeight at hnJ' hGq
    rw [e1, e2, hq4] at hnJ'
    simp only [hLv] at hqE'
    show 2 * h ≤ _
    rw [hk] at hnJ'
    push Not at hnJ'
    nlinarith [hnJ', hGq, hqE', hq3, hlog, h3]
  have hchain : ENNReal.ofReal c * P G ≤ (P.prod P) {q | 2 * h ≤
      twoEndedHeight η d v ζ 0 t 0 0 q - twoEndedHeight η d v ξ 0 t 0 0 q.1} +
      ENNReal.ofReal (c / 8) := by
    calc ENNReal.ofReal c * P G ≤ (P.prod P) E := hPE
      _ ≤ (P.prod P) (E \ Jb ∪ Jb) := measure_mono (fun q hq => by
          by_cases hqJ : q ∈ Jb
          · exact Or.inr hqJ
          · exact Or.inl ⟨hq, hqJ⟩)
      _ ≤ (P.prod P) (E \ Jb) + (P.prod P) Jb := measure_union_le _ _
      _ ≤ _ := add_le_add (measure_mono_ae hpt) hJ'
  have h1 := ENNReal.toReal_mono (by finiteness) hchain
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at h1
  change c * P.real G ≤ _ + c / 8 at h1
  change c / 2 ≤ ((P.prod P) _).toReal
  nlinarith

end KPZ.AfterNewMax
