module

public import KPZ.Defs.Sec09a.Level
import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Closed.CutDefect
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Sec08.Cuts.Bridge

/-!
# Integrability at the sampled cuts

The sampled exterior is the sum of four of the pieces in the cut defect
(Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- The ordered cuts consisting of the two outer ends and the four
interfaces of the middle interval and its neighbours. -/
@[expose] public def roomCutTimes (N k s t : ℕ) : Fin 6 → ℝ :=
  Fin.cons 0 (Fin.cons (↑(k - t : ℕ)) (Fin.cons (↑k)
    (Fin.cons (↑(k + s : ℕ)) (Fin.cons (↑(k + s + t : ℕ)) (fun _ => ↑N)))))

/-- The cut defect gives genuine integrability for the sampled exterior. -/
public theorem sampled_exterior_integrable (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {d v : ℝ} (hw : TwoSidedWindow Cw d v) {N k s t : ℕ}
    (hk : k ∈ levelRun N) (hs : 4 ≤ s) (hst : s ≤ t) (ht : 16 * t ≤ N) :
    Integrable (sampledExteriorValue η d v ξ N k s t) (heightSampledLaw η d v P ξ N) := by
  obtain ⟨hl, he, hu⟩ := levelCut_lengths hk hs hst ht
  have hN : 64 ≤ N := by omega
  have hk₁ : k - t + 2 ≤ k := by omega
  have hk₄ : k + s + t + 2 ≤ N := by omega
  let r := roomCutTimes N k s t
  have hr (j : Fin 5) : r j.castSucc + 2 ≤ r j.succ := by
    fin_cases j
    · change 0 + 2 ≤ (↑(k - t : ℕ) : ℝ)
      exact_mod_cast hl
    · change (↑(k - t : ℕ) : ℝ) + 2 ≤ ↑k
      exact_mod_cast hk₁
    · change (↑k : ℝ) + 2 ≤ ↑(k + s : ℕ)
      exact_mod_cast (show k + 2 ≤ k + s by omega)
    · change (↑(k + s : ℕ) : ℝ) + 2 ≤ ↑(k + s + t : ℕ)
      exact_mod_cast (show k + s + 2 ≤ k + s + t by omega)
    · change (↑(k + s + t : ℕ) : ℝ) + 2 ≤ ↑N
      exact_mod_cast hk₄
  have hr' : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun j =>
    lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) (hr j)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  let μ := heightSampledLaw η d v P ξ N
  let f (i : Fin 5) (p : Ω × Path) :=
    freeHeight η d v ξ (r i.castSucc) (r i.succ) (p.2 (r i.castSucc)) (p.2 (r i.succ)) p.1
  obtain ⟨_, _, hcut⟩ := cutDefect η Cw hCw
  have hi : ∀ i, Integrable (f i) μ := (hcut Ω P ξ hξ d v hw N hN 4 r rfl rfl hr).1
  have hf := ((hi 0).add (hi 1)).add (hi 3) |>.add (hi 4)
  have hpos := SampledIntervalProof.sampled_cut_positions (η := η) hw.d_pos hw.v_pos.le
    hξ.toIsWhiteNoise (N := (N : ℝ)) (m := 4) r rfl rfl hr' hN'
  apply hf.congr
  filter_upwards [hpos] with p hp
  have hp0 : p.2 0 = 0 := (hp 0).symm
  have hpN : p.2 N = 0 := (hp (Fin.last 5)).symm
  change freeHeight η d v ξ 0 (↑(k - t : ℕ)) (p.2 0) (p.2 (↑(k - t : ℕ))) p.1 +
      freeHeight η d v ξ (↑(k - t : ℕ)) k (p.2 (↑(k - t : ℕ))) (p.2 k) p.1 +
      freeHeight η d v ξ (↑(k + s : ℕ)) (↑(k + s + t : ℕ))
        (p.2 (↑(k + s : ℕ))) (p.2 (↑(k + s + t : ℕ))) p.1 +
      freeHeight η d v ξ (↑(k + s + t : ℕ)) N (p.2 (↑(k + s + t : ℕ))) (p.2 N) p.1 = _
  rw [hp0, hpN]
  rfl

end KPZ.Room
