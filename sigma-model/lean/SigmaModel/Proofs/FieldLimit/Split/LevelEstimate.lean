module

public import SigmaModel.Proofs.FieldLimit.Split.WeightMoment
public import SigmaModel.Proofs.FieldLimit.Split.Scales
public import SigmaModel.Proofs.FieldLimit.Split.Chord

/-! FieldSplit at a single embedded level, L7922–L7927. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldSplit

open Bg.Cell

/-- The cell moment bound and the deterministic refinement give the desired
estimate, uniformly in the scale and in the profile. -/
theorem level_estimate (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (p : ℝ≥0) (hp : 1 ≤ p)
    (D G : ℝ) (hD : 0 ≤ D) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β r B bk : ℝ} {R : ℕ} [NeZero R] {i : ℕ}
      {S : ℕ → ℝ}, 0 < β → 0 < r → 0 < B → 0 < bk → bk ≤ 2*B →
      0 < i → L^i ≤ R → 1 ≤ S i → S i ≤ S (i-1) → S (i-1) - S i ≤ G →
      (∀ a : Site R R, SpinLpLe (torusLaw β R R n) p
        (fun q => mobMean (mobAmplitude n β (S (i-1))) (square a (L^(i-1))) q -
          meanDir q (square a (L^(i-1)))) (D/S (i-1))) →
      (∀ a : Site R R, SpinLpLe (torusLaw β R R n) p
        (fun q => mobMean (mobAmplitude n β (S i)) (square a (L^i)) q -
          meanDir q (square a (L^i))) (D/S (i-1))) →
      ∀ {f : E2 → ℝ} {A V : ℝ}, IsFieldBV f A V →
      eLpNorm (fun q => fieldLevelAverage L β r B S (i-1) f q -
        fieldLevelAverage L β r B S i f q) (p : ℝ≥0∞) (torusLaw β R R n) ≤
      ENNReal.ofReal (C * (S (i-1) / bk) ^ (((n : ℝ)-2)⁻¹ / 2)) *
        min (eLpNorm f 1 volume) (ENNReal.ofReal ((L : ℝ)^i/r*V)) := by
  obtain ⟨K, hK, moment⟩ := refinement_moment
  let C₀ := D + (L : ℝ)^2 * Real.sqrt (6*(D+G))
  let C := 2 * K * (C₀+1)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro β r B bk R _ i S hβ hr hB hbk hclose hi hfit hb' hbb hgap hchild hparent f A V hf
  let b := S (i-1)
  let s := (L : ℝ)^i/r
  let c := Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β b
  let μ := torusLaw β R R n
  let v (z : Lattice) (q : Config (Site R R) n) :=
    meanDir q (square (fieldCorner R R (L^i) z) (L^i))
  let u (z : Lattice) (a : Fin 2 → Fin L) (q : Config (Site R R) n) :=
    mobMean (mobAmplitude n β b)
      (square (fieldCorner R R (L^(i-1)) (childIndex z a)) (L^(i-1))) q - v z q
  have hb : 0 < b := by dsimp [b]; linarith
  have hbp : 0 < S i := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : 0 ≤ c := by dsimp [c]; unfold mobAmplitude spinAmplitude; positivity
  have hpow : L^(i-1)*L = L^i := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have hchord (z : Lattice) (a : Fin 2 → Fin L) :
      SpinLpLe μ p (u z a) (C₀ / Real.sqrt b) := by
    have hparent' : ∀ o : Site R R, SpinLpLe μ p
        (fun q => mobMean (mobAmplitude n β (S i)) (square o (L^(i-1)*L)) q -
          meanDir q (square o (L^(i-1)*L))) (D/b) := by
      simpa only [hpow] using hparent
    have h := child_moment hn (show 0 < L^(i-1) by positivity) (show 0 < L by omega)
      (by rwa [hpow]) hβ hb' hbb hD hG hgap p hp hchild hparent'
      (fieldCorner R R (L^i) z) (a 0, a 1)
    simpa only [u, v, child_corner, hpow] using h
  have hmoment := moment (Config (Site R R) n) (Amb n) hp hf hs
    (show 0 < L by omega) (show 0 ≤ C₀ / Real.sqrt b by positivity) u hchord
  have hscaled := hmoment.smul c
  rw [abs_of_nonneg hc] at hscaled
  have hid : (fun q => fieldLevelAverage L β r B S (i-1) f q -
      fieldLevelAverage L β r B S i f q) =
      c • fun q => ∑' z, ∑ a : Fin 2 → Fin L,
        (fieldWeight (s/L) f (childIndex z a) - fieldWeight s f z/(L : ℝ)^2) • u z a q := by
    funext q
    exact FieldSplitIdentity.proof n L R hL β r B S hβ hB hr i hi hfit hbp hb f A V hf
      (fun z => v z q) q
  rw [hid]
  refine hscaled.2.trans ?_
  have hcoeff := amplitude_scaled hn hβ hb hB hbk hclose
  have hI : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
  have hV := hf.2.2.2.1
  have hmin : 0 ≤ min (∫ x, |f x|) (s*V) := le_min hI (mul_nonneg hs.le hV)
  have hmult : c * (C₀ / Real.sqrt b * K * min (∫ x, |f x|) (s*V)) ≤
      (C * (b/bk)^(((n : ℝ)-2)⁻¹/2)) * min (∫ x, |f x|) (s*V) := by
    have he : c / Real.sqrt b ≤ 2 * (b/bk)^(((n : ℝ)-2)⁻¹/2) := hcoeff
    calc
      _ = (c / Real.sqrt b) * C₀ * K * min (∫ x, |f x|) (s*V) := by ring
      _ ≤ _ := by
        dsimp [C]
        calc
          _ ≤ (2 * (b/bk)^(((n : ℝ)-2)⁻¹/2)) * (C₀+1) * K *
              min (∫ x, |f x|) (s*V) := by
            gcongr
            linarith
          _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hmult).trans ?_
  have hIeq : ENNReal.ofReal (∫ x, |f x|) = eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.2.1.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm hf.2.1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_min, hIeq]

end SigmaModel.FieldSplit
