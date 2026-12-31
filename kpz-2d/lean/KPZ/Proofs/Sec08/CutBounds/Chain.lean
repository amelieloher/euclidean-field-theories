module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Sec08.CutBounds.Removal
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Lemma 8.7: `log Ξ` as a sum of the log ratios of the successive removals

The proof of Lemma 8.7: "Removing the middle halves of `[r_j - 2, r_j + 2] ⊆
[s, t]` successively leaves precisely the mass `E[M | 𝓡]`, so the ratios telescope to `Ξ`. Under
(8.1), Lemma 8.5 gives `E[e^{|log Ξ_j|}] ≤ C`."

For `m ≤ k` let `S m` be the active set `[s+1, t-1]` less the middle halves `[r_i - 1, r_i + 1]` of
the first `m` cuts, `M_m` its mass for the end point law `δ_{(x,y)}` and
`ℓ_m = log M_m - log M_{m+1}`. Each `E[exp |ℓ_m|]` is bounded by `Removal.partRatio`
(`CutBounds.exp_log_ratio`), `M_0 = e^𝔉`, `M_k = cutMass` almost surely (identity part of
Lemma 8.7), and the logarithms telescope.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CutBounds

open CutsProof

/-- The middle half of `[c - 2, c + 2]` is `[c - 1, c + 1]`. -/
theorem middleHalf_cut (c : ℝ) : middleHalf (c - 2) (c + 2) = Icc (c - 1) (c + 1) := by
  ext w
  simp only [middleHalf, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The log ratios `ℓ_m` of the successive removals of the middle halves of the cuts,
and the bounds that make `log Ξ = ∑_m ℓ_m` (the proof of Lemma 8.7). -/
theorem log_xi_chain (h1 : Removal.partRatio.Stmt) (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d v : ℝ), Window C₀ d v → ∀ l : ℝ≥0∞, 8 ≤ l → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ), 1 ≤ k → ∀ r : Fin (k + 2) → ℝ, (∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) →
    ∀ x y : Plane, ∃ ℓ : ℕ → Ω → ℝ, (∀ m < k, Measurable (ℓ m)) ∧
      (∀ m < k, ∫⁻ ω, ENNReal.ofReal (Real.exp |ℓ m ω|) ∂P ≤ ENNReal.ofReal C) ∧
      ∀ᵐ ω ∂P, twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω -
          Real.log (cutMass η d v ξ r x y ω).toReal = ∑ m ∈ Finset.range k, ℓ m ω := by
  obtain ⟨C, hC, hrem⟩ := exp_log_ratio h1 η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hdl Ω mΩ P _ ξ hξ k hk r hr x y
  have hξw := hξ.toIsWhiteNoise
  have hr' := strictMono_times r hr
  have hmono := hr'.monotone
  have hst : r 0 + 2 ≤ r (Fin.last (k + 1)) := (hr 0).trans (hmono (Fin.le_last _))
  let c (i : Fin k) : ℝ := r i.castSucc.succ
  let S (m : ℕ) : Set ℝ := activeTimes r \ ⋃ (i : Fin k) (_ : i.val < m),
    middleHalf (c i - 2) (c i + 2)
  let M (m : ℕ) : Ω → ℝ≥0∞ := mass η d v ξ (S m) (r 0) (r (Fin.last (k + 1)))
    (Kernel.const Ω (Measure.dirac (x, y)))
  have hSm (m : ℕ) : MeasurableSet (S m) :=
    measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_Icc)
  have hSb (m : ℕ) : Bornology.IsBounded (S m) :=
    (Metric.isBounded_Icc (r 0 + 1) (r (Fin.last (k + 1)) - 1)).subset sdiff_subset
  have hSs (m : ℕ) (hm : m < k) :
      S (m + 1) = S m \ middleHalf (c ⟨m, hm⟩ - 2) (c ⟨m, hm⟩ + 2) := by
    ext w
    simp only [S, mem_sdiff, mem_iUnion, not_exists, exists_prop, not_and]
    constructor
    · rintro ⟨hw, hn⟩
      exact ⟨⟨hw, fun i hi => hn i (Nat.lt_succ_of_lt hi)⟩, hn ⟨m, hm⟩ (Nat.lt_succ_self m)⟩
    · rintro ⟨⟨hw, hn⟩, hn'⟩
      refine ⟨hw, fun i hi => ?_⟩
      by_cases him : i.val < m
      · exact hn i him
      · have : i = ⟨m, hm⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 hi) (not_lt.1 him))
        subst this
        exact hn'
  have hS0 : S 0 = Icc (r 0 + 1) (r (Fin.last (k + 1)) - 1) := by
    simp [S, activeTimes]
  have hSk : S k = Icc (r 0 + 1) (r (Fin.last (k + 1)) - 1) \
      ⋃ i : Fin k, Icc (r i.castSucc.succ - 1) (r i.castSucc.succ + 1) := by
    ext w
    simp only [S, activeTimes, mem_sdiff, mem_iUnion, exists_prop, middleHalf_cut, c]
    simp
  have hlt : r 0 < r (Fin.last (k + 1)) := by linarith
  have hcut (i : Fin k) : r 0 ≤ c i - 2 ∧ c i + 2 ≤ r (Fin.last (k + 1)) := by
    have h0 : r 0 ≤ r i.castSucc.castSucc := hmono (Fin.zero_le _)
    have h1 : r i.castSucc.castSucc + 2 ≤ r i.castSucc.succ := hr i.castSucc
    have h2 := hr i.succ
    have h3 : r i.succ.succ ≤ r (Fin.last (k + 1)) := hmono (Fin.le_last _)
    rw [← Fin.succ_castSucc] at h2
    constructor <;> simp only [c] <;> linarith
  refine ⟨fun m ω => Real.log (M m ω).toReal - Real.log (M (m + 1) ω).toReal, ?_, ?_, ?_⟩
  · intro m _
    have hA := (Rough.det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw (hSm m) hlt (x, y)).1
    have hB := (Rough.det_mass_facts (η := η) hw.d_pos hw.v_pos.le hdl hξw (hSm (m + 1)) hlt
      (x, y)).1
    exact (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hA)).sub
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hB))
  · intro m hm
    have key := hrem d v hw l hl8 hdl Ω P ξ hξ (S m) (r 0) (r (Fin.last (k + 1))) hlt (hSm m)
      (hSb m) x y (c ⟨m, hm⟩ - 2) (c ⟨m, hm⟩ + 2) (hcut ⟨m, hm⟩).1 (by linarith)
      (hcut ⟨m, hm⟩).2 (by linarith)
    simpa only [M, hSs m hm] using key
  · have hC := Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ω P ξ hξw
      (r 0) (r (Fin.last (k + 1))) hst
    have hid := (cutsJoins_partIdentity η d v l hw.d_pos hw.v_pos hdl Ω P ξ hξ k hk r hr x y).2.2.1
    filter_upwards [hC.1, hid] with ω h0 hk'
    have hM0 : M 0 ω = ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r 0)
        (r (Fin.last (k + 1))) x y ω)) := by
      simp only [M, hS0]
      exact h0 x y
    have hMk : M k ω = cutMass η d v ξ r x y ω := by
      simp only [M, hSk]
      exact hk'
    have hF : Real.log (M 0 ω).toReal = twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω := by
      rw [hM0, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    rw [Finset.sum_range_sub' (fun m => Real.log (M m ω).toReal) k, hF, hMk]

end KPZ.CutBounds
