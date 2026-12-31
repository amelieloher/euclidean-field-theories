module

public import SigmaModel.Proofs.Bg.Kernels.Division.StripDivision
public import SigmaModel.Proofs.Bg.Kernels.Division.CauchyBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Coordinate division for the preliminary edge lift (EdgeLift, L869, L6793–L6797)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Filter Set
open scoped Topology

abbrev Momentum := Fin 2 → ℂ

noncomputable def forward (p : Momentum) (i : Fin 2) : ℂ :=
  Complex.exp (Complex.I * p i) - 1

theorem real_mem_strip {a : ℝ} (ha : 0 < a) (p : Fin 2 → ℝ) :
    (fun i => (p i : ℂ)) ∈ momentumStrip a := by
  intro i
  simpa using ha

theorem zero_mem_strip {a : ℝ} (ha : 0 < a) : (0 : Momentum) ∈ momentumStrip a := by
  intro i
  simpa using ha

private theorem strip_mono {a b : ℝ} (h : a ≤ b) :
    momentumStrip a ⊆ momentumStrip b :=
  fun _ hp i => (hp i).trans_le h

private theorem update_zero_mem {a : ℝ} {p : Momentum} (hp : p ∈ momentumStrip a)
    (ha : 0 < a) (i : Fin 2) : Function.update p i 0 ∈ momentumStrip a := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using ha
  · simpa [Function.update_of_ne h] using hp j

private theorem differentiable_update_zero (i : Fin 2) :
    Differentiable ℂ (fun p : Momentum => Function.update p i 0) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simpa [Function.update_of_ne h] using
      differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) j

private theorem restrict_symbol {a B : ℝ} (ha : 0 < a) {f : Momentum → ℂ}
    (hf : StripSymbol a B f) (i : Fin 2) :
    StripSymbol a B (fun p => f (Function.update p i 0)) := by
  refine ⟨?_, hf.2.1.comp (differentiable_update_zero i).differentiableOn
    (fun _ hp => update_zero_mem hp ha i), fun p hp => hf.2.2 _ (update_zero_mem hp ha i)⟩
  intro j p
  by_cases h : j = i
  · subst j
    simp
  · dsimp only
    rw [Function.update_comm h]
    simpa only [Function.update_of_ne h] using hf.1 j (Function.update p i 0)

theorem strip_sub {a B C : ℝ} {f g : Momentum → ℂ}
    (hf : StripSymbol a B f) (hg : StripSymbol a C g) :
    StripSymbol a (B + C) (fun p => f p - g p) :=
  ⟨fun i p => by dsimp only; rw [hf.1 i p, hg.1 i p], hf.2.1.sub hg.2.1,
    fun p hp => (norm_sub_le _ _).trans (add_le_add (hf.2.2 p hp) (hg.2.2 p hp))⟩

theorem strip_add {a B C : ℝ} {f g : Momentum → ℂ}
    (hf : StripSymbol a B f) (hg : StripSymbol a C g) :
    StripSymbol a (B + C) (fun p => f p + g p) :=
  ⟨fun i p => by dsimp only; rw [hf.1 i p, hg.1 i p], hf.2.1.add hg.2.1,
    fun p hp => (norm_add_le _ _).trans (add_le_add (hf.2.2 p hp) (hg.2.2 p hp))⟩

theorem strip_mono_bound {a b B C : ℝ} {f : Momentum → ℂ}
    (hf : StripSymbol a B f) (hab : b ≤ a) (hBC : B ≤ C) : StripSymbol b C f :=
  ⟨hf.1, hf.2.1.mono (strip_mono hab), fun p hp => (hf.2.2 p (strip_mono hab hp)).trans hBC⟩

private theorem forward_ne_zero_of_im_ne_zero (p : Momentum) (i : Fin 2)
    (hi : (p i).im ≠ 0) : forward p i ≠ 0 := by
  intro h
  have hexp := congrArg norm (sub_eq_zero.mp h)
  rw [Complex.norm_exp, norm_one] at hexp
  have hr : (Complex.I * p i).re = 0 := (Real.exp_eq_one_iff _).mp hexp
  simp [Complex.mul_re, hi] at hr

private theorem eventually_forward_ne_zero (p : Momentum) (i : Fin 2) :
    ∃ q : ℝ → Momentum, ContinuousAt q 0 ∧ q 0 = p ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), forward (q t) i ≠ 0 := by
  let q (t : ℝ) := Function.update p i (p i + (t : ℂ) * Complex.I)
  have hq : Continuous q := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [q, Function.update_self]
      fun_prop
    · simpa [q, Function.update_of_ne h] using (continuous_const : Continuous fun _ : ℝ => p j)
  refine ⟨q, hq.continuousAt, by simp [q], ?_⟩
  by_cases hi : (p i).im = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply forward_ne_zero_of_im_ne_zero
    simpa [q, Complex.mul_im, hi] using ht
  · have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (q t i).im ≠ 0 := by
      have hc : ContinuousAt (fun t => (q t i).im) 0 :=
        (Complex.continuous_im.comp ((continuous_apply i).comp hq)).continuousAt
      apply hc.eventually_ne
      simpa [q] using hi
    exact (hne.filter_mono nhdsWithin_le_nhds).mono
      (fun t ht => forward_ne_zero_of_im_ne_zero _ _ ht)

private theorem eq_of_where_forward_ne {a : ℝ} {p : Momentum} {g h : Momentum → ℂ}
    (hp : p ∈ momentumStrip a) (hgi : ContinuousAt g p) (hhi : ContinuousAt h p)
    (i : Fin 2) (heq : ∀ q ∈ momentumStrip a, forward q i ≠ 0 → g q = h q) :
    g p = h p := by
  obtain ⟨q, hq, hq0, hne⟩ := eventually_forward_ne_zero p i
  have ht : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 p) := hq0 ▸ hq.tendsto.mono_left nhdsWithin_le_nhds
  have hm := ht.eventually (KernelDivision.isOpen_momentumStrip a |>.mem_nhds hp)
  have he : (g ∘ q) =ᶠ[𝓝[≠] (0 : ℝ)] (h ∘ q) := by
    filter_upwards [hm, hne] with t htm htn using heq (q t) htm htn
  exact tendsto_nhds_unique ((hgi.tendsto.comp ht).congr' he) (hhi.tendsto.comp ht)

theorem division_unique {a : ℝ} {g h f : Momentum → ℂ} {i : Fin 2}
    (hg : ContinuousOn g (momentumStrip a)) (hh : ContinuousOn h (momentumStrip a))
    (hgf : ∀ p ∈ momentumStrip a, forward p i * g p = f p)
    (hhf : ∀ p ∈ momentumStrip a, forward p i * h p = f p) :
    Set.EqOn g h (momentumStrip a) := by
  intro p hp
  have hopen := KernelDivision.isOpen_momentumStrip a
  refine eq_of_where_forward_ne hp (hg.continuousAt (hopen.mem_nhds hp))
    (hh.continuousAt (hopen.mem_nhds hp)) i ?_
  intro q hq hn
  exact mul_left_cancel₀ hn ((hgf q hq).trans (hhf q hq).symm)

def anchored (i : Fin 2) (f : Momentum → ℂ) (p : Momentum) : ℂ :=
  f p - f (Function.update p i 0)

theorem exists_coordinateDivision (a b : ℝ) (hb : 0 < b) (hba : b < a) :
    ∃ (D : Fin 2 → (Momentum → ℂ) → Momentum → ℂ) (C : ℝ), 0 < C ∧
      (∀ i B f, 0 ≤ B → StripSymbol a B f →
        StripSymbol b (C * B) (D i f) ∧
          ∀ p ∈ momentumStrip b, forward p i * D i f p = anchored i f p) ∧
      ∀ i B f g, (∃ M, 0 ≤ M ∧ StripSymbol a M f) →
        (∃ M, 0 ≤ M ∧ StripSymbol a M g) → 0 ≤ B →
        StripSymbol a B (fun p => f p - g p) →
        StripSymbol b (C * B) (fun p => D i f p - D i g p) := by
  classical
  have ha := hb.trans hba
  obtain ⟨C, hC, hdiv⟩ := StripDivision.proof a b hb hba
  have he (i : Fin 2) (f : Momentum → ℂ) (hf : ∃ M, 0 ≤ M ∧ StripSymbol a M f) :
      ∃ g : Momentum → ℂ, (∃ M, StripSymbol b M g) ∧
        ∀ p ∈ momentumStrip b, forward p i * g p = anchored i f p := by
    obtain ⟨M, hM, hf⟩ := hf
    obtain ⟨g, hg, h⟩ := hdiv (M + M) (add_nonneg hM hM) i (anchored i f)
      (strip_sub hf (restrict_symbol ha hf i)) (fun p _ hp => by
        rw [anchored, ← hp, Function.update_eq_self, sub_self]
        exact hp.symm)
    exact ⟨g, ⟨_, hg⟩, h⟩
  let D (i : Fin 2) (f : Momentum → ℂ) :=
    if hf : ∃ M, 0 ≤ M ∧ StripSymbol a M f then (he i f hf).choose else 0
  have hD (i : Fin 2) (f : Momentum → ℂ) (hf : ∃ M, 0 ≤ M ∧ StripSymbol a M f) :
      (∃ M, StripSymbol b M (D i f)) ∧
        ∀ p ∈ momentumStrip b, forward p i * D i f p = anchored i f p := by
    simp only [D, dite_eq_left hf]
    exact (he i f hf).choose_spec
  have hbD (i : Fin 2) (B : ℝ) (f : Momentum → ℂ) (hB : 0 ≤ B)
      (hf : StripSymbol a B f) : StripSymbol b ((C * 2) * B) (D i f) := by
    obtain ⟨g, hg, h⟩ := hdiv (B + B) (add_nonneg hB hB) i (anchored i f)
      (strip_sub hf (restrict_symbol ha hf i)) (fun p _ hp => by
        rw [anchored, ← hp, Function.update_eq_self, sub_self]
        exact hp.symm)
    obtain ⟨⟨M, hM⟩, hh⟩ := hD i f ⟨B, hB, hf⟩
    have heq := division_unique hM.2.1.continuousOn hg.2.1.continuousOn hh h
    refine ⟨hM.1, hM.2.1, fun p hp => ?_⟩
    rw [heq hp, show C * 2 * B = C * (B + B) by ring]
    exact hg.2.2 p hp
  refine ⟨D, C * 2, by positivity, fun i B f hB hf =>
    ⟨hbD i B f hB hf, (hD i f ⟨B, hB, hf⟩).2⟩, ?_⟩
  intro i B f g hf hg hB hfg
  obtain ⟨⟨M, hM⟩, hDf⟩ := hD i f hf
  obtain ⟨⟨N, hN⟩, hDg⟩ := hD i g hg
  have hnew := hbD i B (fun p => f p - g p) hB hfg
  have hEq : ∀ p ∈ momentumStrip b,
      forward p i * (D i f p - D i g p) = anchored i (fun q => f q - g q) p := by
    intro p hp
    rw [mul_sub, hDf p hp, hDg p hp]
    unfold anchored
    ring
  have heq := division_unique (hM.2.1.sub hN.2.1).continuousOn hnew.2.1.continuousOn hEq
    (hD i (fun p => f p - g p) ⟨B, hB, hfg⟩).2
  refine ⟨(strip_sub hM hN).1, hM.2.1.sub hN.2.1, fun p hp => ?_⟩
  exact (congrArg norm (heq hp)).le.trans (hnew.2.2 p hp)

private def axisRestriction (f : Momentum → ℂ) (p : Momentum) : ℂ :=
  f (Function.update p 0 0)

theorem exists_divisionPair (a b : ℝ) (hb : 0 < b) (hba : b < a) :
    ∃ (D : (Momentum → ℂ) → Fin 2 → Momentum → ℂ) (C : ℝ), 0 < C ∧
      (∀ B f, 0 ≤ B → StripSymbol a B f →
        (∀ i, StripSymbol b (C * B) (D f i)) ∧
        ∀ p ∈ momentumStrip b, (∑ i, forward p i * D f i p) = f p - f 0) ∧
      ∀ B f g, (∃ M, 0 ≤ M ∧ StripSymbol a M f) →
        (∃ M, 0 ≤ M ∧ StripSymbol a M g) → 0 ≤ B →
        StripSymbol a B (fun p => f p - g p) →
        ∀ i, StripSymbol b (C * B) (fun p => D f i p - D g i p) := by
  obtain ⟨D, C, hC, hd, hdiff⟩ := exists_coordinateDivision a b hb hba
  have ha := hb.trans hba
  let P (f : Momentum → ℂ) (i : Fin 2) := if i = 0 then D 0 f else D 1 (axisRestriction f)
  refine ⟨P, C, hC, ?_, ?_⟩
  · intro B f hB hf
    have h0 := hd 0 B f hB hf
    have h1 := hd 1 B (axisRestriction f) hB (restrict_symbol ha hf 0)
    refine ⟨fun i => ?_, fun p hp => ?_⟩
    · fin_cases i
      · simpa [P] using h0.1
      · simpa [P] using h1.1
    · have hzero : Function.update (Function.update p (1 : Fin 2) 0) 0 0 = 0 := by
        ext i
        fin_cases i <;> simp
      rw [Fin.sum_univ_two]
      change forward p 0 * D 0 f p + forward p 1 * D 1 (axisRestriction f) p = _
      rw [h0.2 p hp, h1.2 p hp]
      simp only [anchored, axisRestriction, hzero]
      ring
  · intro B f g hf hg hB hfg i
    fin_cases i
    · simpa [P] using hdiff 0 B f g hf hg hB hfg
    · rcases hf with ⟨M, hM, hf⟩
      rcases hg with ⟨N, hN, hg⟩
      simpa [P] using hdiff 1 B (axisRestriction f) (axisRestriction g)
        ⟨M, hM, restrict_symbol ha hf 0⟩ ⟨N, hN, restrict_symbol ha hg 0⟩ hB
        (restrict_symbol ha hfg 0)

end SigmaModel.ObsEdgeLift
