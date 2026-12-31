module

public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Energy
public import YMFlow.M456.Proofs.TheoremD.Hess
public import YMFlow.M456.Proofs.TheoremD.Plaq
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Theorem D: the probabilities of the events `𝒜₁` (13:68) and `𝒜₂` (13:70)
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measure_union_le {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι) (A : ι → Set Ω)
    {b n : ℝ} (hb : 0 ≤ b) (hn : (I.card : ℝ) ≤ n) (h : ∀ i ∈ I, μ (A i) ≤ ENNReal.ofReal b) :
    μ (⋃ i ∈ I, A i) ≤ ENNReal.ofReal (n * b) := by
  refine (measure_biUnion_finset_le I A).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn hb)

/-- `𝒜₁`: a plaquette near the cube has `|U(p)| > t` (13:68). -/
theorem prob_A1 (F : Flow K) (m : ℕ) (hm : F.Def m) {cT CT κ lam t q : ℝ}
    (hT : Tail.Body F m hm cT CT) (hκ : 0 < κ) (ht : 0 < t)
    (hq : q ≤ cT * F.βs m * min (t ^ 2) (F.tau m hm * t)) (a : Pt (Torus (F.side m))) (s : ℕ) :
    F.law m hm {U : Field (Torus (F.side m)) (SU N) | ∃ x ∈ torusCube a s, ∃ p,
        κ * (M456.plaqVertDist x p : ℝ) ≤ lam ∧ t < absSU (hol U p)} ≤
      ENNReal.ofReal (((s : ℝ) + 1) ^ 4 * (plaqSum κ * Real.exp lam *
        (F.βs m ^ CT * Real.exp (-q)))) := by
  classical
  have hβ : 0 ≤ F.βs m := by linarith [(F.adm m hm).three_le]
  have hb : 0 ≤ F.βs m ^ CT * Real.exp (-q) := mul_nonneg (Real.rpow_nonneg hβ _) (Real.exp_pos _).le
  have hS := plaqSum_nonneg hκ
  have hsub : {U : Field (Torus (F.side m)) (SU N) | ∃ x ∈ torusCube a s, ∃ p,
      κ * (M456.plaqVertDist x p : ℝ) ≤ lam ∧ t < absSU (hol U p)} ⊆
      ⋃ x ∈ Finset.univ.filter fun x : Pt (Torus (F.side m)) => x ∈ torusCube a s,
        ⋃ p ∈ Finset.univ.filter fun p : Plaq (Torus (F.side m)) =>
          κ * (M456.plaqVertDist x p : ℝ) ≤ lam, {U : Field (Torus (F.side m)) (SU N) | t < absSU (hol U p)} := by
    rintro U ⟨x, hx, p, hp, hU⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨x, hx, p, hp, hU⟩
  refine (measure_mono hsub).trans (measure_union_le _ _ _ (mul_nonneg (by positivity) hb) ?_
    fun x _ => measure_union_le _ _ _ hb (card_near_le hκ x) fun p _ => (hT p t ht).trans ?_)
  · exact_mod_cast card_cube_le a s
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ _))
    exact Real.exp_le_exp.2 (neg_le_neg hq)

/-- Markov's inequality for one pair of basis vectors (13:70), with `L⁴`. -/
theorem prob_pair (F : Flow K) (m : ℕ) (hm : F.Def m) {C4 s0 : ℝ}
    (hC : SmoothEnergy.CoordBody F m hm (lieBasis N) 4 C4) (hs0 : 0 < s0) (a b : LinkIdx (F.side m) N) :
    F.law m hm {U : Field (Torus (F.side m)) (SU N) | s0 < |secondD (SmoothEnergy.gap F m hm) U a b|} ≤
      ENNReal.ofReal (s0⁻¹ ^ 4 * (|C4| * Real.exp (-(Real.log (F.βs m) ^ (4 : ℝ)))) ^ 4) := by
  obtain ⟨hmeas, hle⟩ := hC 2 (by norm_num) (by norm_num) ![a.1, b.1] ![a.2, b.2]
  simp_rw [← secondD_eq_coord] at hmeas hle
  set f := fun U => secondD (SmoothEnergy.gap F m hm) U a b
  set B : ℝ := |C4| * Real.exp (-(Real.log (F.βs m) ^ (4 : ℝ))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hle' : eLpNorm f (ENNReal.ofReal 4) (F.law m hm) ≤ ENNReal.ofReal B :=
    hle.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
  have hM := meas_ge_le_mul_pow_eLpNorm_enorm (μ := F.law m hm) (p := ENNReal.ofReal 4)
    (by simp) ENNReal.ofReal_ne_top hmeas (ε := ENNReal.ofReal s0) (by simpa using hs0)
    (fun h => absurd h ENNReal.ofReal_ne_top)
  have e4 : (ENNReal.ofReal 4).toReal = ((4 : ℕ) : ℝ) := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [e4, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ← ENNReal.ofReal_inv_of_pos hs0] at hM
  have hsub : {U : Field (Torus (F.side m)) (SU N) | s0 < |f U|} ⊆
      {U : Field (Torus (F.side m)) (SU N) | ENNReal.ofReal s0 ≤ ‖f U‖ₑ} := by
    intro U hU
    have hU' : s0 < |f U| := hU
    show ENNReal.ofReal s0 ≤ ‖f U‖ₑ
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hU'.le
  refine (measure_mono hsub).trans (hM.trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hB0]
  gcongr

/-- `𝒜₂`: an entry of the matrix of `Hess (H_m - S_m)` at internal links of the cube is large (13:70). -/
theorem prob_A2 (F : Flow K) (m : ℕ) (hm : F.Def m) {C4 s0 : ℝ}
    (hC : SmoothEnergy.CoordBody F m hm (lieBasis N) 4 C4) (hs0 : 0 < s0) (a : Pt (Torus (F.side m)))
    (s : ℕ) :
    F.law m hm {U : Field (Torus (F.side m)) (SU N) | ∃ i j : LinkIdx (F.side m) N, i.1 ∈ internalLinks (torusCube a s) ∧
        j.1 ∈ internalLinks (torusCube a s) ∧ s0 < |secondD (SmoothEnergy.gap F m hm) U i j|} ≤
      ENNReal.ofReal (((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) *
        (((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) *
          (s0⁻¹ ^ 4 * (|C4| * Real.exp (-(Real.log (F.βs m) ^ (4 : ℝ)))) ^ 4))) := by
  classical
  have hcard : ((Finset.univ.filter fun i : LinkIdx (F.side m) N =>
      i.1 ∈ internalLinks (torusCube a s)).card : ℝ) ≤ ((s : ℝ) + 1) ^ 4 * 4 * Fintype.card (LieIdx N) := by
    exact_mod_cast card_internal_le a s
  have hsub : {U : Field (Torus (F.side m)) (SU N) | ∃ i j : LinkIdx (F.side m) N, i.1 ∈ internalLinks (torusCube a s) ∧
      j.1 ∈ internalLinks (torusCube a s) ∧ s0 < |secondD (SmoothEnergy.gap F m hm) U i j|} ⊆
      ⋃ i ∈ Finset.univ.filter fun i : LinkIdx (F.side m) N => i.1 ∈ internalLinks (torusCube a s),
        ⋃ j ∈ Finset.univ.filter fun i : LinkIdx (F.side m) N => i.1 ∈ internalLinks (torusCube a s),
          {U : Field (Torus (F.side m)) (SU N) | s0 < |secondD (SmoothEnergy.gap F m hm) U i j|} := by
    rintro U ⟨i, j, hi, hj, hU⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨i, hi, j, hj, hU⟩
  exact (measure_mono hsub).trans (measure_union_le _ _ _ (by positivity) hcard
    fun i _ => measure_union_le _ _ _ (by positivity) hcard fun j _ => prob_pair F m hm hC hs0 i j)

end YMFlow.M456.Proofs.TheoremD
