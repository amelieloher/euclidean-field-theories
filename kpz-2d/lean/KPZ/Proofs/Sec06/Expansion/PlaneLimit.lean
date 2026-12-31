module

public import KPZ.Proofs.Sec06.Expansion.VariationTests
import KPZ.Proofs.Foundations.TorusMeasures.VariationLimit
import KPZ.Proofs.Sec06.Expansion.Variation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Taking the cutoff and period limits together, Step 4 of the proof of Theorem 6.4.
A diagonal sequence of the finite-period limits suffices. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Expansion

/-- Cutoffs in the diagonal sequence, with the factor two from the
annular comparison window. -/
@[expose] public noncomputable def diagonalCutoff (α : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-α*((m:ℝ)+1))/2

/-- Periods in the diagonal sequence. -/
@[expose] public noncomputable def diagonalPeriod (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(m+3))

public theorem diagonalWindow {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    0 < diagonalCutoff α m ∧ diagonalCutoff α m ≤ 1 ∧
    1 ≤ diagonalPeriod m ∧ diagonalPeriod m < ⊤ ∧
    ∀ N ≤ m+1, 2 * diagonalCutoff α m ≤ Real.exp (-(α*N)) ∧
      (2:ℝ)^(N+2) ≤ (diagonalPeriod m).toReal := by
  have hh : Real.exp (-α*((m:ℝ)+1)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  have he : (2:ℝ)^(m+3) ≥ 1 := one_le_pow₀ (by norm_num)
  refine ⟨by unfold diagonalCutoff; positivity, ?_, ?_, ENNReal.ofReal_lt_top,?_⟩
  · exact (div_le_div_of_nonneg_right hh (by norm_num)).trans (by norm_num)
  · rw [diagonalPeriod,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal he
  · intro N hN
    rw [diagonalCutoff,show ∀ x : ℝ, 2*(x/2) = x by intro x; ring,diagonalPeriod,
      ENNReal.toReal_ofReal (by positivity)]
    have hN' : (N:ℝ) ≤ m+1 := by exact_mod_cast hN
    refine ⟨Real.exp_le_exp.mpr ?_,pow_le_pow_right₀ (by norm_num) (by omega)⟩
    rw [neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hN' hα

/-- A variation limit on the plane with a quantitative bound whenever the
available finite-length comparison window contains the truncation index. -/
public theorem planeLimit_of_windowComparison {n N₀ : ℕ} {α c C : ℝ}
    (hα : 0 ≤ α) (hc : 0 < c)
    (A : ℝ → ℝ≥0∞ → PositionMeasures n)
    (hA : ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      weightedVariation 1 (A d l) ≤ ENNReal.ofReal C)
    (hclose : ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 →
      ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
      ∀ N ≥ N₀, 2*d ≤ Real.exp (-(α*N)) → 2*e ≤ Real.exp (-(α*N)) →
      (2:ℝ)^(N+2) ≤ l.toReal → (2:ℝ)^(N+2) ≤ L.toReal →
      weightedVariation 1 (A d l - A e L) ≤ ENNReal.ofReal (C * Real.exp (-c*N))) :
    ∃ B : PositionMeasures n,
      Tendsto (fun m => weightedVariation 1 (A (diagonalCutoff α m) (diagonalPeriod m)-B))
        atTop (𝓝 0) ∧ weightedVariation 1 B ≤ ENNReal.ofReal C ∧
      ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      ∀ N ≥ N₀, 2*d ≤ Real.exp (-(α*N)) → (2:ℝ)^(N+2) ≤ l.toReal →
      weightedVariation 1 (A d l-B) ≤ ENNReal.ofReal (C * Real.exp (-c*N)) := by
  let x (m : ℕ) := A (diagonalCutoff α m) (diagonalPeriod m)
  have hx (m : ℕ) := diagonalWindow hα m
  have hP (N p q : ℕ) (hN : N₀ ≤ N) (hp : N ≤ p+1) (hq : N ≤ q+1) :
      weightedVariation 1 (x p-x q) ≤ ENNReal.ofReal (C*Real.exp (-c*N)) := by
    obtain ⟨hd,hd₁,hl,hlt,hp'⟩ := hx p
    obtain ⟨he,he₁,hL,hLt,hq'⟩ := hx q
    exact hclose hd hd₁ he he₁ hl hlt hL hLt N hN
      (hp' N hp).1 (hq' N hq).1 (hp' N hp).2 (hq' N hq).2
  have hlim : Tendsto (fun N : ℕ => C * Real.exp (-c*N)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc)).const_mul C
    simpa only [Function.comp_def,mul_zero,neg_mul,mul_comm c] using hh
  obtain ⟨B,hB⟩ := Foundations.signedMeasureVariationLimit _ x (fun ε hε => by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max N N₀,fun p q hp hq => ?_⟩
    rw [← ordinaryVariation_mass]
    exact (hP (max N N₀) p q (le_max_right _ _) (by omega) (by omega)).trans
      (ENNReal.ofReal_le_ofReal (hN _ (le_max_left _ _)).le))
  have hB' : Tendsto (fun m => weightedVariation 1 (x m-B)) atTop (𝓝 0) := by
    simpa only [ordinaryVariation_mass] using hB
  refine ⟨B,hB',?_,?_⟩
  · have hbnd : Tendsto (fun m => weightedVariation 1 (x m-B) + ENNReal.ofReal C)
        atTop (𝓝 (ENNReal.ofReal C)) := by simpa only [zero_add] using hB'.add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hbnd (Eventually.of_forall fun m => ?_)
    obtain ⟨hd,hd₁,hl,hlt,_⟩ := hx m
    rw [show B = (B-x m)+x m by abel]
    refine (weightedVariation_add 1 _ _).trans ?_
    have he : (B-x m)+x m = B := by abel
    simp only [he]
    rw [ordinaryVariation_comm (x m) B]
    exact add_le_add_right (hA hd hd₁ hl hlt) _
  · intro d hd hd₁ l hl hlt N hN hda hla
    have hbnd : Tendsto (fun m => ENNReal.ofReal (C*Real.exp (-c*N)) + weightedVariation 1 (x m-B))
        atTop (𝓝 (ENNReal.ofReal (C*Real.exp (-c*N)))) := by
      simpa only [add_zero] using tendsto_const_nhds.add hB'
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hbnd (eventually_atTop.2 ⟨N,fun m hm => ?_⟩)
    obtain ⟨he,he₁,hL,hLt,hw⟩ := hx m
    obtain ⟨hda',hla'⟩ := hw N (by omega)
    exact (ordinaryVariation_triangle _ (x m) _).trans
      (add_le_add_left (hclose hd hd₁ he he₁ hl hlt hL hLt N hN hda hda' hla hla') _)

end KPZ.Expansion
