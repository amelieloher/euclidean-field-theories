module

public import SigmaModel.Statements.Cal.Assembly
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Division of `CalScalarProduct`, P2:L5089–5108
The product is compared with the strength at a level that is deep enough for both the restart
bound of Section 9 and the spin means of Paper 1. A logarithmic number of steps moves the
comparison to every other level; at the finest levels the comparison starts at level zero, where
it is an identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

/-- Logarithmically many steps change the calibrated product by a relative error of the order of
the noise. The comparison level is deep, or it is the microscopic one. The inputs are the
one-step strengths and the linear growth in `Chain.ClockBounds`, and |1-z| ≤ C/b. P2:L5104–5108. -/
def CalProductLag.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ j : Fin (s.J+1), 0 < calProduct s z j ∧
      ∃ i : Fin (s.J+1), i ≤ j ∧ 0 < calProduct s z i ∧
        (i = 0 ∨ B*logScale (D.b i.val) ≤ depth i) ∧
        spinNoise (D.b i.val) ≤ C*spinNoise (D.b j.val) ∧
        |(calProduct s z j/(D.b j.val)^spinNu s.n 1) /
          (calProduct s z i/(D.b i.val)^spinNu s.n 1) - 1| ≤ C*spinNoise (D.b j.val)

/-- Second moment of the block spin relative to the product, at the levels with room above them.
The run from the end has controlled bonds after a logarithmic number of steps (`CalBonds`), so
`CalScalarRelative` applies to the restart at the level itself; v has unit length.
P2:L5089–5096. -/
def CalDeepNorm.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ i : Fin (s.J+1), B*logScale (D.b i.val) ≤ depth i → ∀ x,
      |euclidLp E.P 2 (fun v => v.X hs i x)/calProduct s z i - 1| ≤ C*spinNoise (D.b i.val)

/-- The same second moment relative to the strength, from `SpinMeanCloseness` of Paper 1. Only
the microscopic marginal of the run enters. The tower of Paper 1 is stopped at a strength fixed
by the rules, not at H; this makes the constant uniform in H. P2:L5097–5103. -/
def CalMeanNorm.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ B C : ℝ, 1 ≤ H₀ ∧ 0 < B ∧ 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ i : Fin (s.J+1), B*logScale (D.b i.val) ≤ depth i → ∀ x,
      |euclidLp E.P 2 (fun v => v.X hs i x)/(D.b i.val)^spinNu s.n 1 - 1| ≤
        C*spinNoise (D.b i.val)

private theorem quotient_close {N P b g C₂ C₃ : ℝ} (hP : 0 < P) (hb : 0 < b)
    (hsmall : C₂*g ≤ 1/2) (h2 : |N/P - 1| ≤ C₂*g) (h3 : |N/b - 1| ≤ C₃*g) :
    |P/b - 1| ≤ 2*(C₂+C₃)*g := by
  have hu : 1/2 ≤ N/P := by linarith [(abs_le.mp h2).1]
  have hupos : 0 < N/P := by linarith
  have he : P/b - 1 = ((N/b - 1) - (N/P - 1))/(N/P) := by
    have hN : N ≠ 0 := by rintro rfl; simp at hupos
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hupos, div_le_iff₀ hupos]
  have h4 : |(N/b - 1) - (N/P - 1)| ≤ C₃*g + C₂*g := (abs_sub _ _).trans (add_le_add h3 h2)
  have h5 : 0 ≤ (C₂+C₃)*g := by nlinarith [abs_nonneg (N/P - 1), abs_nonneg (N/b - 1)]
  nlinarith

private theorem product_close {d e g g' C₁ K : ℝ} (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hg' : 0 ≤ g')
    (he : 0 < e) (hg1 : g ≤ 1) (hgg : g ≤ C₁*g') (h1 : |d/e - 1| ≤ C₁*g') (h2 : |e - 1| ≤ K*g) :
    |d - 1| ≤ (C₁*(1+K) + K*C₁)*g' := by
  have h3 : d - 1 = (d/e - 1)*e + (e - 1) := by field_simp; ring
  have h4 : e ≤ 1 + K := by nlinarith [(abs_le.mp h2).2]
  rw [h3]
  calc |(d/e - 1)*e + (e - 1)| ≤ |d/e - 1| * e + |e - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos he]
    _ ≤ (C₁*g')*(1+K) + K*(C₁*g') := by
        refine add_le_add (mul_le_mul h1 h4 he.le (by positivity)) (h2.trans ?_)
        exact mul_le_mul_of_nonneg_left hgg hK
    _ = _ := by ring

/-- P2:L5089–5108: the calibration of the product. -/
theorem calScalarProduct_of (lag : CalProductLag.Stmt) (deep : CalDeepNorm.Stmt)
    (mean : CalMeanNorm.Stmt) : CalScalarProduct.Stmt := by
  unfold CalProductLag.Stmt at lag
  unfold CalDeepNorm.Stmt at deep
  unfold CalMeanNorm.Stmt at mean
  unfold CalScalarProduct.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and lag (Cal.forLargeRules_and deep mean))
  rintro r hr ⟨⟨H₁, hH₁, lag⟩, ⟨H₂, hH₂, deep⟩, H₃, B₃, C₃, hH₃, hB₃, hC₃, mean⟩
  have hCL : 0 < r.CL := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hr
    exact h
  refine ⟨max H₁ (max H₂ H₃), hH₁.trans (le_max_left _ _), fun b₀ Cz hb₀ hCz => ?_⟩
  obtain ⟨B₂, C₂, hB₂, hC₂, deep⟩ := deep b₀ Cz hb₀ hCz
  obtain ⟨C₁, hC₁, lag⟩ := lag b₀ Cz hb₀ hCz (B₂ + B₃ + 4*C₂^2*r.CL) (by positivity)
  refine ⟨C₁*(1+2*(C₂+C₃)) + 2*(C₂+C₃)*C₁, by positivity, fun s hs D hH E hE z hz j => ?_⟩
  obtain ⟨hj, i, -, hi, hdeep, hgg, hd⟩ := lag s hs D ((le_max_left _ _).trans hH) E hE z hz j
  refine ⟨hj, ?_⟩
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hs1 : (1:ℝ) ≤ s.H := (hH₁.trans (le_max_left _ _)).trans hH
  have hb : ∀ k : Fin (s.J+1), 1 ≤ D.b k.val := fun k =>
    hs1.trans (hclock.2.2.1 k.val (Nat.lt_succ_iff.mp k.isLt))
  have hbi : 0 < D.b i.val := lt_of_lt_of_le one_pos (hb i)
  have hnoise : ∀ k : Fin (s.J+1), 0 ≤ spinNoise (D.b k.val) ∧ spinNoise (D.b k.val) ≤ 1 :=
    fun k => ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hb k))⟩
  have hpow : 0 < (D.b i.val)^spinNu s.n 1 := Real.rpow_pos_of_pos hbi _
  refine product_close (e := calProduct s z i/(D.b i.val)^spinNu s.n 1) (g := spinNoise (D.b i.val))
    (by positivity) hC₁.le (hnoise j).1 (div_pos hi hpow) (hnoise i).2 hgg hd ?_
  rcases hdeep with h0 | hdeep
  · subst h0
    have hβ : D.b ((0 : Fin (s.J+1)).val : ℕ) = s.β := by simpa using hclock.1.2.1
    have hone : calProduct s z 0/(D.b ((0 : Fin (s.J+1)).val : ℕ))^spinNu s.n 1 = 1 := by
      rw [hβ] at hpow ⊢
      simp [calProduct, hpow.ne']
    rw [hone, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (hnoise 0).1
  · have hlog : 1 ≤ logScale (D.b i.val) := by
      rw [logScale, Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9, hb i]
    have hK : 0 ≤ 4*C₂^2*r.CL := by positivity
    have h2 : B₂*logScale (D.b i.val) ≤ depth i := by nlinarith
    have h3 : B₃*logScale (D.b i.val) ≤ depth i := by nlinarith
    have h4 : 4*C₂^2*r.CL ≤ depth i := by nlinarith
    have hlow : ((depth i : ℕ) : ℝ) ≤ r.CL*D.b i.val := by
      have h := (hclock.2.2.2.2.1 i.val (Nat.lt_succ_iff.mp i.isLt)).2.1
      rw [div_le_iff₀ hCL] at h
      have : (depth i : ℕ) = s.J - i.val := rfl
      rw [this]; linarith
    have hbig : (2*C₂)^2 ≤ D.b i.val := by
      have : r.CL*(2*C₂)^2 ≤ r.CL*D.b i.val := by linarith
      exact le_of_mul_le_mul_left this hCL
    have hsmall : C₂*spinNoise (D.b i.val) ≤ 1/2 := by
      have hsq : 2*C₂ ≤ Real.sqrt (D.b i.val) := Real.le_sqrt_of_sq_le hbig
      have hpos : 0 < Real.sqrt (D.b i.val) := Real.sqrt_pos.mpr hbi
      rw [spinNoise, ← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    let _ := s.levelNeZero hs true i
    let x : s.LevelSite true i := (0, 0)
    exact quotient_close hi hpow hsmall
      (deep s hs D (((le_max_left _ _).trans (le_max_right _ _)).trans hH) E hE z hz i h2 x)
      (mean s hs D (((le_max_right _ _).trans (le_max_right _ _)).trans hH) E hE i h3 x)

end SigmaModel
