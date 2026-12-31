module

public import KPZ.Proofs.Sec06.Expansion.FutureComparison
import KPZ.Proofs.Sec06.Expansion.Annular
import KPZ.Proofs.Sec06.Expansion.TrialComparison
import KPZ.Proofs.Sec06.OneStep.WeightedProfile
import KPZ.Proofs.Sec06.OneStep.Normalize

/-! The cutoff window of Step 4 of the proof of Theorem 6.4 implies equality of the
multipliers in the common central square and a uniform bound per insertion. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open OneStep

/-- At each fixed observation size and formal degree, the annular trial
comparison costs a common exponential factor for every insertion. -/
public theorem annularTrialRowsClose (η : Mollifier) (n bmax : ℕ) :
    ∃ γ A₀ : ℝ, 0 < γ ∧ 1 ≤ A₀ ∧ ∀ q : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
      Real.sqrt 2 ≤ min l.toReal L.toReal →
      ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 →
      ∀ {N : ℕ} (α : ℕ → ℝ) (αmax : ℝ),
      (∀ j, 3 ≤ α j) → 0 ≤ αmax → 1 ≤ N → (∀ j < q, α j ≤ αmax) →
      (∀ j < q, 2*d ≤ Real.exp (-(α j*N))) → (∀ j < q, 2*e ≤ Real.exp (-(α j*N))) →
      ∀ {T : ℝ}, T ∈ Icc 0 1 → ∀ b ≤ bmax,
      let D (j : ℕ) := Real.exp (-(α j*N))
      TrialRowsClose (n := n) (q := q) T l L
        (fun f Z => profileTrialTest η d l 1 D f q T b Z)
        (fun f Z => profileTrialTest η e L 1 D f q T b Z)
        (C * (A₀ * Real.exp (2*αmax*N))^q)
        (Real.exp (-γ*(min l.toReal L.toReal)^2)) := by
  obtain ⟨γ,hγ,htest⟩ := profileTrialTest_two_periods_L1 η n bmax
  obtain ⟨B,hB,hprofile⟩ := profile_multiplier_bounds η
  let A₀ := max 1 B
  refine ⟨γ,A₀,hγ,le_max_left _ _,?_⟩
  intro q
  obtain ⟨C,hC,hq⟩ := htest q
  refine ⟨C,hC,?_⟩
  intro l L hl hlt hL hLt hscale d e hd hd₁ he he₁ N α αmax hα hαmax hN hmax hdA heA T hT b hb D
  unfold TrialRowsClose
  intro f g hf hg hp hper U hU hbf hbg
  let z := min l.toReal L.toReal
  let A := A₀ * Real.exp (2*αmax*N)
  have hD (j : ℕ) : 0 < D j := Real.exp_pos _
  have hD₁ (j : ℕ) : D j ≤ 1/8 := oneStep_cutoff_le (hα j) hN
  have hA₁ : 1 ≤ A := (le_max_left (1:ℝ) B).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  have hbound (j : ℕ) (hj : j < q) :
      B / (D j)^2 ≤ A := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
    have hexp : B / (D j)^2 = B * Real.exp (2*α j*N) := by
      simp only [D, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [hexp]
    exact mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmax j hj) (by norm_num)) hn)) (by positivity) (by positivity)
  have hcut (j : ℕ) (hj : j < q) (x : Plane) :
      |periodize l (trialProfile η d (D j)) x| ≤ A ∧
        |periodize L (trialProfile η e (D j)) x| ≤ A := by
    obtain ⟨hpos,hb₁⟩ := (hprofile hd hd₁ (hD j) (hD₁ j) hl hlt).2.1 x
    obtain ⟨hpos',hb₂⟩ := (hprofile he he₁ (hD j) (hD₁ j) hL hLt).2.1 x
    rw [abs_of_nonneg hpos,abs_of_nonneg hpos']
    exact ⟨hb₁.trans (hbound j hj),hb₂.trans (hbound j hj)⟩
  have hl₁ : 1 ≤ l.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  have hL₁ : 1 ≤ L.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hLt.ne hL
  have heq (j : ℕ) (hj : j < q) (x : Plane) (hx : ‖x‖ ≤ z/2) :
      periodize l (trialProfile η d (D j)) x = periodize L (trialProfile η e (D j)) x := by
    rw [annularProfile_local η hl₁ (hD j) (hD₁ j) (hdA j hj)
      (hx.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))),
      annularProfile_local η hL₁ (hD j) (hD₁ j) (heA j hj)
      (hx.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))]
  obtain ⟨hSup,hL1⟩ := hq hl hlt hL hLt hscale hd hd₁ he he₁ D hD hD₁ A hA₁ hcut heq
    hf hg hp hper U hU hbf hbg T hT
  exact ⟨hSup b,hL1 b hb⟩

end KPZ.Expansion
