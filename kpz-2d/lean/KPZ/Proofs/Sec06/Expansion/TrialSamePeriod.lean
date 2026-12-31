module

public import KPZ.Proofs.Sec06.Expansion.TrialDomination
public import KPZ.Proofs.Sec06.Expansion.FutureComparison
import Mathlib.Data.Finset.Max
import KPZ.Proofs.Sec06.OneStep.WeightedProfile
import KPZ.Proofs.Sec06.OneStep.Normalize

/-! Uniform same-period bounds for the trial rows, including the
nonannular cutoff branch, for Step 5 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial OneStep

/-- All profiles at cutoff (e^{-alpha_q N}) are bounded by the same
scale factor, whichever branch of the trial profile is selected. -/
public theorem uniformTrialDomination (η : Mollifier) (mmax bmax K : ℕ) :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 1 ≤ C ∧
    ∀ {m q : ℕ}, m ≤ mmax → q ≤ K →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {d : ℝ}, 0 < d → d ≤ 1 →
    ∀ {s : ℝ}, 0 < s → ∀ {N : ℕ}, 1 ≤ N → ∀ (α : ℕ → ℝ) (αmax : ℝ),
      (∀ j, 3 ≤ α j) → 0 ≤ αmax → (∀ j < q, α j ≤ αmax) →
      ∀ {f : (Fin m → Plane) → ℝ}, Measurable f → IsPeriodicTest l f →
      ∀ U : ℝ, 0 < U → (∀ X, |f X| ≤ U) →
      ∀ τ ∈ Icc (0:ℝ) 1,
      let D (j : ℕ) := Real.exp (-(α j*N))
      let H := A₀ * Real.exp (2*αmax*N)
      (∀ b X, |profileTrialTest η d l s D f q τ b X| ≤ C*H^q*U) ∧
      ∀ b ≤ bmax, (∫ X, |profileTrialTest η d l s D f q τ b X| ∂freeTupleLaw (m+2*q) (s+τ)) ≤
        C*H^q*(∫ X, |f X| ∂freeTupleLaw m s) := by
  classical
  obtain ⟨B,hB,hprofile⟩ := profile_multiplier_bounds η
  let A₀ := max 1 B
  have hex (m : Fin (mmax+1)) (q : ℕ) := profileTrialTest_domination η m.val bmax q
  choose M hM hmain using hex
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin (mmax+1) × Fin (K+1) => M p.1 p.2.val) Finset.univ_nonempty
  refine ⟨A₀,M p.1 p.2.val,le_max_left _ _,hM p.1 p.2.val,?_⟩
  intro m q hm hq l hl hlt d hd hd₁ s hs N hN α αmax hα hαmax hmax f hf hfp U hU hfb τ hτ D H
  let i : Fin (mmax+1) := ⟨m,by omega⟩
  let j : Fin (K+1) := ⟨q,by omega⟩
  have hD (j : ℕ) : 0 < D j := Real.exp_pos _
  have hD₁ (j : ℕ) : D j ≤ 1/8 := oneStep_cutoff_le (hα j) hN
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_exp_iff.mpr (by positivity))
  have hW (j : ℕ) (hj : j < q) (x : Plane) :
      |periodize l (trialProfile η d (D j)) x| ≤ H := by
    obtain ⟨hpos,hb⟩ := (hprofile hd hd₁ (hD j) (hD₁ j) hl hlt).2.1 x
    rw [abs_of_nonneg hpos]
    refine hb.trans ?_
    have he : B/(D j)^2 = B*Real.exp (2*α j*N) := by
      simp only [D,← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
      ring_nf
    rw [he]
    exact mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmax j hj) (by norm_num)) (Nat.cast_nonneg N)))
      (Real.exp_pos _).le (by positivity)
  have hc := hp (i,j) (Finset.mem_univ _)
  obtain ⟨hSup,hL1⟩ := hmain i q hl hlt hd hd₁ hs D hD hD₁ H hH hW hf hfp U hU hfb τ hτ
  exact ⟨fun b X => (hSup b X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hU.le),
    fun b hb => (hL1 b hb).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (by positivity)) (integral_nonneg fun _ => abs_nonneg _))⟩

/-- A same-period comparison is an exact Gaussian domination estimate for
the difference of the two tests. -/
public theorem trialRowsClose_same (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {T : ℝ} (hT : 0 ≤ T)
    (D : ℕ → ℝ) (hD : ∀ j, D j ∈ Ioc (0:ℝ) 1) {m q r : ℕ} (C : ℝ)
    (h : ∀ {f : (Fin m → Plane) → ℝ}, Measurable f → IsPeriodicTest l f →
      ∀ U : ℝ, 0 < U → (∀ X, |f X| ≤ U) →
      (∀ X, |profileTrialTest η d l 1 D f q T r X| ≤ C*U) ∧
      (∫ X, |profileTrialTest η d l 1 D f q T r X| ∂freeTupleLaw (m+2*q) (1+T)) ≤
        C*(∫ X, |f X| ∂freeTupleLaw m 1)) :
    TrialRowsClose (n := m) (q := q) T l l
      (fun f Z => profileTrialTest η d l 1 D f q T r Z)
      (fun f Z => profileTrialTest η d l 1 D f q T r Z) C 0 := by
  intro f g hf hg hfp hgp U hU hfb hgb
  refine ⟨fun X => ⟨(h hf hfp U hU hfb).1 X,(h hg hgp U hU hgb).1 X⟩,?_⟩
  have hrepr := profileTrial_represented η hd hd₁ (zero_lt_one.trans_le hl) hlt one_pos hT D hD m q r
  let v (X) := f X-g X
  have hv : Measurable v := hf.sub hg
  have hvp : IsPeriodicTest l v := fun β hβ X => by dsimp only [v]; rw [hfp β hβ X,hgp β hβ X]
  have hvb (X) : |v X| ≤ U+U := (abs_sub _ _).trans (add_le_add (hfb X) (hgb X))
  have he (X) := represented_sub_test hrepr hf hg hfb hgb X
  simp only [mul_zero,add_zero]
  simp_rw [← he]
  exact (h hv hvp _ (add_pos hU hU) hvb).2

end KPZ.Expansion
