module

public import KPZ.Proofs.Sec06.OneStep.WeightedInsertion
public import KPZ.Statements.Sec05.Interval
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.ProfileEven
import KPZ.Proofs.Sec05.Trial.Recursion
import KPZ.Proofs.Sec05.Trial.Temporal

/-!
The degree-by-degree weighted bound of Step 2 of the proof of Lemma 6.6.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.OneStep

open Trial

public theorem oneStep_cutoff_le {α : ℕ → ℝ} {M j : ℕ} (hα : 3 ≤ α j) (hM : 1 ≤ M) :
    trialCutoff α M j ≤ 1 / 8 := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hαm : 3 ≤ α j * M := hα.trans (le_mul_of_one_le_right (by linarith) hm)
  calc
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1 ^ 3)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    _ ≤ 1 / 8 := by
      have h := Real.add_one_le_exp 1
      have h' : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h₈ : (8 : ℝ) ≤ Real.exp 1 ^ 3 :=
        (show (8 : ℝ) = 2^3 by norm_num).trans_le h'
      simpa only [one_div] using (inv_le_inv₀ (by positivity : 0 < Real.exp 1 ^ 3)
        (by norm_num : (0 : ℝ) < 8)).mpr h₈

private theorem min_pair_le {a b k u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    min (k*u/a) (192*u/b) ≤ 2 * max k 192 * u * (a+b)⁻¹ := by
  let L := max k 192
  have hL : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 192).trans (le_max_right _ _)
  have he : 2 * L * u * (a+b)⁻¹ = (L*u) / ((a+b)/2) := by
    field_simp [show a+b ≠ 0 from (add_pos ha hb).ne']
  change _ ≤ 2 * L * u * (a+b)⁻¹
  rw [he]
  by_cases h : a ≤ b
  · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right k 192) hu) hb.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL hu) (by positivity) (by linarith)))
  · exact (min_le_left _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left k 192) hu) ha.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hL hu) (by positivity) (by linarith)))

public theorem profile_weighted_sup (η : Mollifier) (n : ℕ) (α : ℕ → ℝ)
    (hα : 3 ≤ α 0) (hmono : StrictMono α) :
    ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {M : ℕ}, 1 ≤ M → ∀ {s : ℝ}, 1 ≤ s →
      ∀ {f : (Fin n → Plane) → ℝ}, Measurable f → IsPeriodicTest l f →
        (∀ X, |f X| ≤ positionWeight l X) → ∀ c : ℕ,
          ∀ τ ∈ Icc (0 : ℝ) 1, ∀ X,
            |profileTrialTest η d l s (trialCutoff α M) f q τ c X| ≤
              C * (1+(M:ℝ))^q * positionWeight l X := by
  obtain ⟨A,hA,hprofile⟩ := profile_multiplier_bounds η
  intro q
  induction q with
  | zero =>
    let C := 1+n*(5+freeHeatBound)
    have hC : 0 ≤ C := by dsimp [C]; positivity [freeHeatBound_pos]
    refine ⟨C,hC,?_⟩
    intro d hd hd₁ l hl hlt M hM s hs f hf hfp hB c τ hτ X
    by_cases hc : c = 0
    · simp only [profileTrialTest, ite_eq_left hc, pow_zero, mul_one]
      exact transfer_weight_bound hl hlt hs (by linarith only [hτ.1])
        (by linarith only [hτ.2]) X hf hB
    · simp only [profileTrialTest, ite_eq_right hc, Pi.zero_apply, abs_zero, pow_zero, mul_one]
      exact mul_nonneg hC (positionWeight_nonneg _ _)
  | succ q ih =>
    obtain ⟨B,hB,hprev⟩ := ih
    let m := n+2*q
    let a := α q
    let J := insertionConstant m * B * (m+2)^2 * (2*max A 192) *
      (1+(m+2)*(5+freeHeatBound))
    have ha : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 3).trans
      (hα.trans (hmono.monotone (Nat.zero_le q)))
    have hJ : 0 ≤ J := by dsimp [J]; positivity [insertionConstant_nonneg m, freeHeatBound_pos]
    refine ⟨J*(1+2*a),by positivity,?_⟩
    intro d hd hd₁ l hl hlt M hM s hs f hf hfp hF c τ hτ Z
    let D := trialCutoff α M
    let E := D q
    let W := periodize l (trialProfile η d E)
    let f₀ := profileTrialTest η d l s D f q
    let f₁ (r : ℝ) := insertion W (f₀ r) c
    let G (r : ℝ) := freeTransfer l (s+r) (s+τ) (f₁ r)
    have hE : 0 < E := Real.exp_pos _
    have hE₁ : E ≤ 1/8 := oneStep_cutoff_le (hα.trans (hmono.monotone (Nat.zero_le q))) hM
    obtain ⟨hWm,hW,hMass⟩ := hprofile hd hd₁ hE hE₁ hl hlt
    have hMass' (x : Plane) : (∫⁻ y in cell l, ENNReal.ofReal (W (y-x))) ≤ ENNReal.ofReal 2 := by
      have hflip (y : Plane) : W (y-x) = W (x-y) := by
        rw [← neg_sub]
        exact periodized_trialProfile_even η d E l _
      simp_rw [hflip]
      simpa only [ENNReal.ofReal_ofNat] using hMass x
    have hfm (k : ℕ) : Measurable (Function.uncurry (fun r => f₀ r k)) :=
      (profile_measurable_periodic η hd hd₁ (zero_lt_one.trans_le hl) hlt s D
        (fun j => Real.exp_pos _) hf hfp q k).1
    have hf₁ : Measurable (Function.uncurry f₁) := measurable_insertion_param hWm hfm c
    have hG (Z : Fin (m+2) → Plane) : Measurable (fun r => freeTransfer l (s+r) (s+τ) (f₁ r) Z) :=
      (measurable_freeTransfer_param l (r := fun r => s+r) (t := fun _ => s+τ)
        (measurable_id.const_add s) measurable_const hf₁).comp
          (measurable_id.prodMk measurable_const)
    let L := J*(1+(M:ℝ))^q
    have hL₀ : 0 ≤ L := by dsimp [L]; positivity
    have hPoint (r : ℝ) (hr : r ∈ Ioo 0 τ) (Z : Fin (m+2) → Plane) :
        |freeTransfer l (s+r) (s+τ) (f₁ r) Z| ≤
          (L * positionWeight l Z) * (E^2+τ-r)⁻¹ := by
      have hR : 1 ≤ s+r := by linarith only [hs, hr.1]
      have hRT : s+r < s+τ := by linarith only [hr.2]
      have hGap : s+τ ≤ s+r+1 := by linarith only [hτ.2,hr.1]
      have hb₀ : 0 ≤ B * (1+(M:ℝ))^q := by positivity
      have h := transfer_weighted_insertion hl hlt hR hRT hGap hWm
        (fun k => Measurable.of_uncurry_left (hfm k)) c hb₀
        (by positivity : 0 ≤ A/E^2) (by norm_num : (0:ℝ) ≤ 2)
        (fun k Y => hprev hd hd₁ hl hlt hM hs hf hfp hF k r ⟨hr.1.le,hr.2.le.trans hτ.2⟩ Y)
        hW (by simpa only [ENNReal.ofReal_ofNat] using hMass) hMass' Z
      have hdiff : s+τ-(s+r) = τ-r := by ring
      rw [hdiff, show (96:ℝ)*2 = 192*1 by norm_num] at h
      have hmin := min_pair_le (k := A) (pow_pos hE 2) (sub_pos.mpr hr.2) (by norm_num : (0:ℝ) ≤ 1)
      simp only [mul_one] at hmin h
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin
          (show 0 ≤ insertionConstant m * (B * (1+(M:ℝ))^q) * (m+2)^2 by positivity [insertionConstant_nonneg m]))
        (show 0 ≤ (1+(m+2)*(5+freeHeatBound)) * positionWeight l Z by
          exact mul_nonneg (by positivity [freeHeatBound_pos]) (positionWeight_nonneg _ _))
      exact h.trans (hmul.trans_eq (by dsimp only [L, J]; ring))
    change |∫ r in (0:ℝ)..τ, G r Z| ≤ _
    have hh := duhamel_sup (X := Unit) (G := fun r _ => G r Z) (fun _ => hG Z)
      hτ.1 hτ.2 ha (Nat.cast_nonneg M) (mul_nonneg hL₀ (positionWeight_nonneg _ _))
      (fun r hr _ => hPoint r hr Z) ()
    have hlin : 1+2*a*M ≤ (1+2*a)*(1+(M:ℝ)) := by
      nlinarith only [ha, Nat.cast_nonneg (α := ℝ) M]
    exact hh.trans ((mul_le_mul_of_nonneg_left hlin
      (mul_nonneg hL₀ (positionWeight_nonneg _ _))).trans_eq (by dsimp only [L]; rw [pow_succ]; ring))

end KPZ.OneStep
