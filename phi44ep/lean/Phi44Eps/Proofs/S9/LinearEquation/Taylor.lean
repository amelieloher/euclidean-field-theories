module

public import Phi44Eps.Proofs.S9.LinearEquation.Truncate
public import Phi44Eps.Proofs.S9.LinearEquation.Localise
public import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S9.LinearEquation.PathData
import Phi44Eps.Proofs.S9.LinearEquation.Mean
import Phi44Eps.Proofs.S10.Calculus.Weights
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor's formula in the source

Paper `paper/phi44eps.tex`, Step 4 of the proof of Theorem 9.10 (lines 3298–3306). At a source with amplitudes at most `W` at the centres, `T_{ℓ,R}(f)[t]` differs from `T_{ℓ,R}(0)[t]` by at most `C_W` times an integral of
`(1+|b_{ℓ+1}-b_1|)^{1+40(ℓ+1)}` times the integrand of the norm of `T_{ℓ+1,R}`, over the centres `b` whose first `ℓ` points are close to the given ones (`value_le_taylor`). The formula is used for the truncated sources, for which the additional
test function has compact support.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearEq

open BackPath KernelNorm

variable {l : ℕ} {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ}

/-- The integral in the bound of the remainder. -/
@[expose] noncomputable def taylorInt (G : (Fin (l + 1) → Space) → ℝ≥0∞) (p : Fin l → Space) : ℝ≥0∞ :=
  ∫⁻ b : Fin (l + 1) → Space, near (fun i : Fin l => b i.castSucc) p * (ENNReal.ofReal ((1 + ‖b (Fin.last l) - b 0‖) ^ (1 + 40 * (l + 1))) * G b)

/-- The amplitudes at centres that are close to `p`. -/
private theorem amp_near_le (hl : 1 ≤ l) {f k : Space → ℝ} (hf : IsC2Source f) {P W : ℝ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hk : ∀ y, c2Amplitude k y ≤ 36 * P * c2Amplitude f y) {p : Fin l → Space} (hp : ∀ i, 1 + c2Amplitude f (p i) ≤ W)
    {b : Fin (l + 1) → Space} (hb : ∀ i : Fin l, ‖b i.castSucc - p i‖ ≤ 2) : 1 + maxAmp k b ≤ 109 * P * W * (1 + ‖b (Fin.last l) - b 0‖) := by
  set X := 1 + ‖b (Fin.last l) - b 0‖ with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (norm_nonneg _)
  have hPW : 1 ≤ P * W := one_le_mul_of_one_le_of_one_le hP hW
  have hPWX : 1 ≤ P * W * X := one_le_mul_of_one_le_of_one_le hPW hX1
  have key (i : Fin l) (y : Space) (hy : 1 + ‖y - p i‖ ≤ 3 * X) : c2Amplitude k y ≤ 108 * (P * W * X) := by
    have h1 := one_add_amplitude_shift hf y (p i)
    have h2 : 1 + c2Amplitude f y ≤ 3 * X * W := h1.trans (mul_le_mul hy (hp i) (by linarith [c2Amplitude_nonneg f (p i)]) (by positivity))
    calc _ ≤ 36 * P * c2Amplitude f y := hk y
      _ ≤ 36 * P * (3 * X * W) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h3 : maxAmp k b ≤ 108 * (P * W * X) := by
    refine maxAmp_le (by positivity) fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine key ⟨0, hl⟩ _ ?_
      have h4 := hb ⟨0, hl⟩
      have h5 : b (Fin.castSucc ⟨0, hl⟩) = b 0 := rfl
      rw [h5] at h4
      linarith [norm_sub_le_norm_sub_add_norm_sub (b (Fin.last l)) (b 0) (p ⟨0, hl⟩)]
    · exact key i _ (by linarith [hb i])
  linarith

/-- The value of `T_{ℓ+1,R}` with the truncated source as the last test function. -/
private theorem exists_next_order (hl : 1 ≤ l) (hl9 : l + 1 ≤ 9) {χ : Space → ℝ} (hχ : IsCutoffProfile χ) : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R : ℝ},
    JetSeriesIntegral.Stmt → ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam R → ∀ {f : Space → ℝ}, IsC2Source f → ∀ {p : Fin l → Space} {t : Fin l → Space → ℝ}, (∀ i, IsUnitTest (p i) (t i)) → ∀ {W : ℝ}, 1 ≤ W →
    (∀ i, 1 + c2Amplitude f (p i) ≤ W) → ∀ {s L : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ L →
    ENNReal.ofReal |twoLawForm ε N g lam O (l + 1) R (cutSource χ s L f) (Fin.snoc (α := fun _ => Space → ℝ) t (cutSource χ 1 L f))| ≤
      ENNReal.ofReal (C * W ^ (1 + 40 * (l + 1))) * taylorInt (formSup (twoLawForm ε N g lam O (l + 1) R)) p := by
  obtain ⟨ψ, P₀, hψ⟩ := exists_locProfile
  obtain ⟨P, hP1, hP0, hP⟩ := exists_profile_bound hχ
  have hP₀ := hψ.pos
  refine ⟨(36 * P₀) ^ l * (864 * P₀ * P) * (109 * P) ^ (40 * (l + 1)), by positivity, ?_⟩
  intro ε N g lam O R HJ hε H f hf p t ht W hW hp s L hs hL
  have hL0 := one_pos.trans_le hL
  set k := cutSource χ s L f with hk
  set k₁ := cutSource χ 1 L f with hk₁
  obtain ⟨hks, hka⟩ := cutSource_source hχ hP hs hL hf
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let p₀ : Space := p ⟨0, hl⟩
  have hf0 := c2Amplitude_nonneg f p₀
  -- the last test function
  let w : Space → ℝ := fun b => if ‖b‖ ≤ L * P + 1 then 72 * P * W * (1 + ‖b - p₀‖) else 0
  have hw0 (b : Space) : 0 ≤ w b := by simp only [w]; split_ifs <;> positivity
  have hw1 (b : Space) : w b ≤ 72 * P * W * (1 + ‖b - p₀‖) := by simp only [w]; split_ifs; exacts [le_rfl, by positivity]
  have hwm : Measurable w := Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const
  have hwj (b z : Space) (hz : ‖z - b‖ ≤ 1) : HasJet (w b) k₁ z := by
    simp only [w]
    split_ifs with hb
    · refine (cutSource_jet hχ hP h1 hL hf p₀ z).mono ?_
      have h2 : c2Amplitude f p₀ ≤ W := by linarith [hp ⟨0, hl⟩]
      have h3 : 1 + ‖z - p₀‖ ≤ 2 * (1 + ‖b - p₀‖) := by linarith [norm_sub_le_norm_sub_add_norm_sub z b p₀, norm_nonneg (b - p₀)]
      calc _ ≤ 36 * P * W * (2 * (1 + ‖b - p₀‖)) := by gcongr
        _ = _ := by ring
    · refine HasJet.of_eventually_zero ?_
      have h2 : L * P < ‖z‖ := by
        have := norm_sub_norm_le b z
        rw [norm_sub_rev] at this
        linarith [lt_of_not_ge hb]
      filter_upwards [(continuous_norm.tendsto z).eventually (eventually_gt_nhds h2)] with y hy using cutSource_eq_zero hP0 1 hL0 f hy
  obtain ⟨q', hq1, hq2, hq3⟩ := exists_tests hψ (cutSource_contDiff hχ 1 L hf.1) hwm hwj
  have hqt (i : Fin l) := exists_tests_unit hψ (ht i)
  choose q hqt1 hqt2 hqt3 using hqt
  let a : Fin l → Space → ℝ := fun i b => 4 * (9 * nearOne (p i) b) * P₀
  have hnear (c b : Space) : 0 ≤ nearOne c b ∧ nearOne c b ≤ 1 := by unfold nearOne; split_ifs <;> norm_num
  have hfam : IsFamily a q := by
    refine ⟨⟨36 * P₀ * Real.exp (2 + ∑ i, ‖p i‖), 1, one_pos, fun i => ?_⟩, fun i => ?_, hqt1, hqt2⟩
    · refine exp_bound_of_ball (by positivity) (fun b hb => ?_) fun b => ?_
      · have h2 : ‖p i‖ ≤ ∑ i, ‖p i‖ := single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
        have h3 : ¬‖b - p i‖ ≤ 2 := by
          intro h4
          have := norm_sub_norm_le b (p i)
          linarith
        simp only [a, nearOne, ite_eq_right h3]
        ring
      · have := hnear (p i) b
        rw [abs_of_nonneg (by have := this.1; positivity)]
        calc 4 * (9 * nearOne (p i) b) * P₀ = 36 * P₀ * nearOne (p i) b := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) this.2
    · exact (((measurable_nearOne (p i)).const_mul 9).const_mul 4).mul_const P₀
  have hfam' := hfam.snoc (a' := fun b => 4 * w b * P₀) ((hwm.const_mul 4).mul_const P₀) hq1 hq2
    ⟨_, 1, one_pos, exp_bound_of_ball (M := L * P + 1) (E := 4 * (72 * P * W * (1 + (L * P + 1 + ‖p₀‖))) * P₀) (by positivity) (fun b hb => by simp only [w, ite_eq_right (not_le.2 hb)]; ring) fun b => by
      rw [abs_of_nonneg (by have := hw0 b; positivity)]
      by_cases hb : ‖b‖ ≤ L * P + 1
      · have h2 := norm_sub_le b p₀
        simp only [w, ite_eq_left hb]
        gcongr
        linarith
      · simp only [w, ite_eq_right hb]
        rw [mul_zero, zero_mul]
        positivity⟩
  have hval := twoLawValue_bounded O HJ hε H (Nat.le_add_left 1 l) hl9 k hks _ _ hfam'
  rw [direction_snoc] at hval
  have hdir : (Fin.snoc (α := fun _ => Space → ℝ) (direction ε R a q) (fun x => ∫ b, 4 * w b * P₀ * scaled ε R (q' b) x) : Fin (l + 1) → Space → ℝ) = fun j => scaled ε R ((Fin.snoc (α := fun _ => Space → ℝ) t k₁ : Fin (l + 1) → Space → ℝ) j) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      exact (hq3 ε R).symm
    · simp only [Fin.snoc_castSucc]
      exact (hqt3 j ε R).symm
  rw [hdir, twoLawValue_scaled H O (Nat.le_add_left 1 l) hks fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      exact cutSource_compact hP0 1 hL0 f
    · rw [Fin.snoc_castSucc]
      exact unitTest_compact (ht j)] at hval
  refine hval.trans ?_
  rw [taylorInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have e1 : ∏ i : Fin l, ENNReal.ofReal |a i (b i.castSucc)| = ENNReal.ofReal (36 * P₀) ^ l * near (fun i : Fin l => b i.castSucc) p := by
    rw [← prod_nearOne]
    refine prod_congr rfl fun i _ => ?_
    rw [abs_of_nonneg (by have := (hnear (p i) (b i.castSucc)).1; simp only [a]; positivity)]
    congr 1
    simp only [a]
    ring
  rw [e1]
  by_cases hb : ∀ i : Fin l, ‖b i.castSucc - p i‖ ≤ 2
  swap
  · rw [near_eq_zero hb]
    simp
  rw [near_eq_one hb, mul_one, one_mul]
  set X := 1 + ‖b (Fin.last l) - b 0‖ with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (norm_nonneg _)
  have h5 : ENNReal.ofReal |4 * w (b (Fin.last l)) * P₀| ≤ ENNReal.ofReal (864 * P₀ * P * W * X) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (by have := hw0 (b (Fin.last l)); positivity)]
    have h6 : 1 + ‖b (Fin.last l) - p₀‖ ≤ 3 * X := by
      have h4 : ‖b 0 - p₀‖ ≤ 2 := hb ⟨0, hl⟩
      linarith [norm_sub_le_norm_sub_add_norm_sub (b (Fin.last l)) (b 0) p₀, norm_nonneg (b (Fin.last l) - b 0)]
    calc _ ≤ 4 * (72 * P * W * (3 * X)) * P₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hw1 _).trans ?_) (by norm_num)) hP₀.le
          exact mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h7 : amp k b ≤ ENNReal.ofReal ((109 * P * W * X) ^ (40 * (l + 1))) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [maxAmp_nonneg k b]) (amp_near_le hl hf hP1 hW hka hp hb) _)
  calc _ ≤ ENNReal.ofReal (36 * P₀) ^ l * ENNReal.ofReal (864 * P₀ * P * W * X) * (formSup (twoLawForm ε N g lam O (l + 1) R) b * ENNReal.ofReal ((109 * P * W * X) ^ (40 * (l + 1)))) := by gcongr
    _ = ENNReal.ofReal ((36 * P₀) ^ l * (864 * P₀ * P * W * X) * (109 * P * W * X) ^ (40 * (l + 1))) * formSup (twoLawForm ε N g lam O (l + 1) R) b := by
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 36 * P₀), ENNReal.ofReal_mul (p := (36 * P₀) ^ l * (864 * P₀ * P * W * X)) (by positivity), ENNReal.ofReal_mul (p := (36 * P₀) ^ l) (by positivity)]
        ring
    _ = _ := by
        rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) (formSup _ _), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [pow_add, pow_add, mul_pow (109 * P * W), mul_pow (109 * P)]
        ring

/-- **Taylor's formula at a source with bounded amplitudes.** -/
theorem value_le_taylor (hl : 1 ≤ l) (hl9 : l + 1 ≤ 9) : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R : ℝ}, JetSeriesIntegral.Stmt → ε ∈ Set.Icc (0 : ℝ) (1 / 5) →
    IsGoodLength ε N g lam R → ∀ {f : Space → ℝ}, IsC2Source f → ∀ {p : Fin l → Space} {t : Fin l → Space → ℝ}, (∀ i, IsUnitTest (p i) (t i)) → ∀ {W : ℝ}, 1 ≤ W → (∀ i, 1 + c2Amplitude f (p i) ≤ W) →
    ENNReal.ofReal |twoLawForm ε N g lam O l R f t| ≤ formNormZero (twoLawForm ε N g lam O l R) + ENNReal.ofReal (C * W ^ (1 + 40 * (l + 1))) * taylorInt (formSup (twoLawForm ε N g lam O (l + 1) R)) p := by
  obtain ⟨χ, hχ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨C, hC, key⟩ := exists_next_order hl hl9 hχ
  refine ⟨C, hC, ?_⟩
  intro ε N g lam O R HJ hε H f hf p t ht W hW hp
  obtain ⟨P, -, hP0, hP⟩ := exists_profile_bound hχ
  have htc (i : Fin l) := unitTest_compact (ht i)
  set J := ENNReal.ofReal (C * W ^ (1 + 40 * (l + 1))) * taylorInt (formSup (twoLawForm ε N g lam O (l + 1) R)) p with hJ
  rcases eq_or_ne J ⊤ with hJt | hJt
  · rw [hJt, add_top]
    exact le_top
  have hz : ENNReal.ofReal |twoLawForm ε N g lam O l R 0 t| ≤ formNormZero (twoLawForm ε N g lam O l R) := le_iSup_of_le p (le_iSup₂_of_le t ht le_rfl)
  have hL (L : ℝ) (hL : 1 ≤ L) : ENNReal.ofReal |twoLawForm ε N g lam O l R (cutSource χ 1 L f) t| ≤ formNormZero (twoLawForm ε N g lam O l R) + J := by
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => twoLawForm ε N g lam O l R (cutSource χ s L f) t)
      (f' := fun s => twoLawForm ε N g lam O (l + 1) R (cutSource χ s L f) (Fin.snoc (α := fun _ => Space → ℝ) t (cutSource χ 1 L f))) (C := J.toReal)
      (fun s hs => (hasDerivAt_cutSource O H hl (cutSource_compact hP0 1 (one_pos.trans_le hL) f) (fun s hs => (cutSource_source hχ hP hs hL hf).1) htc hs).hasDerivWithinAt)
      fun s hs => by
        rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hJt]
        exact key HJ hε H hf ht hW hp ⟨hs.1, hs.2.le⟩ hL
    have h2 : cutSource χ 0 L f = 0 := by funext z; simp [cutSource]
    rw [h2, Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hJt] at h1
    refine le_trans ?_ (add_le_add hz h1)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_add_le (twoLawForm ε N g lam O l R 0 t) (twoLawForm ε N g lam O l R (cutSource χ 1 L f) t - twoLawForm ε N g lam O l R 0 t)
    rwa [add_sub_cancel] at this
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_cutSource O H hχ hl hf htc).abs) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L h
  exact hL L h

end Phi44Eps.Proofs.LinearEq
