module

public import KPZ.Proofs.Foundations.FeynmanKacRegularity.Representation
import KPZ.Proofs.Foundations.FeynmanKacRegularity.ParameterIntegral
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Terminal derivatives of the bridge expectation

The terminal point enters the rescaled bridge affinely with coefficient in
`[0, 1]`. Integrate the spatial Taylor coefficients first over the unit
interval, then over the standard bridge law.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace KPZ.Foundations.FeynmanKacRegularity

variable {n : ℕ}

private noncomputable def coefficient (θ : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one θ : Set.Icc (0 : ℝ) 1).val

private theorem abs_coefficient_le (θ : ℝ) : |coefficient θ| ≤ 1 := by
  unfold coefficient
  rw [abs_of_nonneg (Set.projIcc 0 1 zero_le_one θ).property.1]
  exact (Set.projIcc 0 1 zero_le_one θ).property.2

private theorem position_eq_add (t : ℝ) (x y : Config n) (b : Bridges n) (θ : ℝ) :
    position t x y b θ = position t x 0 b θ + coefficient θ • y := by
  simp only [position, coefficient, sub_eq_add_neg, smul_add, zero_add]
  abel

private theorem contDiff_position (t : ℝ) (x : Config n) (b : Bridges n) (θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => position t x y b θ) := by
  have h : (fun y => position t x y b θ) =
      fun y => position t x 0 b θ + coefficient θ • y := funext fun y => position_eq_add t x y b θ
  rw [h]
  exact contDiff_const.add (contDiff_id.const_smul _)

private theorem iteratedFDeriv_position_comp {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (j : ℕ) (t : ℝ) (x y : Config n)
    (b : Bridges n) (θ : ℝ) :
    iteratedFDeriv ℝ j (fun z => V (position t x z b θ)) y =
      coefficient θ ^ j • iteratedFDeriv ℝ j V (position t x y b θ) := by
  let c := position t x 0 b θ
  have hc : ContDiff ℝ (j : ℕ∞ω) (fun z => V (c + z)) :=
    (hV.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have h (z : Config n) : position t x z b θ = c + coefficient θ • z :=
    position_eq_add t x z b θ
  have hf : (fun z => V (position t x z b θ)) =
      fun z => V (c + coefficient θ • z) := funext fun z => congrArg V (h z)
  rw [hf, h y]
  change iteratedFDeriv ℝ j (fun z => (fun w => V (c + w)) (coefficient θ • z)) y = _
  rw [iteratedFDeriv_comp_const_smul _ hc]
  dsimp only
  rw [iteratedFDeriv_comp_add_left]

private theorem continuous_position_coefficients {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (j : ℕ) :
    Continuous (fun q : (FeynmanKac.Params n × Bridges n) × ℝ =>
      iteratedFDeriv ℝ j (fun y => V (position q.1.1.1 q.1.1.2.1 y q.1.2 q.2)) q.1.1.2.2) := by
  simp_rw [iteratedFDeriv_position_comp hV]
  have hc : Continuous coefficient :=
    continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))
  exact ((hc.comp continuous_snd).pow j).smul
    ((hV.continuous_iteratedFDeriv (by simp)).comp (continuous_position n))

private theorem norm_position_coefficient {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (j : ℕ) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (t : ℝ) (x y : Config n) (b : Bridges n) (θ : ℝ) :
    ‖iteratedFDeriv ℝ j (fun z => V (position t x z b θ)) y‖ ≤ M := by
  rw [iteratedFDeriv_position_comp hV, norm_smul, norm_pow, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_coefficient_le θ)))
    |>.trans (hM _)

private theorem position_integral_series {V : Config n → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (t : ℝ) (x : Config n) (b : Bridges n) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun y => ∫ θ, V (position t x y b θ) ∂timeLaw)
      (fun y j => ∫ θ, iteratedFDeriv ℝ j (fun z => V (position t x z b θ)) y ∂timeLaw) := by
  apply integral_hasFTaylorSeries
  · exact fun θ => hV.comp (contDiff_position t x b θ)
  · intro j y
    have hc : Continuous (fun θ =>
        iteratedFDeriv ℝ j (fun z => V (position t x z b θ)) y) :=
      (continuous_position_coefficients hV j).comp
        ((continuous_const (y := (((t, x, y) : FeynmanKac.Params n), b))).prodMk continuous_id)
    exact hc.aestronglyMeasurable
  · intro j
    obtain ⟨M, hM⟩ := hB j
    exact ⟨M, fun y θ => norm_position_coefficient hV j hM t x y b θ⟩

private theorem contDiff_action_y {V : Config n → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (t : ℝ) (x : Config n) (b : Bridges n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => action V t x y b) :=
  (position_integral_series hV hB t x b).contDiff.const_smul t

private theorem iteratedFDeriv_action_y {V : Config n → ℝ} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (j : ℕ) (t : ℝ) (x y : Config n) (b : Bridges n) :
    iteratedFDeriv ℝ j (fun z => action V t x z b) y =
      t • ∫ θ, iteratedFDeriv ℝ j (fun z => V (position t x z b θ)) y ∂timeLaw := by
  let h := position_integral_series hV hB t x b
  change iteratedFDeriv ℝ j (t • fun z => ∫ θ, V (position t x z b θ) ∂timeLaw) y = _
  rw [iteratedFDeriv_const_smul_apply (h.contDiff.contDiffAt.of_le (by simp)),
    ← h.eq_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ (⊤ : ℕ∞)) y]

private theorem continuous_action_coefficients {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M) (j : ℕ) :
    Continuous (fun q : FeynmanKac.Params n × Bridges n =>
      iteratedFDeriv ℝ j (fun z => action V q.1.1 q.1.2.1 z q.2) q.1.2.2) := by
  simp_rw [iteratedFDeriv_action_y hV hB]
  apply (continuous_fst.comp continuous_fst).smul
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hc := continuous_position_coefficients hV j
  obtain ⟨M, hM⟩ := hB j
  apply tendsto_integral_filter_of_norm_le_const
  · refine Eventually.of_forall fun p => ?_
    have h := hc.comp (continuous_const.prodMk continuous_id (f := fun _ : ℝ => p))
    exact h.aestronglyMeasurable
  · exact ⟨M, Eventually.of_forall fun p => ae_of_all _ fun θ =>
      norm_position_coefficient hV j hM p.1.1 p.1.2.1 p.1.2.2 p.2 θ⟩
  · refine ae_of_all _ fun θ => ?_
    have h := hc.comp (continuous_id.prodMk (continuous_const (y := θ)))
    exact h.continuousAt

private theorem norm_action_coefficient {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (j : ℕ) {M : ℝ} (hM : ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (t : ℝ) (x y : Config n) (b : Bridges n) :
    ‖iteratedFDeriv ℝ j (fun z => action V t x z b) y‖ ≤ |t| * M := by
  rw [iteratedFDeriv_action_y hV hB, norm_smul, Real.norm_eq_abs]
  have hμ : timeLaw.real univ = 1 := by simp [Measure.real, Real.volume_Ioc]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [hμ, mul_one] using (norm_integral_le_of_norm_le_const (μ := timeLaw)
      (ae_of_all _ fun θ => norm_position_coefficient hV j hM t x y b θ))) (abs_nonneg _)

private theorem continuous_exp_coefficients {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M) (j : ℕ) :
    Continuous (fun q : FeynmanKac.Params n × Bridges n => iteratedFDeriv ℝ j
      (fun z => Real.exp (action V q.1.1 q.1.2.1 z q.2)) q.1.2.2) := by
  obtain ⟨M, hM⟩ := hB 0
  simp only [norm_iteratedFDeriv_zero] at hM
  have ha := continuous_action hV.continuous hM
  have he (q : FeynmanKac.Params n × Bridges n) :
      iteratedFDeriv ℝ j (Real.exp ∘ fun z => action V q.1.1 q.1.2.1 z q.2) q.1.2.2 =
        (ftaylorSeries ℝ Real.exp (action V q.1.1 q.1.2.1 q.1.2.2 q.2)).taylorComp
          (ftaylorSeries ℝ (fun z => action V q.1.1 q.1.2.1 z q.2) q.1.2.2) j :=
    iteratedFDeriv_comp (n := (⊤ : ℕ∞)) Real.contDiff_exp.contDiffAt
      (contDiff_action_y hV hB _ _ _).contDiffAt (by simp)
  simp_rw [show ∀ q : FeynmanKac.Params n × Bridges n, (fun z =>
      Real.exp (action V q.1.1 q.1.2.1 z q.2)) = Real.exp ∘ fun z =>
        action V q.1.1 q.1.2.1 z q.2 from fun _ => rfl, he]
  unfold FormalMultilinearSeries.taylorComp
  apply continuous_finsetSum _ fun c _ => ?_
  let B := c.compAlongOrderedFinpartitionL ℝ (Config n) ℝ ℝ
  change Continuous ((fun p => B p.1 p.2) ∘
    (fun q : FeynmanKac.Params n × Bridges n =>
      (iteratedFDeriv ℝ c.length Real.exp (action V q.1.1 q.1.2.1 q.1.2.2 q.2),
        fun m => iteratedFDeriv ℝ (c.partSize m) (fun z => action V q.1.1 q.1.2.1 z q.2) q.1.2.2)))
  exact B.continuous_uncurry_of_multilinear.comp
    (((Real.contDiff_exp (n := ⊤)).continuous_iteratedFDeriv (by simp)).comp ha |>.prodMk
      (continuous_pi fun m => continuous_action_coefficients hV hB (c.partSize m)))

private theorem exp_coefficients_bounded {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M) (j : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ t, |t| ≤ T → ∀ x y b,
      ‖iteratedFDeriv ℝ j (fun z => Real.exp (action V t x z b)) y‖ ≤ C := by
  choose M hM using (show ∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k V z‖ ≤ M from hB)
  have hM₀ (k : ℕ) : 0 ≤ M k := (norm_nonneg _).trans (hM k 0)
  let D : ℝ := 1 + |T| * ∑ k ∈ Finset.range (j + 1), M k
  have hD : 1 ≤ D := le_add_of_nonneg_right
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ => hM₀ k))
  have he := Real.contDiff_exp (n := (⊤ : ℕ∞))
  refine ⟨j.factorial * Real.exp (|T| * M 0) * D ^ j, fun t ht x y b => ?_⟩
  change ‖iteratedFDeriv ℝ j (Real.exp ∘ fun z => action V t x z b) y‖ ≤ _
  apply norm_iteratedFDeriv_comp_le he (contDiff_action_y hV hB _ _ _) (by simp) y
  · intro k _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      action V t x y b ≤ ‖action V t x y b‖ := le_abs_self _
      _ ≤ |t| * M 0 := norm_action_le (by simpa only [norm_iteratedFDeriv_zero] using hM 0) _ _ _ _
      _ ≤ |T| * M 0 := mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _)) (hM₀ 0)
  · intro k hk hkj
    calc
      _ ≤ |t| * M k := norm_action_coefficient hV hB k (hM k) _ _ _ _
      _ ≤ |T| * ∑ l ∈ Finset.range (j + 1), M l :=
        mul_le_mul (ht.trans (le_abs_self _))
          (Finset.single_le_sum (fun l _ => hM₀ l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)))
          (hM₀ k) (abs_nonneg _)
      _ ≤ D := le_add_of_nonneg_left zero_le_one
      _ ≤ D ^ k := by simpa only [pow_one] using pow_le_pow_right₀ hD hk

public theorem ratio_spatial_series {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (t : ℝ) (x : Config n) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (ratio V t x)
      (fun y j => ∫ b, iteratedFDeriv ℝ j (fun z => Real.exp (action V t x z b)) y ∂bridgeLaw n) := by
  apply integral_hasFTaylorSeries
  · exact fun b => Real.contDiff_exp.comp (contDiff_action_y hV hB t x b)
  · intro j y
    exact ((continuous_exp_coefficients hV hB j).comp
      ((continuous_const (y := ((t, x, y) : FeynmanKac.Params n))).prodMk
        continuous_id)).aestronglyMeasurable
  · intro j
    obtain ⟨C, hC⟩ := exp_coefficients_bounded hV hB j |t|
    exact ⟨C, hC t le_rfl x⟩

public theorem ratio_spatial_bound {V : Config n → ℝ}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ j V z‖ ≤ M)
    (j : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ t, |t| ≤ T → ∀ x y, ‖iteratedFDeriv ℝ j (ratio V t x) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := exp_coefficients_bounded hV hB j T
  refine ⟨C, fun t ht x y => ?_⟩
  rw [← (ratio_spatial_series hV hB t x).eq_iteratedFDeriv
    (by simp : (j : ℕ∞ω) ≤ (⊤ : ℕ∞)) y]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := bridgeLaw n) (ae_of_all _ (hC t ht x y)))

end KPZ.Foundations.FeynmanKacRegularity
