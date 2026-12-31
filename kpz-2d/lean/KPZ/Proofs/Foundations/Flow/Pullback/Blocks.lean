module

public import KPZ.Proofs.Foundations.Flow.Pullback.Heights
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.Independence.Integration

/-!
# Shared unit intervals contract periodic trajectories

After the first shared unit interval the oscillation
of each output is bounded by the smoothing envelope. Subsequent unit intervals
multiply the discrepancy by independent factors.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Pullback

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
private theorem sigma_mono {I J : Set ℝ} (h : I ⊆ J) :
    noiseSigma ξ (I ×ˢ univ) ≤ noiseSigma ξ (J ×ˢ univ) := by
  apply iSup₂_le
  intro f hf
  exact le_iSup_of_le f (le_iSup_of_le
    (hf.mono fun _ hz hmem => hz (fun hx => hmem ⟨h hx.1, hx.2⟩)) le_rfl)

theorem time_indep [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P) (t : ℝ) :
    Indep (noiseSigma ξ (Iic t ×ˢ univ)) (noiseSigma ξ (Ici t ×ˢ univ)) P := by
  let S : Bool → Set (ℝ × Plane) := fun b =>
    (if b then Ici t else Iic t) ×ˢ univ
  have hn : spaceTimeMeasure l (({t} : Set ℝ) ×ˢ (univ : Set Plane)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (Measure.restrict_le_self _).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hi : spaceTimeMeasure l (S false ∩ S true) = 0 := by
    apply measure_mono_null _ hn
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨le_antisymm hx.1 hy.1, trivial⟩
  apply (noiseIndependence l Ω P ξ hξ S ?_).indep Bool.false_ne_true
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact hi
  · rwa [inter_comm]
  · exact (hij rfl).elim

theorem slab_measurable {I : Set ℝ} (hξ : IsWhiteNoise l ξ P) {E : Type*}
    [MeasurableSpace E] {G : Ω → E} (hG : Measurable[noiseSigma ξ (I ×ˢ univ)] G) :
    Measurable G :=
  hG.mono (Regional.noiseSigma_le hξ) le_rfl

omit [MeasurableSpace Ω] in
theorem slab_to_past {s t : ℝ} {E : Type*} [MeasurableSpace E] {G : Ω → E}
    (hG : Measurable[noiseSigma ξ (Icc s t ×ˢ univ)] G) :
    Measurable[noiseSigma ξ (Iic t ×ˢ univ)] G :=
  hG.mono (sigma_mono fun _ hx => hx.2) le_rfl

omit [MeasurableSpace Ω] in
private theorem slab_to_future {s t : ℝ} {E : Type*} [MeasurableSpace E] {G : Ω → E}
    (hG : Measurable[noiseSigma ξ (Icc s t ×ˢ univ)] G) :
    Measurable[noiseSigma ξ (Ici s ×ˢ univ)] G :=
  hG.mono (sigma_mono fun _ hx => hx.1) le_rfl

variable {η : Mollifier} {d v : ℝ}

theorem shared_blocks [IsProbabilityMeasure P] (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ (M q : ℝ≥0∞), M < ⊤ ∧ q < 1 ∧ ∀ (a : ℝ) (n : ℕ),
      ∃ B : Ω → ℝ≥0∞, Measurable[noiseSigma ξ (Iic (a + (n : ℝ) + 1) ×ˢ univ)] B ∧
        (∫⁻ ω, B ω ∂P) ≤ M * q ^ n ∧
        ∀ᵐ ω ∂P, ∀ f g : Height, IsPeriodic l f → IsPeriodic l g →
          ENNReal.ofReal (osc (flow η d v ξ a (a + (n : ℝ) + 1) f ω -
            flow η d v ξ a (a + (n : ℝ) + 1) g ω)) ≤ B ω := by
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  obtain ⟨C, q, hq, hs⟩ := h2 η d l hd hdl hlt 0 1 v one_pos
  have hs (s : ℝ) := hs v hv le_rfl Ω P ξ hξ s (s + 1)
    (by linarith : 1 ≤ s + 1 - s) (by linarith : s + 1 - s ≤ 1)
  refine ⟨2 * ENNReal.ofReal (C 1), ENNReal.ofReal q,
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,
    ?_, ?_⟩
  · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hq
  intro a n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
    rw [show a + ((0 : ℕ) : ℝ) + 1 = a + 1 by simp]
    obtain ⟨A, _, hA, _, _, _, hE, hstep⟩ := hs a
    refine ⟨fun ω => 2 * ENNReal.ofReal (Real.exp (A ω)),
      measurable_const.mul (slab_to_past hA).exp.ennreal_ofReal, ?_, ?_⟩
    · rw [lintegral_const_mul _ (slab_measurable hξ.toIsWhiteNoise hA).exp.ennreal_ofReal]
      apply mul_le_mul' le_rfl
      simpa only [Nat.cast_one, one_mul] using hE 1
    · filter_upwards [hstep, (h1 η d v l hd hv hdl hlt Ω P ξ hξ a (a + 1) (by linarith)).2.2.1]
        with ω hw hp f g hf hg
      refine (ENNReal.ofReal_le_ofReal (osc_sub_le hl hlt (hp f hf).1 (hp g hg).1)).trans ?_
      refine (ENNReal.ofReal_le_ofReal (add_le_add (hw f hf).1 (hw g hg).1)).trans ?_
      rw [← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      have hAexp : A ω ≤ Real.exp (A ω) := by linarith [Real.add_one_le_exp (A ω)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hAexp)
  | succ n ih =>
    let s : ℝ := a + (n : ℝ) + 1
    have has : a ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht : a + ((n + 1 : ℕ) : ℝ) + 1 = s + 1 := by push_cast; dsimp [s]; ring
    rw [ht]
    obtain ⟨B, hB, hE, hbound⟩ := ih
    obtain ⟨_, κ, _, hκ, hκ01, hκE, _, hstep⟩ := hs s
    have hκm := slab_measurable hξ.toIsWhiteNoise hκ
    have hκi : Integrable κ P :=
      (integrable_const (1 : ℝ)).mono' hκm.aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 ω).1]
          exact (hκ01 ω).2)
    have hκbound : (∫⁻ ω, ENNReal.ofReal (κ ω) ∂P) ≤ ENNReal.ofReal q := by
      rw [← ofReal_integral_eq_lintegral_ofReal hκi (ae_of_all _ fun ω => (hκ01 ω).1)]
      exact ENNReal.ofReal_le_ofReal hκE
    refine ⟨fun ω => B ω * ENNReal.ofReal (κ ω),
      (hB.mono (sigma_mono (Iic_subset_Iic.mpr (by linarith : s ≤ s + 1))) le_rfl).mul
        (slab_to_past hκ).ennreal_ofReal, ?_, ?_⟩
    · rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (Regional.noiseSigma_le hξ.toIsWhiteNoise) (Regional.noiseSigma_le hξ.toIsWhiteNoise)
        (time_indep hξ.toIsWhiteNoise s) hB (slab_to_future hκ).ennreal_ofReal,
        pow_succ, ← mul_assoc]
      exact mul_le_mul' hE hκbound
    · have hbase := h1 η d v l hd hv hdl hlt Ω P ξ hξ a s has
      filter_upwards [hbound, hstep, hbase.2.2.1, hbase.2.2.2.2.1 (s + 1) (by linarith)]
        with ω hb hst hp he f g hf hg
      rw [← he f hf, ← he g hg]
      refine (ENNReal.ofReal_le_ofReal ((hst _ (hp f hf).1).2.2.2.2 _ (hp g hg).1)).trans ?_
      rw [ENNReal.ofReal_mul (hκ01 ω).1, mul_comm]
      exact mul_le_mul' (hb f g hf hg) le_rfl

end KPZ.Foundations.Pullback
