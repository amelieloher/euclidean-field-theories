module

public import KPZ.Proofs.Sec09a.ForecastTwo.Predictor
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec09a.ForecastTwo.Joins
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Foundations.Locality.Series

/-!
# The exceptional event for the height predictor

Combine the comparison to the exterior maximum, the crossing tail,
the two-cut defect, and both attachment tails, as in
Step 2 of the proof of Lemma 9.11.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- The active middle slab lies inside the open crossing slab. -/
public theorem forecastTwo_middle_subset_crossing (k s : ℝ) (hs : 2 ≤ s) :
    timeSlab (k + s + 1) (k + 2 * s - 1) ⊆ Ioo k (k + 3 * s) ×ˢ (univ : Set Plane) := by
  intro p hp
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

/-- The predictor at a particular cut, together with the probability that
a correct list forecast exceeds it by more than the chosen margin. -/
public theorem forecastTwo_prediction_at (hcut : CutDefect.Stmt) (η : Mollifier) {Cw : ℝ}
    (hCw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {N k s i : ℕ}, 64 ≤ N → 2 ≤ k → 2 ≤ s → k + 3 * s + 2 ≤ N →
    ∀ {K : Ω → Finset (Fin 2 → ℤ)}, Measurable[noiseSigma ξ (timeSlab 0 k)] K →
      (∀ ω, (K ω).Nonempty) →
    ∀ {D h u z : ℝ}, 1 ≤ D → 1 ≤ h → 0 < u →
      hatGrowthSize η d v P ξ s ≤ h → Real.log (2 * Real.pi * s) ≤ h →
      (4 : ℝ) ^ i ≤ s * h →
    let μ := heightSampledLaw η d v P ξ N
    let r := (2 : ℝ) ^ i
    let a := (k : ℝ)
    let b := (k : ℝ) + 3 * s
    let S := timeSlab (a + s + 1) (a + 2 * s - 1)
    let γ := velocity η d v P ξ
    let Z := freeHeight η d v ξ 0 N 0 0
    let L := z + 2 + 2 * (2 + u + D ^ 2)
    ∃ j : Ω → (Fin 2 → ℤ) × ℕ, Measurable[forecastTwo_exteriorSigma ξ a b] j ∧
      ∃ pts : (Fin 2 → ℤ) × ℕ → Plane × Plane, ∃ pred : Ω → ℝ,
      Measurable[noiseSigma ξ Sᶜ] pred ∧
      (∀ᵐ ω ∂P, (j ω).1 ∈ K ω ∧
        let p := forecastTwo_center i (j ω).1
        let x := (pts (j ω)).1
        let y := (pts (j ω)).2
        pred ω = freeHeight η d v ξ 0 a 0 x ω + freeHeight η d v ξ (a + 3 * s) N y 0 ω +
          freeHeight η d v ξ a (a + s) x p ω + γ * s +
          freeHeight η d v ξ (a + 2 * s) (a + 3 * s) p y ω) ∧
      μ.real {p | squareIndex (i : ℤ) (p.2 a) ∈ K p.1 ∧ pred p.1 + L * h < Z p.1} ≤
        μ.real {p | (D - 1) * r < ‖p.2 b - p.2 a‖} +
        μ.real {p | γ * (3 * s) + z * h < freeHeight η d v ξ a b (p.2 a) (p.2 b) p.1} +
        C * Real.log N / h + 2 / u ^ 2 := by
  obtain ⟨C, hC, hdef⟩ := forecastTwo_sampled_defect hcut η hCw
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N k s i hN hk hs hend K hK hKne D h u z hD hh hu
    hsize hlog hmesh μ r a b S γ Z L
  have ha : 2 ≤ a := by change (2 : ℝ) ≤ k; exact_mod_cast hk
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hN' : b + 2 ≤ (N : ℝ) := by
    change (k : ℝ) + 3 * s + 2 ≤ N
    exact_mod_cast hend
  have hb : (↑(k + 3 * s) : ℝ) = b := by push_cast; rfl
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hfst : μ.map Prod.fst = P :=
    SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise hN0
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hfst]; infer_instance)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr2 : r ^ 2 ≤ s * h := by
    have H : r ^ 2 = (4 : ℝ) ^ i := by
      dsimp [r]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rwa [H]
  let c := forecastTwo_center i
  obtain ⟨j, hj, pts, hpts, hsel⟩ := forecastTwo_choose_exterior hξ (η := η)
    hw.d_pos hw.v_pos.le ha hN' i (show 0 ≤ D by linarith) hK hKne
  let A (ω : Ω) := freeHeight η d v ξ a (a + s) (pts (j ω)).1 (c (j ω).1) ω
  let B (ω : Ω) := freeHeight η d v ξ (a + 2 * s) b (c (j ω).1) (pts (j ω)).2 ω
  let O (ω : Ω) := freeHeight η d v ξ 0 a 0 (pts (j ω)).1 ω +
    freeHeight η d v ξ b N (pts (j ω)).2 0 ω
  let Df (p : Ω × Path) := Z p.1 -
    (freeHeight η d v ξ 0 a 0 (p.2 a) p.1 +
      freeHeight η d v ξ a b (p.2 a) (p.2 b) p.1 +
      freeHeight η d v ξ b N (p.2 b) 0 p.1)
  have hJ : Measurable[noiseSigma ξ Sᶜ] j := hj.mono
    (Foundations.Regional.noiseSigma_mono (compl_subset_compl.mpr
      (forecastTwo_middle_subset_crossing a s hsR))) le_rfl
  have hregL {α β : ℝ} (hβ : β ≤ a + s) :
      noiseSigma ξ (timeSlab (α + 1) (β - 1)) ≤ noiseSigma ξ Sᶜ := by
    apply Foundations.Regional.noiseSigma_mono
    intro p hp hmid
    linarith [hp.1.2, hmid.1.1]
  have hregR {α β : ℝ} (hα : a + 2 * s ≤ α) :
      noiseSigma ξ (timeSlab (α + 1) (β - 1)) ≤ noiseSigma ξ Sᶜ := by
    apply Foundations.Regional.noiseSigma_mono
    intro p hp hmid
    linarith [hp.1.1, hmid.1.2]
  obtain ⟨f₁, hf₁, he₁⟩ := forecastTwo_selected_free_version hξ (η := η) hw.d_pos hw.v_pos.le
    (show (0 : ℝ) + 2 ≤ a by linarith) (hregL (show a ≤ a + s by linarith)) hJ
    (fun _ => 0) (fun l => (pts l).1)
  obtain ⟨f₂, hf₂, he₂⟩ := forecastTwo_selected_free_version hξ (η := η) hw.d_pos hw.v_pos.le
    (show a + 2 ≤ a + s by linarith) (hregL le_rfl) hJ (fun l => (pts l).1) (fun l => c l.1)
  obtain ⟨f₃, hf₃, he₃⟩ := forecastTwo_selected_free_version hξ (η := η) hw.d_pos hw.v_pos.le
    (show a + 2 * s + 2 ≤ b by dsimp [b, a]; linarith) (hregR le_rfl) hJ
    (fun l => c l.1) (fun l => (pts l).2)
  obtain ⟨f₄, hf₄, he₄⟩ := forecastTwo_selected_free_version hξ (η := η) hw.d_pos hw.v_pos.le
    hN' (hregR (show a + 2 * s ≤ b by dsimp [a, b]; linarith)) hJ (fun l => (pts l).2) (fun _ => 0)
  let pred (ω : Ω) := f₁ ω + f₄ ω + f₂ ω + γ * s + f₃ ω
  have hpred : Measurable[noiseSigma ξ Sᶜ] pred :=
    (((hf₁.add hf₄).add hf₂).add_const _).add hf₃
  have hepred : ∀ᵐ ω ∂P, pred ω = O ω + A ω + γ * s + B ω := by
    filter_upwards [he₁, he₂, he₃, he₄] with ω h₁ h₂ h₃ h₄
    exact (congrArg₂ (· + ·)
      (congrArg (fun q : ℝ => q + γ * s) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₄) h₂)) h₃).symm
  refine ⟨j, hj, pts, pred, hpred, ?_, ?_⟩
  · filter_upwards [hepred, hsel] with ω hp hj'
    exact ⟨hj'.1, hp⟩
  obtain ⟨hint, hDint⟩ := hdef hξ hw hN hk (show k + 2 ≤ k + 3 * s by omega) hend
  rw [hb] at hint hDint
  have hDf : Integrable Df μ := hint
  have hDb : (∫ p, |Df p| ∂μ) ≤ C * Real.log N := hDint
  let low := γ * s - (2 + u + D ^ 2) * h
  let eAB := {ω | A ω < low ∨ B ω < low}
  let eD := {p : Ω × Path | h < |Df p|}
  let eR := {p : Ω × Path | (D - 1) * r < ‖p.2 b - p.2 a‖}
  let eM := {p : Ω × Path | γ * (3 * s) + z * h < freeHeight η d v ξ a b (p.2 a) (p.2 b) p.1}
  have eABb : P.real eAB ≤ 2 / u ^ 2 :=
    forecastTwo_attach_prediction hξ (η := η) hw.d_pos hw.v_pos.le hsR hr hD (by linarith)
      hu hsize hlog hr2 hj c pts hpts
  have eABb' : μ.real (Prod.fst ⁻¹' eAB) ≤ 2 / u ^ 2 := by
    have heAB : eAB =ᵐ[P] {ω | f₂ ω < low ∨ f₃ ω < low} := by
      filter_upwards [he₂, he₃] with ω hw hw'
      change (A ω < low ∨ B ω < low) = (f₂ ω < low ∨ f₃ ω < low)
      exact congrArg₂ (fun x y : ℝ => x < low ∨ y < low) hw hw'
    have hdf : MeasurableSet {ω | f₂ ω < low ∨ f₃ ω < low} := by
      rw [Set.ofPred_or]
      have hm := Foundations.Regional.noiseSigma_le (R := Sᶜ) hξ.toIsWhiteNoise
      exact (measurableSet_lt (hf₂.mono hm le_rfl) measurable_const).union
        (measurableSet_lt (hf₃.mono hm le_rfl) measurable_const)
    have hE := heAB
    rw [← hfst] at hE
    have H : (Prod.fst ⁻¹' eAB : Set (Ω × Path)) =ᵐ[μ]
        Prod.fst ⁻¹' {ω | f₂ ω < low ∨ f₃ ω < low} :=
      ae_of_ae_map measurable_fst.aemeasurable hE
    unfold Measure.real
    rw [measure_congr H, ← Measure.map_apply measurable_fst hdf, hfst, ← measure_congr heAB]
    exact eABb
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => abs_nonneg (Df p))
    hDf.abs h
  have eDb : μ.real eD ≤ C * Real.log N / h := by
    apply (le_div_iff₀ (show 0 < h by linarith)).mpr
    have H : μ.real eD ≤ μ.real {p | h ≤ |Df p|} := ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (by intro p hp; exact (show h < |Df p| from hp).le))
    exact (mul_le_mul_of_nonneg_right H (by linarith)).trans
      ((by simpa only [mul_comm] using hmark : _ ≤ ∫ p, |Df p| ∂μ).trans hDb)
  have hpred' := hepred.and hsel
  rw [← hfst] at hpred'
  have hbad : {p : Ω × Path | squareIndex (i : ℤ) (p.2 a) ∈ K p.1 ∧ pred p.1 + L * h < Z p.1}
      ≤ᵐ[μ] eR ∪ eM ∪ eD ∪ Prod.fst ⁻¹' eAB := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hpred'] with p hp hp'
    by_contra hn
    have hn' : ¬ (p ∈ eR) ∧ ¬ (p ∈ eM) ∧ ¬ (p ∈ eD) ∧ ¬ (p ∈ Prod.fst ⁻¹' eAB) := by
      simpa only [mem_union, not_or, and_assoc] using hn
    let l := squareIndex (i : ℤ) (p.2 a)
    have hx : p.2 a ∈ closedSquare (c l) r := forecastTwo_mem_closedSquare i _
    have hy : p.2 b ∈ Metric.closedBall (c l) (D * r) := by
      apply Metric.mem_closedBall.mpr
      have htri := dist_triangle (p.2 b) (p.2 a) (c l)
      rw [dist_eq_norm (p.2 b) (p.2 a)] at htri
      have H := forecastTwo_dist_le_side hr hx
      have hv : ‖p.2 b - p.2 a‖ ≤ (D - 1) * r := le_of_not_gt hn'.1
      linarith only [htri, H, hv]
    have hout := hp.2.2 l hp'.1 (p.2 a) hx (p.2 b) hy
    change freeHeight η d v ξ 0 a 0 (p.2 a) p.1 +
      freeHeight η d v ξ b N (p.2 b) 0 p.1 ≤ O p.1 + 1 at hout
    have hA : low ≤ A p.1 := le_of_not_gt (fun h => hn'.2.2.2 (Or.inl h))
    have hB : low ≤ B p.1 := le_of_not_gt (fun h => hn'.2.2.2 (Or.inr h))
    have hcross : freeHeight η d v ξ a b (p.2 a) (p.2 b) p.1 ≤ γ * (3 * s) + z * h :=
      le_of_not_gt hn'.2.1
    have hDle : Df p ≤ h := (le_abs_self _).trans (le_of_not_gt hn'.2.2.1)
    have hz' := hp'.2
    dsimp only [Df] at hDle
    dsimp only [L, low] at hz' hA hB
    linarith only [hout, hA, hB, hcross, hDle, hp.1, hz', hh]
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hbad)).trans ?_
  calc
    _ ≤ μ.real eR + μ.real eM + μ.real eD + μ.real (Prod.fst ⁻¹' eAB) :=
      (measureReal_union_le _ _).trans (add_le_add_left
        ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)) _)
    _ ≤ _ := by gcongr

end KPZ
