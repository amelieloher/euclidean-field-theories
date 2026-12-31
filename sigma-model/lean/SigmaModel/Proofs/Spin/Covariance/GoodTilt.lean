module

public import SigmaModel.Proofs.Spin.Covariance.TiltExpansion
public import SigmaModel.Proofs.Spin.Covariance.TiltTail

/-! L3683–L3687. The pointwise Taylor expansion is required only on the
Gaussian radius event. The exact tilt remains unchanged on its complement. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

private theorem bounded_lp {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (K : ℝ)
    (hK : 0 ≤ K) (hf : StronglyMeasurable f) (h : ∀ x, ‖f x‖ ≤ K)
    (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp f p μ ∧ eLpNorm f p μ ≤ ENNReal.ofReal K := by
  refine ⟨MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ h), ?_⟩
  refine (eLpNorm_mono_real hf.aestronglyMeasurable h).trans_eq ?_
  rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero μ), measure_univ,
    ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hK]

private theorem difference_indicator {X E : Type} [AddCommGroup E] (s : Set X) (f : X → E) :
    f - s.indicator f = sᶜ.indicator f := by
  classical
  funext x
  by_cases h : x ∈ s <;> simp [h]

/-- Moment comparison between the original functions and their restrictions to
the radius event. -/
theorem good_event_tilt :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [CompleteSpace E] (μ : Measure X) [IsProbabilityMeasure μ]
      (g K ε : ℝ) (f h : X → E) (e : E) (A B : ℕ → X → E) (W u : X → ℝ)
      (s : Set X), MeasurableSet s →
    0 < g → g ≤ 1 → 1 ≤ K → K*g^2 ≤ 1 → 0 ≤ ε →
    StronglyMeasurable f → StronglyMeasurable h → Measurable W → Measurable u →
    (∀ m, StronglyMeasurable (A m) ∧ StronglyMeasurable (B m)) →
    (∀ z, ‖f z‖ ≤ K ∧ ‖h z‖ ≤ K) → ‖e‖ ≤ K →
    (∀ m z, z ∈ s → 1 ≤ m → m ≤ 4 → ‖A m z‖ + ‖B m z‖ ≤ K) →
    (∀ m k z y, z ∈ s → y ∈ s → Odd (m+k) → inner ℝ (A m z) (B k y) = 0) →
    (∀ z, |W z| ≤ K*g^2) →
    (∀ z ∈ s, |u z| ≤ K ∧ |W z-g^2*u z| ≤ K*g^4) →
    (∀ z ∈ s, ‖f z-e-∑ m ∈ Finset.Icc 1 4, g^m • A m z‖ ≤ K*g^5 ∧
      ‖h z-e-∑ m ∈ Finset.Icc 1 4, g^m • B m z‖ ≤ K*g^5) →
    (∀ m, 1 ≤ m → m ≤ 4 → MemLp (A m) 8 μ ∧ MemLp (B m) 8 μ ∧
      eLpNorm (A m) 8 μ ≤ ENNReal.ofReal K ∧ eLpNorm (B m) 8 μ ≤ ENNReal.ofReal K) →
    MemLp u 4 μ → eLpNorm u 4 μ ≤ ENNReal.ofReal K →
    (μ sᶜ)^((1:ℝ)/8) * ENNReal.ofReal K ≤ ENNReal.ofReal ε →
    (μ sᶜ)^((1:ℝ)/4) * ENNReal.ofReal K ≤ ENNReal.ofReal (ε/2) →
    (μ sᶜ)^((1:ℝ)/2) * ENNReal.ofReal K ≤ ENNReal.ofReal (ε/2) →
    let ν := μ.tilted (fun z => -W z)
    IsProbabilityMeasure ν →
    (ν sᶜ)^((1:ℝ)/2) * ENNReal.ofReal (2*K) ≤ ENNReal.ofReal ε →
    let lead := spinContractedCovariance μ (A 1) (B 1)
    let corr := (∑ m ∈ Finset.Icc 1 3, spinContractedCovariance μ (A m) (B (4-m))) -
      spinContractedTriple μ (A 1) (B 1) u
    |spinContractedCovariance ν f h-g^2*lead-g^4*corr| ≤ C*K^6*g^6+64*K^2*ε := by
  classical
  obtain ⟨C,hC,HC⟩ := tilt_expansion_replacement
  refine ⟨C,hC,?_⟩
  intro X E _ _ _ _ μ _ g K ε f h e A B W u s hs hg hg' hK hsmall hε hf hh hW hu
    hAB hfh he hcoef hpar hw hwu hTaylor hLp huLp huNorm ht8 ht4 ht2 ν hν htν lead corr
  let _ := hν
  let F := fun z => if z ∈ s then f z else e
  let H := fun z => if z ∈ s then h z else e
  let A' := fun m => s.indicator (A m)
  let B' := fun m => s.indicator (B m)
  let U := fun z => if z ∈ s then u z else W z/g^2
  have hF : StronglyMeasurable F := hf.piecewise hs stronglyMeasurable_const
  have hH : StronglyMeasurable H := hh.piecewise hs stronglyMeasurable_const
  have hU : Measurable U := hu.piecewise hs (hW.div_const _)
  have hUb (z : X) : |U z| ≤ K := by
    by_cases hz : z ∈ s
    · simpa [U,hz] using (hwu z hz).1
    · rw [show U z = W z/g^2 by simp [U,hz], abs_div, abs_of_nonneg (sq_nonneg g)]
      exact (div_le_iff₀ (by positivity)).2 (hw z)
  apply HC μ g K ε f h F H e A B A' B' W u U hg hg' hK hsmall hε hF hH hW hU
  · exact fun m => ⟨(hAB m).1.indicator hs,(hAB m).2.indicator hs⟩
  · intro m z hm hm'
    by_cases hz : z ∈ s
    · simpa [A',B',Set.indicator_of_mem hz] using hcoef m z hz hm hm'
    · simp [A',B',Set.indicator_of_notMem hz]; linarith
  · intro m k z y ho
    by_cases hz : z ∈ s <;> by_cases hy : y ∈ s
    · simpa [A',B',Set.indicator_of_mem hz,Set.indicator_of_mem hy] using hpar m k z y hz hy ho
    all_goals simp [A',B',hz,hy]
  · intro z
    refine ⟨hw z,hUb z,?_⟩
    by_cases hz : z ∈ s
    · simpa [U,hz] using (hwu z hz).2
    · rw [show U z = W z/g^2 by simp [U,hz]]
      have heq : W z-g^2*(W z/g^2) = 0 := by field_simp; ring
      rw [heq,abs_zero]
      positivity
  · intro z
    by_cases hz : z ∈ s
    · simpa [F,H,A',B',Set.indicator_of_mem hz,hz] using hTaylor z hz
    · simp [F,H,A',B',hz]
      positivity
  · exact hν
  have hK₀ : 0 ≤ K := by linarith
  have hFb (z : X) : ‖F z‖ ≤ K := by
    by_cases hz : z ∈ s <;> simp [F,hz,he,(hfh z).1]
  have hHb (z : X) : ‖H z‖ ≤ K := by
    by_cases hz : z ∈ s <;> simp [H,hz,he,(hfh z).2]
  have hfb := bounded_lp ν f K hK₀ hf (fun z => (hfh z).1) 2 (by norm_num)
  have hhb := bounded_lp ν h K hK₀ hh (fun z => (hfh z).2) 2 (by norm_num)
  have hFb' := bounded_lp ν F K hK₀ hF hFb 2 (by norm_num)
  have hHb' := bounded_lp ν H K hK₀ hH hHb 2 (by norm_num)
  have hferr (v V : X → E) (hv : StronglyMeasurable v) (hb : ∀ z, ‖v z‖ ≤ K)
      (hV : V = fun z => if z ∈ s then v z else e) :
      eLpNorm (v-V) 2 ν ≤ ENNReal.ofReal ε := by
    have hd : ∀ z, ‖(v-V) z‖ ≤ sᶜ.indicator (fun _ => 2*K) z := by
      intro z
      by_cases hz : z ∈ s
      · simp [hV,hz]
      · simp only [Pi.sub_apply,hV,ite_eq_right hz,Set.indicator_of_mem (show z ∈ sᶜ from hz)]
        exact (norm_sub_le _ _).trans (by linarith [hb z])
    have hVm : StronglyMeasurable V := by
      rw [hV]
      exact hv.piecewise hs stronglyMeasurable_const
    refine (eLpNorm_mono_real (hv.sub hVm).aestronglyMeasurable hd).trans ?_
    rw [eLpNorm_indicator_const hs.compl.nullMeasurableSet (by norm_num) (by norm_num)]
    rw [Real.enorm_of_nonneg (by positivity : 0 ≤ 2*K),mul_comm]
    simpa only [ENNReal.toReal_ofNat,one_div] using htν
  have hLP (v : X → E) (hv : MemLp v 8 μ) (hb : eLpNorm v 8 μ ≤ ENNReal.ofReal K) :
      MemLp v 4 μ ∧ MemLp (s.indicator v) 4 μ ∧
      eLpNorm v 4 μ ≤ ENNReal.ofReal K ∧ eLpNorm (s.indicator v) 4 μ ≤ ENNReal.ofReal K ∧
      eLpNorm (v-s.indicator v) 4 μ ≤ ENNReal.ofReal ε := by
    have hv' := hv.mono_exponent (by norm_num : (4:ℝ≥0∞) ≤ 8)
    have h := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := v)
      (by norm_num : (4:ℝ≥0∞) ≤ 8)).trans hb
    refine ⟨hv',hv'.indicator hs,h,(eLpNorm_indicator_le v hs).trans h,?_⟩
    let _ : ENNReal.HolderTriple 8 8 4 := ⟨by
      rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 8),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4),
        ← ENNReal.ofReal_add (by norm_num : 0 ≤ (8:ℝ)⁻¹) (by norm_num)]
      norm_num⟩
    rw [difference_indicator]
    refine (indicator_lp_tail μ sᶜ hs.compl 4 8 (by norm_num) (by norm_num) v hv).trans ?_
    exact (mul_le_mul_right hb _).trans (by simpa using ht8)
  have hu' := huLp.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have huNorm' := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := u)
    (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans huNorm
  have hUlp := bounded_lp μ U K hK₀ hU.stronglyMeasurable
    (fun z => by simpa [Real.norm_eq_abs] using hUb z) 2 (by norm_num)
  have huerr : eLpNorm (u-U) 2 μ ≤ ENNReal.ofReal ε := by
    have heq : u-U = sᶜ.indicator u - sᶜ.indicator (fun z => W z/g^2) := by
      funext z
      by_cases hz : z ∈ s <;> simp [U,hz]
    rw [heq]
    apply (eLpNorm_sub_le (by norm_num)).trans
    have h₁ : eLpNorm (sᶜ.indicator u) 2 μ ≤ ENNReal.ofReal (ε/2) := by
      let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
          ← ENNReal.ofReal_add (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)]
        norm_num⟩
      refine (indicator_lp_tail μ sᶜ hs.compl 2 4 (by norm_num) (by norm_num) u huLp).trans ?_
      exact (mul_le_mul_right huNorm _).trans (by simpa using ht4)
    have hd : ∀ z, ‖sᶜ.indicator (fun z => W z/g^2) z‖ ≤ sᶜ.indicator (fun _ => K) z := by
      intro z
      by_cases hz : z ∈ s
      · simp [hz]
      · simp only [Set.indicator_of_mem (show z ∈ sᶜ from hz),Real.norm_eq_abs,abs_div,
          abs_of_nonneg (by positivity : 0 ≤ g^2)]
        exact (div_le_iff₀ (by positivity)).2 (hw z)
    have h₂ : eLpNorm (sᶜ.indicator (fun z => W z/g^2)) 2 μ ≤ ENNReal.ofReal (ε/2) := by
      have hm := ((hW.div_const (g^2)).stronglyMeasurable.indicator hs.compl)
      refine (eLpNorm_mono_real hm.aestronglyMeasurable hd).trans ?_
      rw [eLpNorm_indicator_const hs.compl.nullMeasurableSet (by norm_num) (by norm_num)]
      simpa [Real.enorm_of_nonneg hK₀,mul_comm,one_div] using ht2
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hAs (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4) :=
    hLP (A m) (hLp m hm hm').1 (hLp m hm hm').2.2.1
  have hBs (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4) :=
    hLP (B m) (hLp m hm hm').2.1 (hLp m hm hm').2.2.2
  exact ⟨hfb.1,hhb.1,hFb'.1,hHb'.1,hhb.2,hFb'.2,
    hferr f F hf (fun z => (hfh z).1) rfl,hferr h H hh (fun z => (hfh z).2) rfl,
    fun m hm hm' => (hAs m hm hm').1,fun m hm hm' => (hBs m hm hm').1,
    fun m hm hm' => (hAs m hm hm').2.1, fun m hm hm' => (hBs m hm hm').2.1,
    fun m hm hm' => (hBs m hm hm').2.2.1,fun m hm hm' => (hAs m hm hm').2.2.2.1,
    fun m hm hm' => (hBs m hm hm').2.2.2.1,fun m hm hm' => (hAs m hm hm').2.2.2.2,
    fun m hm hm' => (hBs m hm hm').2.2.2.2,hu',hUlp.1,huNorm',huerr⟩

end SigmaModel.SpinCovarianceProof
