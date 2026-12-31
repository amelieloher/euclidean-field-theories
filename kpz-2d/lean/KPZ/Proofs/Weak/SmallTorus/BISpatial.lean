module

public import KPZ.Statements.Weak.SmallTorus
public import KPZ.Proofs.Sec08.BoundedInput.Seed
public import KPZ.Statements.Window
import KPZ.Proofs.Sec08.BoundedInput.Envelope
import KPZ.Proofs.Sec08.BoundedInput.Heat
import KPZ.Proofs.Sec08.BoundedInput.LatticeMoment
import KPZ.Proofs.Sec08.BoundedInput.Localization
import KPZ.Proofs.Sec08.BoundedInput.Norm
import KPZ.Proofs.Sec08.BoundedInput.PlaneConvex
import KPZ.Proofs.Sec08.BoundedInput.Scales
import KPZ.Proofs.Sec08.BoundedInput.SpatialIdentity
import KPZ.Proofs.Sec08.BoundedInput.TwoEnded
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Weak.SmallTorus.BITwoEnded
import KPZ.Proofs.Weak.SmallTorus.BISpatialIdentity

/-! The spatial bootstrap in Lemma 8.11. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof.SmallTorus

open Foundations

private theorem spatial_stationary_norm {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {H : Ω → Height}
    (hH : Measurable H) (hmap : P.map H = μ)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P)
    {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (p : ℝ≥0∞) :
    eLpNorm (fun ω => spatialSup r (flow η d v ξ 0 t (H ω) ω)) p P =
      eLpNorm (fun ω => spatialSup r (H ω)) p P := by
  let V (ω : Ω) := flow η d v ξ 0 t (H ω) ω
  let Vc (ω : Ω) := center l (V ω)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hper := (StationaryProof.start_support hl hlt hμ hH hmap).mono fun _ h => h.1
  have hV : Measurable V := StationaryProof.measurable_random_flow hd hv hdl hξ ht.le hH
  have hVc : Measurable Vc := (StationaryProof.measurable_center hl hlt).comp hV
  have hmapVc : P.map Vc = μ := hμ.2.2 Ω P ξ hξ H hH hmap hind t ht
  have hVper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le).2.2.1
  have he : (fun ω => spatialSup r (V ω)) =ᵐ[P] fun ω => spatialSup r (Vc ω) := by
    filter_upwards [hper, hVper] with ω hω hflow
    have hp := (hflow (H ω) hω).1
    obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V ω) hp
    have hf (z : Plane) : smoothedHeight 1 (Vc ω) z =
        smoothedHeight 1 (V ω) z + (-cellMean l (V ω)) := by
      have hh := smooth_add_const (V ω).continuous.measurable
        (fun x => (le_abs_self _).trans (hB x)) one_pos (-cellMean l (V ω)) z
      rw [← hh]
      congr 1
    simp only [spatialSup, hf, add_sub_add_right_eq_sub]
  have hm : AEStronglyMeasurable (spatialSup r) μ :=
    (aemeasurable_spatialSup measurable_id hl hlt (hμ.2.1.mono fun _ h => h.1) hr).aestronglyMeasurable
  have h₁ := eLpNorm_map_measure (p := p) (hmapVc.symm ▸ hm) hVc.aemeasurable
  have h₂ := eLpNorm_map_measure (p := p) (hmap.symm ▸ hm) hH.aemeasurable
  rw [hmapVc] at h₁
  rw [hmap] at h₂
  exact (eLpNorm_congr_ae he).trans (h₁.symm.trans h₂)

private theorem close_spatial_bootstrap {N : ℝ → ℝ≥0∞} {K A : ℝ}
    (hK : 0 ≤ K) (hA : 0 < A)
    (hseed : ∀ r ≥ 1, N r ≤ ENNReal.ofReal K)
    (hstep : ∀ B ≥ 0, (∀ r ≥ 1, N r ≤ ENNReal.ofReal (B * r ^ (3 / 4 : ℝ))) →
      ∀ r ≥ 1, N r ≤ ENNReal.ofReal (A * (1 + B ^ (10 / 11 : ℝ)) * r ^ (3 / 4 : ℝ))) :
    ∀ r ≥ 1, N r ≤ ENNReal.ofReal (max 1 ((2 * A) ^ (11 : ℝ)) * r ^ (3 / 4 : ℝ)) := by
  let R := {r : ℝ // 1 ≤ r}
  let f (r : R) := (N r).toReal / (r : ℝ) ^ (3 / 4 : ℝ)
  let B := ⨆ r : R, f r
  let : Nonempty R := ⟨⟨1, le_rfl⟩⟩
  have hf (r : R) : 0 ≤ f r :=
    div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (zero_le_one.trans r.2) _)
  have hbdd : BddAbove (range f) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨r, rfl⟩
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hseed r r.2)
    rw [ENNReal.toReal_ofReal hK] at hn
    dsimp only [f]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le r.2) _)).2
    exact hn.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_rpow r.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)) hK)
  have hB : 0 ≤ B := (hf ⟨1, le_rfl⟩).trans (le_ciSup hbdd _)
  have hbase (r : ℝ) (hr : 1 ≤ r) : N r ≤ ENNReal.ofReal (B * r ^ (3 / 4 : ℝ)) := by
    have he := le_ciSup hbdd (⟨r, hr⟩ : R)
    change (N r).toReal / r ^ (3 / 4 : ℝ) ≤ B at he
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hseed r hr))]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _)).1 he)
  have hBl : B ≤ A * (1 + B ^ (10 / 11 : ℝ)) := by
    apply ciSup_le
    intro r
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hstep B hB hbase r r.2)
    have hr0 : 0 < (r : ℝ) := zero_lt_one.trans_le r.2
    rw [ENNReal.toReal_ofReal (by positivity)] at hn
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le r.2) _)).2 hn
  have hBfinal : B ≤ max 1 ((2 * A) ^ (11 : ℝ)) := by
    by_cases h : B ≤ 1
    · exact h.trans (le_max_left _ _)
    · apply le_max_of_le_right
      have hB1 : 1 ≤ B := le_of_lt (lt_of_not_ge h)
      have hB0 := zero_lt_one.trans_le hB1
      have hpow : 1 ≤ B ^ (10 / 11 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
      have hle : B ^ (1 / 11 : ℝ) ≤ 2 * A := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hB0 (10 / 11))
        rw [← Real.rpow_add hB0, show (1 / 11 : ℝ) + 10 / 11 = 1 by norm_num, Real.rpow_one]
        exact hBl.trans (by nlinarith only [mul_le_mul_of_nonneg_left hpow hA.le])
      calc
        B = (B ^ (1 / 11 : ℝ)) ^ (11 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hle (by norm_num)
  exact fun r hr => (hbase r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hBfinal (by positivity [zero_lt_one.trans_le hr])))

/-- The spatial conclusion of Lemma 8.11 at moment order p ≥ 1. -/
public theorem stationary_spatial_bound (η : Mollifier) (C₀ p : ℝ) (hC₀ : 1 ≤ C₀) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l → l < ⊤ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ → ∀ {H : Ω → Height},
        Measurable H → P.map H = μ →
        Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P →
      ∀ r ≥ 1, MemLp (fun ω => spatialSup r (H ω)) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => spatialSup r (H ω)) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * r ^ (3 / 4 : ℝ)) := by
  classical
  have hp0 := zero_lt_one.trans_le hp
  let q := max 64 (11 * p)
  have hq : 64 ≤ q := le_max_left _ _
  have hql : 1 ≤ q := by linarith
  have hqp : 11 * p ≤ q := le_max_right _ _
  obtain ⟨Bθ, hBθ, hθ⟩ := twoEnded_envelope η C₀ q hC₀ hq
  obtain ⟨BE, hBE, hE⟩ := spatial_log_identity η C₀ q hC₀ hql
  obtain ⟨L, hL, hEnv⟩ := exists_envelope
  let A := 70000 * (1 + 80 * BE + Bθ ^ 2 + Bθ * L ^ (10 / 11 : ℝ))
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨max 1 ((2 * A) ^ (11 : ℝ)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro d v hw l hl hdl hlt Ω _ P _ ξ hξ μ hμ H hH hmap hind r hr
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  have hper := (StationaryProof.start_support hl0 hlt hμ hH hmap).mono fun _ h => h.1
  obtain ⟨K, hK, hseed⟩ := spatial_seed hl0 hlt
  let N (r : ℝ) := eLpNorm (fun ω => spatialSup r (H ω)) (ENNReal.ofReal p) P
  have hNseed (r : ℝ) (hr : 1 ≤ r) : N r ≤ ENNReal.ofReal K := by
    have hm := aemeasurable_spatialSup hH hl0 hlt hper (zero_le_one.trans hr)
    have h := eLpNorm_mono_enorm_ae (p := ENNReal.ofReal p) (g := fun _ : Ω => K) hm.aestronglyMeasurable (by
      filter_upwards [hper] with ω hω
      simpa only [enorm_eq_self, Real.enorm_eq_ofReal_abs, abs_of_pos hK] using hseed (H ω) hω r)
    exact h.trans (by rw [norm_const_prob hp0, abs_of_pos hK])
  have hstep (B : ℝ) (hB : 0 ≤ B)
      (hN : ∀ R ≥ 1, N R ≤ ENNReal.ofReal (B * R ^ (3 / 4 : ℝ))) (r : ℝ) (hr : 1 ≤ r) :
      N r ≤ ENNReal.ofReal (A * (1 + B ^ (10 / 11 : ℝ)) * r ^ (3 / 4 : ℝ)) := by
    let R := 2 * r
    have hR : 1 ≤ R := by dsimp only [R]; linarith only [hr]
    have hR0 := zero_lt_one.trans_le hR
    have hr0 := zero_lt_one.trans_le hr
    let t := R ^ (5 / 4 : ℝ)
    let h := R ^ (3 / 4 : ℝ)
    have hs : 1 ≤ t ∧ 1 ≤ h ∧ h = R ^ 2 / t ∧ Real.log (t + 1) ≤ 3 * h := bootstrap_scales hR
    obtain ⟨ht, hh, hscale, hlog⟩ := hs
    have hh0 := zero_lt_one.trans_le hh
    let m := ∫ ω, twoEndedHeight η d v ξ 0 (t + 1) 0 0 ω ∂P
    obtain ⟨θ, _, hθnorm, hθae⟩ := hθ hw hl hdl hξ hR
    obtain ⟨Λ, _, hΛnorm, hΛae⟩ := hEnv hH hl0 hlt hper hp hB hN R hR
    choose E hEm hEn hEae using fun k : Fin 2 → ℤ =>
      hE hw hl hdl hlt hξ hμ hH hmap hind ht (latticePoint k) m
    let X (k : Fin 2 → ℤ) (ω : Ω) := E k ω / h
    have hX (k : Fin 2 → ℤ) : eLpNorm (X k) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal (BE * R ^ (-(1 / 8) : ℝ)) := by
      have hc : h⁻¹ ≤ R ^ (-(1 / 8) : ℝ) := by
        dsimp only [h]
        rw [← Real.rpow_neg hR0.le]
        exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      have hnorm := norm_smul (inv_nonneg.mpr hh0.le) (hEn k)
      simp only [← div_eq_inv_mul] at hnorm
      exact hnorm.trans (ENNReal.ofReal_le_ofReal (by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hc hBE.le))
    obtain ⟨T, _, hTnorm, hTae⟩ := lattice_moment (ι := Fin 2) (by simp) hq hBE.le hR
      (fun k => (hEm k).div_const _) (X := X) hX
    let V (ω : Ω) := flow η d v ξ 0 t (H ω) ω
    have ht0 := zero_lt_one.trans_le ht
    have hV : Measurable V := StationaryProof.measurable_random_flow hw.d_pos hw.v_pos.le hdl hξ ht0.le hH
    have hVper : ∀ᵐ ω ∂P, IsPeriodic l (V ω) := by
      filter_upwards [hper, (flowBasic η d v l hw.d_pos hw.v_pos.le hdl hlt Ω P ξ hξ 0 t ht0.le).2.2.1]
        with ω hω hflow
      exact (hflow (H ω) hω).1
    let U (ω : Ω) := 1 + T ω + |θ ω| ^ (2 : ℝ) + θ ω * |Λ ω| ^ (10 / 11 : ℝ)
    have ha : ∀ᵐ ω ∂P, spatialSup r (V ω) ≤ ENNReal.ofReal (35000 * h * U ω) := by
      have ht2 : 0 + 2 ≤ t + 1 := by linarith only [ht]
      have hFcont := (twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl Ω P ξ hξ.toIsWhiteNoise
        0 (t + 1) ht2).2.2.2
      filter_upwards [hθae, hΛae, ae_all_iff.2 hEae, hTae, hper, hVper]
        with ω ⟨hθ0, hθbound⟩ ⟨hΛ0, hΛbound⟩ hEω ⟨hT0, hTbound⟩ hperω hVp
      obtain ⟨B₀, hB₀⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl0 hlt (h := H ω) hperω
      obtain ⟨Bv, hBv⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl0 hlt (h := V ω) hVp
      have hsmooth := (heat_increment (H ω).continuous.measurable
        (fun x => (le_abs_self _).trans (hB₀ x)) hR0 ht hscale hh hΛ0
        (by linarith only [ht] : 1 ≤ 4 * t) le_rfl hΛbound).2
      let F (z w : Plane) := twoEndedHeight η d v ξ 0 (t + 1) z w ω - m
      have hFm (y : Plane) : Measurable (fun x => F x y) :=
        (((hFcont ω).comp (continuous_id.prodMk continuous_const)).sub continuous_const).measurable
      have hlogI (y : Plane) (hy : ‖y‖ ≤ 4 * R) :=
        (localized_log_increment ht hR0 hscale hh hθ0 hΛ0 hlog
          (H ω).continuous.measurable (fun x => (le_abs_self _).trans (hB₀ x)) hsmooth
          hFm hθbound hy).2.2
      have hErr (k : Fin 2 → ℤ) (hk : ‖latticePoint k‖ ≤ 3 * R) : |E k ω| ≤ h * (4 * T ω) := by
        have hK := hTbound k 3 (by norm_num) (fun j => (PiLp.norm_apply_le (latticePoint k) j).trans
          (hk.trans_eq (mul_comm 3 R)))
        change |E k ω / h| ≤ _ at hK
        rw [abs_div, abs_of_pos hh0] at hK
        nlinarith only [(div_le_iff₀ hh0).1 hK]
      let z0 : Fin 2 → ℤ := fun _ => 0
      have hz0 : latticePoint z0 = 0 := by ext j; simp [latticePoint, z0]
      let f (y : Plane) := smoothedHeight 1 (V ω) y - smoothedHeight 1 (V ω) 0
      have hfc : ConvexOn ℝ univ (fun y => f y + ‖y‖ ^ 2 / 2) := by
        refine ((smooth_one_semiconvex (V ω).continuous.measurable
          (fun x => (le_abs_self _).trans (hBv x))).add_const
          (-smoothedHeight 1 (V ω) 0)).congr ?_
        intro z _
        simp only [Pi.add_apply, f]
        ring
      have hgrid (k : Fin 2 → ℤ) (hk : ‖latticePoint k‖ ≤ 3 * R) :
          |f (latticePoint k)| ≤ 8 * h * T ω +
            11 * h * θ ω * (1 + 1024 * (θ ω + Λ ω ^ (10 / 11 : ℝ))) := by
        obtain ⟨_, hy⟩ := hEω k
        obtain ⟨_, hzero⟩ := hEω z0
        have hhlog := hlogI (latticePoint k) (hk.trans (by linarith only [hR]))
        dsimp only at hy hzero hhlog
        rw [hz0] at hzero
        change |smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) (latticePoint k) -
          smoothedHeight 1 (flow η d v ξ 0 t (H ω) ω) 0| ≤ _
        rw [hy, hzero]
        have hE0 := hErr z0 (by rw [hz0, norm_zero]; positivity)
        have hEy := hErr k hk
        have hdiff := (abs_sub _ _).trans (add_le_add hEy hE0)
        refine abs_le.mpr ⟨?_, ?_⟩
        · nlinarith only [(abs_le.mp hdiff).1, (abs_le.mp hhlog).1]
        · nlinarith only [(abs_le.mp hdiff).2, (abs_le.mp hhlog).2]
      apply iSup_le
      intro x
      have hk (k : Fin 2 → ℤ) (hk : ‖latticePoint k - (x : Plane)‖ ≤ 4) : ‖latticePoint k‖ ≤ 3 * R := by
        have hn := norm_add_le (latticePoint k - (x : Plane)) (x : Plane)
        rw [sub_add_cancel] at hn
        have hx := x.property
        dsimp only [R]
        linarith only [hk, hr, hn, hx]
      have hout := abs_le_of_plane_lattice hfc x (fun k hk' => hgrid k (hk k hk'))
      apply ENNReal.ofReal_le_ofReal
      change |f x| ≤ 35000 * h * U ω
      dsimp only [U]
      rw [abs_of_nonneg (zero_le_one.trans hθ0), abs_of_nonneg hΛ0, Real.rpow_two]
      have hθsq : θ ω ≤ θ ω ^ 2 := by nlinarith only [mul_nonneg (zero_le_one.trans hθ0) (sub_nonneg.mpr hθ0)]
      nlinarith only [hout, mul_le_mul_of_nonneg_left hθsq hh0.le, hh,
        mul_nonneg hh0.le hT0, mul_nonneg hh0.le (sq_nonneg (θ ω)),
        mul_nonneg (mul_nonneg hh0.le (zero_le_one.trans hθ0)) (Real.rpow_nonneg hΛ0 (10 / 11))]
    have hmono {g : Ω → ℝ} {a b : ℝ} (hab : a ≤ b) :
        eLpNorm g (ENNReal.ofReal a) P ≤ eLpNorm g (ENNReal.ofReal b) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hab)
    have hT := hmono (g := T) (show p ≤ q by linarith only [hqp, hp]) |>.trans hTnorm
    have hθsq := norm_rpow (X := θ) (p := p) hp0.le (by norm_num : (0 : ℝ) < 2) hBθ.le
      ((hmono (g := θ) (show p * 2 ≤ q by linarith only [hqp, hp])).trans hθnorm)
    have hΛpow := norm_rpow (X := Λ) (p := p * (11 / 10)) (by positivity)
      (by norm_num : (0 : ℝ) < 10 / 11) (mul_nonneg hL.le hB)
      (by rwa [show p * (11 / 10) * (10 / 11) = p by ring])
    have hHold : (11 * p).HolderTriple (p * (11 / 10)) p := by
      refine ⟨?_, by positivity, by positivity⟩
      field_simp
      ring
    have hprod := norm_mul hHold hBθ.le ((hmono (g := θ) hqp).trans hθnorm) hΛpow
    have hU := norm_add hp (by positivity [hBθ, hBE]) (by positivity [hBθ, hL])
      (norm_add hp (by positivity [hBE]) (by positivity)
        (norm_add hp zero_le_one (by positivity [hBE])
          ((norm_const_prob (P := P) hp0 1).le.trans (by rw [abs_one])) hT)
        hθsq) hprod
    have hVnorm := eLpNorm_mono_enorm_ae (p := ENNReal.ofReal p)
      (aemeasurable_spatialSup hV hl0 hlt hVper (zero_le_one.trans hr)).aestronglyMeasurable
      (g := fun ω => 35000 * h * U ω) (by
        filter_upwards [ha, hθae, hTae] with ω hω hθω hTω
        have hu : 0 ≤ U ω := by dsimp only [U]; positivity [hTω.1, zero_le_one.trans hθω.1]
        simpa only [enorm_eq_self, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg (by positivity : 0 ≤ 35000 * h * U ω)] using hω)
    dsimp only [N]
    rw [← spatial_stationary_norm hξ hw.d_pos hw.v_pos.le hdl hlt hμ hH hmap hind ht0
      (zero_le_one.trans hr) (ENNReal.ofReal p)]
    refine (hVnorm.trans (norm_smul (by positivity : 0 ≤ 35000 * h) hU)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hhr : h ≤ 2 * r ^ (3 / 4 : ℝ) := by
      dsimp only [h, R]
      rw [Real.mul_rpow (by norm_num) hr0.le]
      have h₂ : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    rw [Real.mul_rpow hL.le hB, Real.rpow_two]
    dsimp only [A]
    have hU0 : 0 ≤ 1 + 80 * BE + Bθ ^ 2 + Bθ * (L ^ (10 / 11 : ℝ) * B ^ (10 / 11 : ℝ)) := by positivity
    calc
      _ ≤ 70000 * (1 + 80 * BE + Bθ ^ 2 + Bθ * (L ^ (10 / 11 : ℝ) * B ^ (10 / 11 : ℝ))) *
          r ^ (3 / 4 : ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hhr hU0]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [Real.rpow_nonneg hB (10 / 11),
          mul_nonneg (show 0 ≤ 1 + 80 * BE + Bθ ^ 2 by positivity) (Real.rpow_nonneg hB (10 / 11)),
          show 0 ≤ Bθ * L ^ (10 / 11 : ℝ) by positivity]
  have hbound := close_spatial_bootstrap hK.le hA hNseed hstep r hr
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

end KPZ.BoundedInputProof.SmallTorus
