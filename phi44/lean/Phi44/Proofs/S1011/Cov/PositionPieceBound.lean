module

public import Phi44.Proofs.S1011.Cov.DirectionGeometry
public import Phi44.Proofs.S1011.Cov.PositionLine
public import Phi44.Proofs.S1011.Cov.FourierPiece
public import Phi44.Proofs.S1011.Cov.CutoffDerivatives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The Fourier estimate on a single localized piece at a fixed dilation,
from the slice estimates in paper lines 3225–3227. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set Metric
open scoped ContDiff

private theorem volume_momentum_ball (p : Fin 4 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r) = (2 * r) ^ 4 := by
  have he : closedBall p r = Icc (fun i => p i - r) (fun i => p i + r) := by
    rw [closedBall_pi p hr, ← Set.pi_univ_Icc]
    congr 1
    funext i
    exact Real.closedBall_eq_Icc
  rw [Measure.real, he, Real.volume_Icc_pi_toReal (fun i => by linarith only [hr])]
  simp only [show ∀ x : ℝ, x + r - (x - r) = 2 * r from fun x => by ring,
    Fin.prod_const]

private theorem direction_norm (j : Fin 4) : ‖covariance_direction j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact covariance_direction_coordinate j i

private theorem line_support_subset {η : (Fin 4 → ℝ) → ℂ} {K : Set (Fin 4 → ℝ)}
    (hk : IsClosed K) (hη : tsupport η ⊆ K) {p : ℝ → (Fin 4 → ℝ)} (hp : Continuous p) :
    tsupport (fun t => η (p t)) ⊆ {t | p t ∈ K} := by
  apply closure_minimal _ (hk.preimage hp)
  intro t ht
  exact hη (subset_tsupport _ ht)

/-- From the annular estimate and the Poisson representations, a cut-off
Fourier piece costs one inverse square of its scale and gains three
inverse powers of the position frequency. -/
public theorem covariance_position_piece
    {b : ℝ} (hb : 8 ≤ b) (high : Bool) (c : Fin 4 → ℝ)
    (hmin : b⁻¹ ≤ euclidNorm c) (hmax : high = true → euclidNorm c ≤ b)
    (hbox : high = false → ∀ i, |c i| ≤ Real.pi + 1 / 8)
    {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ closedBall c (1 / (100 * b))) :
    ∃ B > (0 : ℝ), ∀ {l : ℝ}, 0 < l → l ≤ 1 → (high = true → l ≤ b⁻¹) →
      (high = false → l = 1) →
      ∀ {G : (Fin 4 → ℝ) → ℝ}, Measurable G →
      (∀ j : Fin 4, ∀ᵐ q : Fin 3 → ℝ,
        IsPoissonSlice (fun t => G (covariance_directionCoordinates j (q, t))) (j = 0)) →
      ∀ {ν a E : ℝ}, (3 / 4 : ℝ) ≤ ν → ν ≤ 5 / 4 → 0 ≤ E →
      (∀ᵐ p : Fin 4 → ℝ, b⁻¹ ^ 6 < l⁻¹ ^ 2 * latticeSymbol p →
        (high = true → l⁻¹ ^ 2 * latticeSymbol p < b ^ 4 / 4) →
        |latticeSymbol p * G p - ν⁻¹| ≤ E) →
      ∀ x : Site, (∀ i, 0 ≤ x i) → siteNorm x ≤ 2 * (x 0 : ℝ) → 0 < siteNorm x →
      Integrable (fun p : Fin 4 → ℝ => ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)) ∧
      ‖∫ p : Fin 4 → ℝ, exp (I * (momentumDot p x : ℂ)) *
        ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)‖ ≤
        B * (E + |ν⁻¹ - a|) * l ^ 2 * min 1 ((l * siteNorm x)⁻¹ ^ 3) := by
  let r := 1 / (100 * b)
  let c₀ := 1 / (2000 * b ^ 2)
  let H := 2 * b + 2
  have hb₀ : 0 < b := by linarith only [hb]
  have hr : 0 < r := by dsimp only [r]; positivity
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  obtain ⟨j, hgeo⟩ := covariance_direction_ball hb high c hmin hmax hbox
  obtain ⟨J, hJ, hline⟩ := covariance_position_line hc₀ hH hr
  let ψ (p : Fin 4 → ℝ) : ℂ := χ p
  have hψ : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp hχ
  have hψs : tsupport ψ ⊆ closedBall c r := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    apply hs (subset_tsupport _ ?_)
    exact fun h => hp (by simp only [ψ, h, ofReal_zero])
  have hcomp : HasCompactSupport ψ := (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport ψ) hψs
  obtain ⟨M, hM, hcut⟩ := covariance_cutoff_line_bound hψ hcomp
  let B := (8 * M * J) * (2 * r) ^ 4 * 8
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro l hl hl₁ hlh hll G hG hP ν a E hν hν₁ hE htest x hx hx₀ hxpos
  let W := E + |ν⁻¹ - a|
  have hW : 0 ≤ W := add_nonneg hE (abs_nonneg _)
  let Echart := covariance_directionCoordinates j
  let d := covariance_direction j
  let K := closedBall (l • c) (r * l)
  have hK : IsCompact K := isCompact_closedBall _ _
  let η (p : Fin 4 → ℝ) := ψ (l⁻¹ • p)
  have hη : ContDiff ℝ ∞ η := hψ.comp (show ContDiff ℝ ∞ (fun p : Fin 4 → ℝ => l⁻¹ • p) by fun_prop)
  have hηs : tsupport η ⊆ K := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    have hh := hψs (subset_tsupport ψ hp)
    have hdist : dist (l⁻¹ • p) c ≤ r := mem_closedBall.mp hh
    have hEq : dist p (l • c) = l * dist (l⁻¹ • p) c := by
      rw [dist_eq_norm, dist_eq_norm, ← norm_smul_of_nonneg hl.le, smul_sub, smul_smul,
        mul_inv_cancel₀ hl.ne', one_smul]
    exact mem_closedBall.mpr (by rw [hEq, mul_comm r]; exact mul_le_mul_of_nonneg_left hdist hl.le)
  let A (p : Fin 4 → ℝ) := η p * ((G p - a * (latticeSymbol p)⁻¹ : ℝ) : ℂ)
  have hωm : Measurable latticeSymbol := by unfold latticeSymbol; fun_prop
  have hAm : Measurable A := hη.continuous.measurable.mul
    (continuous_ofReal.measurable.comp (hG.sub (measurable_const.mul hωm.inv)))
  have hAI : Integrable A := by
    have hOn : IntegrableOn A K := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      apply Integrable.of_bound hAm.aestronglyMeasurable (M * (W / (c₀ * l ^ 2)))
      filter_upwards [ae_restrict_of_ae htest, ae_restrict_mem hK.measurableSet] with p hp hpK
      obtain ⟨_, _, _, hgeom⟩ := hgeo hl hl₁ hlh hll p (mem_closedBall.mp hpK)
      have hh := hgeom 0 (by simpa only [abs_zero] using mul_nonneg hr.le hl.le)
      simp only [zero_smul, add_zero] at hh
      obtain ⟨hlo, hhi, hω, _⟩ := hh
      have hω₀ : 0 < latticeSymbol p := (by positivity : 0 < c₀ * l ^ 2).trans_le hω
      have hA : |G p - a * (latticeSymbol p)⁻¹| ≤ W / (c₀ * l ^ 2) := by
        have he : G p - a * (latticeSymbol p)⁻¹ = (latticeSymbol p * G p - a) / latticeSymbol p := by
          field_simp [hω₀.ne']
        rw [he, abs_div, abs_of_pos hω₀]
        refine (div_le_div_of_nonneg_right ((abs_sub_le (latticeSymbol p * G p) ν⁻¹ a).trans ?_) hω₀.le).trans
          (div_le_div_of_nonneg_left hW (by positivity) hω)
        exact add_le_add (hp hlo hhi) le_rfl
      have hηb : ‖η p‖ ≤ M := by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero, pow_zero, mul_one] using
          hcut (l⁻¹ • p) (0 : Fin 4 → ℝ) 0 0 (by omega)
      change ‖η p * ((G p - a * (latticeSymbol p)⁻¹ : ℝ) : ℂ)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul hηb (by simpa only [norm_real, Real.norm_eq_abs] using hA) (norm_nonneg _) hM.le
    have hout : K.indicator A = A := by
      funext p
      by_cases hp : p ∈ K
      · exact indicator_of_mem hp _
      · rw [indicator_of_notMem hp]
        have hz : η p = 0 := by
          by_contra hn
          exact hp (hηs (subset_tsupport _ hn))
        change 0 = η p * _
        rw [hz, zero_mul]
    exact hout ▸ (integrable_indicator_iff hK.measurableSet).mpr hOn
  have hAI' : Integrable (fun p : Fin 4 → ℝ =>
      ((χ (l⁻¹ • p) * (G p - a * (latticeSymbol p)⁻¹) : ℝ) : ℂ)) := by
    simpa only [A, η, ψ, ofReal_mul] using hAI
  refine ⟨hAI', ?_⟩
  have htestLine := covariance_ae_on_slices Echart htest
  let k := covariance_directionFrequency j x
  have hkge := covariance_directionFrequency_lower x j hx hx₀
  have hkpos : 0 < (k : ℝ) := (half_pos hxpos).trans_le hkge
  have hk : k ≠ 0 := by exact_mod_cast hkpos.ne'
  let X := (8 * M * J) * W
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hlines : ∀ᵐ q : Fin 3 → ℝ, ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ t : ℝ, A (Echart (q, t)) = f t) ∧
      (∀ n : ℕ, Function.support (iteratedDeriv n f) ⊆ {t | Echart (q, t) ∈ K}) ∧
      (∀ t, ‖f t‖ ≤ X / l ^ 2) ∧ (∀ t, ‖iteratedDeriv 3 f t‖ ≤ X / l ^ 5) := by
    filter_upwards [hP j, htestLine] with q hq htq
    obtain ⟨Θ, hΘf, hΘ, hΘr, hGa⟩ := hq
    let : IsFiniteMeasure Θ := hΘf
    let p (t : ℝ) := Echart (q, t)
    let disp (t : ℝ) := latticeSymbol (p t)
    let cut (t : ℝ) := η (p t)
    let U (t : ℝ) : ℂ := ((∫ w, poissonSliceKernel w t ∂Θ : ℝ) - (ν * disp t)⁻¹ : ℝ)
    let V (t : ℝ) : ℂ := ((disp t)⁻¹ : ℝ)
    let err (t : ℝ) := U t + ((ν⁻¹ - a : ℝ) : ℂ) * V t
    let f (t : ℝ) := cut t * err t
    have hp : ContDiff ℝ ∞ p := Echart.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hcutD : ContDiff ℝ ∞ cut := hη.comp hp
    have hcutS : tsupport cut ⊆ {t | p t ∈ K} :=
      line_support_subset isClosed_closedBall hηs hp.continuous
    have hcutDer (t : ℝ) (n : ℕ) (hn : n ≤ 3) : ‖iteratedDeriv n cut t‖ ≤ M / l ^ n := by
      have he : cut = fun t => ψ ((l⁻¹ • p 0) + t • (l⁻¹ • d)) := by
        funext t
        have h := covariance_direction_chart_add j q 0 t
        rw [zero_add] at h
        change p t = p 0 + t • d at h
        change ψ (l⁻¹ • p t) = _
        rw [h, smul_add, smul_comm l⁻¹ t]
      rw [he]
      have hdn : ‖l⁻¹ • d‖ ≤ l⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hl.le) (direction_norm _)
      calc
        _ ≤ M * ‖l⁻¹ • d‖ ^ n := hcut _ _ t n hn
        _ ≤ _ := by
          rw [div_eq_mul_inv, ← inv_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdn n) hM.le
    have hDer (t : ℝ) (ht : t ∈ tsupport cut) :
        ContDiffAt ℝ ∞ err t ∧ ∀ n : ℕ, n ≤ 3 →
          ‖iteratedDeriv n err t‖ ≤ (J * W) / l ^ (2 + n) := by
      have hpK := hcutS ht
      obtain ⟨hsep, hsep', hsin, hrest⟩ := hgeo hl hl₁ hlh hll (p t) (mem_closedBall.mp hpK)
      have hpar : covariance_directionParameter j (p t) = t := covariance_direction_parameter_apply j q t
      rw [hpar] at hsep hsep' hsin
      have hzero := hrest 0 (by simpa only [abs_zero] using mul_nonneg hr.le hl.le)
      have hω₀ : c₀ * l ^ 2 ≤ disp t := by simpa only [zero_smul, add_zero] using hzero.2.2.1
      have hpw (t' : ℝ) : p t + (t' - t) • d = p t' := by
        have he := covariance_direction_chart_add j q t (t' - t)
        rw [add_sub_cancel] at he
        exact he.symm
      have htω (t' : ℝ) (ht' : |t' - t| < r * l) :
          c₀ * l ^ 2 ≤ disp t' ∧ disp t' ≤ H ^ 2 * l ^ 2 := by
        have hh := (hrest (t' - t) ht'.le).2.2
        change c₀ * l ^ 2 ≤ latticeSymbol (p t + (t' - t) • d) ∧ _ at hh
        rw [hpw] at hh
        exact hh
      have htE : ∀ᵐ t' : ℝ, |t' - t| < r * l →
          |disp t' * G (p t') - ν⁻¹| ≤ E := by
        filter_upwards [htq] with t' htq ht'
        have hh := hrest _ ht'.le
        rw [hpw] at hh
        exact htq hh.1 hh.2.1
      obtain ⟨⟨hU, hUder⟩, ⟨hV, hVder⟩⟩ :=
        hline hl hl₁ j q Θ hΘ hΘr (hGa.mono fun _ h => h.2) hν hν₁ hE hsep hsep' hsin hω₀ htω htE
      have hVs : ContDiffAt ℝ ∞ (fun t => ((ν⁻¹ - a : ℝ) : ℂ) * V t) t := contDiffAt_const.mul hV
      refine ⟨hU.add hVs, fun n hn => ?_⟩
      have hn' : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
      change ‖iteratedDeriv n (fun t => U t + ((ν⁻¹ - a : ℝ) : ℂ) * V t) t‖ ≤ _
      rw [iteratedDeriv_fun_add (hU.of_le hn') (hVs.of_le hn'), iteratedDeriv_const_mul_field]
      calc
        _ ≤ ‖iteratedDeriv n U t‖ + |ν⁻¹ - a| * ‖iteratedDeriv n V t‖ := by
          simpa only [norm_mul, norm_real, Real.norm_eq_abs] using norm_add_le
            (iteratedDeriv n U t) (((ν⁻¹ - a : ℝ) : ℂ) * iteratedDeriv n V t)
        _ ≤ _ := (add_le_add (hUder n hn) (mul_le_mul_of_nonneg_left (hVder n hn) (abs_nonneg _))).trans_eq
          (by dsimp only [W]; ring)
    have hf := covariance_slice_cutoff_smooth hcutD fun t ht => (hDer t ht).1
    have hfS (n : ℕ) : Function.support (iteratedDeriv n f) ⊆ {t | p t ∈ K} :=
      (subset_tsupport _).trans ((hf.2 n).trans hcutS)
    have he : ∀ᵐ t : ℝ, A (p t) = f t := by
      filter_upwards [hGa] with t ht
      change η (p t) * ((G (p t) - a * (disp t)⁻¹ : ℝ) : ℂ) =
        η (p t) * (U t + ((ν⁻¹ - a : ℝ) : ℂ) * V t)
      congr 1
      dsimp only [U, V]
      rw [ht.2, ← ofReal_mul, ← ofReal_add]
      apply congrArg ofReal
      rw [mul_inv]
      ring
    have hfb (n : ℕ) (hn : n ≤ 3) (t : ℝ) : ‖iteratedDeriv n f t‖ ≤ X / l ^ (2 + n) := by
      by_cases ht : t ∈ tsupport cut
      · have hbnd := covariance_cutoff_product_bound hl hM.le (mul_nonneg hJ.le hW)
          hcutD.contDiffAt (hDer t ht).1 (fun n hn => hcutDer t n hn) (hDer t ht).2 n hn
        exact hbnd.trans_eq (by dsimp only [X]; ring)
      · have hz : iteratedDeriv n f t = 0 := by
          by_contra h
          exact ht (hf.2 n (subset_tsupport _ h))
        rw [hz, norm_zero]
        positivity
    refine ⟨f, hf.1, he, hfS, ?_, ?_⟩
    · simpa only [iteratedDeriv_zero, add_zero] using fun t => hfb 0 (by omega) t
    · exact fun t => hfb 3 (by omega) t
  have hpiece := covariance_fourier_piece Echart hK x k hk
    (fun q => momentumDot (Echart (q, 0)) x) (covariance_direction_phase x j) hAI hlines
  have hvol : volume.real K = (2 * r * l) ^ 4 := by
    have h := volume_momentum_ball (l • c) (mul_nonneg hr.le hl.le)
    simpa only [← mul_assoc] using h
  have hminB : min (X / l ^ 2) (X / l ^ 5 / |(k : ℝ)| ^ 3) ≤
      (8 * X / l ^ 2) * min 1 ((l * siteNorm x)⁻¹ ^ 3) := by
    have hkk : (0 : ℝ) < k := hkpos
    have hdx : siteNorm x ^ 3 / 8 ≤ |(k : ℝ)| ^ 3 := by
      have h := pow_le_pow_left₀ (half_pos hxpos).le hkge 3
      rw [abs_of_pos hkk, div_pow] at *
      norm_num at h
      exact h
    rcases le_total 1 ((l * siteNorm x)⁻¹ ^ 3) with h | h
    · rw [min_eq_left h, mul_one]
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (by linarith only [hX]) (sq_nonneg _))
    · rw [min_eq_right h]
      refine (min_le_right _ _).trans ?_
      calc
        _ ≤ X / l ^ 5 / (siteNorm x ^ 3 / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdx
        _ = _ := by field_simp [hl.ne', hxpos.ne']
  simp only [ofReal_mul]
  change ‖∫ p, exp (I * (momentumDot p x : ℂ)) * A p‖ ≤ _
  rw [hvol] at hpiece
  refine hpiece.trans ((mul_le_mul_of_nonneg_right hminB (by positivity)).trans_eq ?_)
  change _ = B * W * l ^ 2 * min 1 ((l * siteNorm x)⁻¹ ^ 3)
  dsimp only [B, X]
  field_simp [hl.ne']

end Phi44.Proofs
