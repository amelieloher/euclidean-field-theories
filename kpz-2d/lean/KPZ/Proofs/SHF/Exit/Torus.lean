module

public import KPZ.Defs.Products
import KPZ.Proofs.Strong.TorusPlaneGain
import KPZ.Proofs.Strong.TorusPlane
import KPZ.Proofs.Foundations.CellCoupling
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Proposition 7.2 of the SHF paper, Step 1: from the plane to a torus

`paper-shf/sections/07-polymer.tex:92`: "We couple the noise of the plane with that of the torus
`𝕋_L` as before [ALstrong, (7.2)]. By the proof of [ALstrong, Corollary 7.3], as `L → ∞` the gain
`G^{(L)}_{0,T_k}(x,x)` of the torus converges in probability to that of the plane, for `x = 0` and
`x = z_k`. By Fatou's lemma there is `L_k ≥ k 𝔯_{v_k}(T_k)` with
`‖G^{(L_k)}(z_k,z_k) - G^{(L_k)}(0,0)‖₂ > ¾ C λ^{δ/4} A`."

Lean form (`exists_torus_gap`): if `‖c (G(z,z) - G(0,0))‖₂ > a` on the plane, then for every `L₁`
there are a finite side `l ≥ L₁` and a regular white noise on the torus of side `l` with
`‖c (G^{(l)}(z,z) - G^{(l)}(0,0))‖₂ > ¾ a`. The coupled pair of noises
(`Foundations.CellCoupling`) lives on a new probability space for each side, so instead of Fatou's
lemma along `L → ∞` the proof truncates: `‖min(|D|, K)‖₂ > a` for some `K`
(`exists_trunc_lt`, monotone convergence), this number is a function of the law of the two plane
gains (`Foundations.TwoEndedLaw`), and the convergence in probability of the torus gains
(`Strong.torusPlaneGain`) moves it by at most `2|c|ε + K (2ε)^{1/2}`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.SHF.ExitProof

/-- The difference `c (G_{0,T}(z,z) - G_{0,T}(0,0))` of two two-ended heights, for any side. -/
@[expose] public noncomputable def heightGap (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type}
    [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (z : Plane) (c : ℝ) (ω : Ω) : ℝ :=
  c * (twoEndedHeight η d v ξ 0 T z z ω - twoEndedHeight η d v ξ 0 T 0 0 ω)

/-- `|min(|a|,K) - min(|b|,K)| ≤ min(|a - b|, K)`. -/
private theorem abs_trunc_sub_le {K : ℝ} (hK : 0 ≤ K) (a b : ℝ) :
    |min |a| K - min |b| K| ≤ |a - b| ∧ |min |a| K - min |b| K| ≤ K := by
  have h1 := abs_min_sub_min_le_max |a| K |b| K
  simp only [sub_self, abs_zero] at h1
  have h2 : max |(|a| - |b|)| 0 ≤ |a - b| := max_le (abs_abs_sub_abs_le_abs_sub a b) (abs_nonneg _)
  refine ⟨h1.trans h2, ?_⟩
  rw [abs_le]
  constructor
  · linarith [le_min (abs_nonneg a) hK, min_le_right |b| K]
  · linarith [min_le_right |a| K, le_min (abs_nonneg b) hK]

/-- Truncation by monotone convergence: if `‖f‖₂ > a` there is `K ≥ 1` with
`‖min(|f|, K)‖₂ > a`. -/
private theorem exists_trunc_lt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) {a : ℝ≥0∞} (ha : a < eLpNorm f 2 P) :
    ∃ K : ℝ, 1 ≤ K ∧ a < eLpNorm (fun ω => min |f ω| K) 2 P := by
  let g : ℕ → Ω → ℝ := fun n ω => min |f ω| n
  have hg (n : ℕ) : AEStronglyMeasurable (g n) P := (hf.norm.inf aestronglyMeasurable_const)
  have hlim : ∀ ω, Tendsto (fun n => g n ω) atTop (𝓝 |f ω|) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f ω|⌉₊] with n hn
    exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))).symm
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) hg (fun ω => |f ω|) hf.norm
    (ae_of_all _ hlim)
  have hnorm : eLpNorm (fun ω => |f ω|) 2 P = eLpNorm f 2 P := by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm f hf
  rw [hnorm] at hle
  obtain ⟨n, hn1, hn⟩ := ((eventually_ge_atTop 1).and
    (eventually_lt_of_lt_liminf (ha.trans_le hle))).exists
  exact ⟨n, by exact_mod_cast hn1, hn⟩

variable {η : Mollifier} {d v : ℝ}

/-- The height gap is measurable. -/
public theorem measurable_heightGap (hd : 0 < d) (hv : 0 ≤ v) {l : ℝ≥0∞}
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) {T : ℝ}
    (hT : 2 ≤ T) (z : Plane) (c : ℝ) : Measurable (heightGap η d v ξ T z c) := by
  have h := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ 0 T (by linarith)).2.1
  exact measurable_const.mul ((h z z).sub (h 0 0))

/-- The truncated gap has the same `L²` norm for any two white noises on the plane. -/
private theorem eLpNorm_trunc_congr (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace ⊤ → Ω' → ℝ} (hξ' : IsWhiteNoise ⊤ ξ' P') {T : ℝ} (hT : 2 ≤ T) (z : Plane)
    (c K : ℝ) :
    eLpNorm (fun ω => min |heightGap η d v ξ T z c ω| K) 2 P =
      eLpNorm (fun ω => min |heightGap η d v ξ' T z c ω| K) 2 P' := by
  let s : Fin 2 → ℝ := fun _ => 0
  let t : Fin 2 → ℝ := fun _ => T
  let x : Fin 2 → Plane := ![z, 0]
  have hst : ∀ k, s k + 2 ≤ t k := fun _ => by simp [s, t]; linarith
  have hlaw := Foundations.twoEndedLaw η d v ⊤ hd hv le_top Ω P ξ hξ Ω' P' ξ' hξ' 2 s t x x hst
  let F : (Fin 2 → ℝ) → ℝ := fun w => min |c * (w 0 - w 1)| K
  have hF : Continuous F := by fun_prop
  have hV {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      Measurable fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (x k) ω :=
    Measurable.of_eval fun k =>
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ (s k) (t k) (hst k)).2.1 _ _
  have heq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) :
      eLpNorm (fun ω => min |heightGap η d v ξ T z c ω| K) 2 P =
        eLpNorm F 2 (P.map fun ω k => twoEndedHeight η d v ξ (s k) (t k) (x k) (x k) ω) := by
    rw [eLpNorm_map_measure hF.aestronglyMeasurable (hV hξ).aemeasurable]
    congr 1
  rw [heq hξ, heq hξ', hlaw]

/-- **Step 1 of the proof of Proposition 7.2: from the plane to a torus.** -/
public theorem exists_torus_gap (hd : 0 < d) (hv : 0 ≤ v) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {T : ℝ} (hT : 2 ≤ T) (z : Plane) (c : ℝ) {a : ℝ} (ha : 0 < a)
    (hgap : ENNReal.ofReal a < eLpNorm (heightGap η d v ξ T z c) 2 P) (L₁ : ℝ) :
    ∃ l : ℝ≥0∞, ENNReal.ofReal L₁ ≤ l ∧ l < ⊤ ∧ ENNReal.ofReal d ≤ l ∧
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξl : NoiseSpace l → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ IsRegularWhiteNoise l ξl P' ∧
        ENNReal.ofReal (3 / 4 * a) < eLpNorm (heightGap η d v ξl T z c) 2 P' := by
  have hmeas := measurable_heightGap (η := η) hd hv le_top hξ hT z c
  obtain ⟨K, hK1, hK⟩ := exists_trunc_lt hmeas.aestronglyMeasurable hgap
  have hK0 : 0 < K := by linarith
  set f : Ω → ℝ := fun ω => min |heightGap η d v ξ T z c ω| K
  have hfin : eLpNorm f 2 P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (P Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K)
      (by simp) (eLpNorm_le_of_ae_bound ?_ (ae_of_all _ fun ω => ?_))
    · exact (hmeas.aestronglyMeasurable.norm.inf aestronglyMeasurable_const)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK0.le)]
      exact min_le_right _ _
  set β := (eLpNorm f 2 P).toReal
  have hβ : a < β := (ENNReal.ofReal_lt_iff_lt_toReal ha.le hfin).1 hK
  set δ' := β - 3 / 4 * a
  have hδ' : 0 < δ' := by simp only [δ']; linarith
  set ε := min (δ' / (8 * (|c| + 1))) (δ' ^ 2 / (32 * K ^ 2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 2 * |c| * ε ≤ δ' / 4 := by
    have h := min_le_left (δ' / (8 * (|c| + 1))) (δ' ^ 2 / (32 * K ^ 2))
    have hc := abs_nonneg c
    calc 2 * |c| * ε ≤ 2 * |c| * (δ' / (8 * (|c| + 1))) := by gcongr
      _ = δ' / 4 * (|c| / (|c| + 1)) := by field_simp; ring
      _ ≤ δ' / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ = δ' / 4 := mul_one _
  have hε2 : K * (2 * ε) ^ (1 / 2 : ℝ) ≤ δ' / 4 := by
    have h := min_le_right (δ' / (8 * (|c| + 1))) (δ' ^ 2 / (32 * K ^ 2))
    rw [← Real.sqrt_eq_rpow]
    have h2 : 2 * ε ≤ (δ' / (4 * K)) ^ 2 := by
      calc 2 * ε ≤ 2 * (δ' ^ 2 / (32 * K ^ 2)) := by gcongr
        _ = (δ' / (4 * K)) ^ 2 := by field_simp; ring
    calc K * Real.sqrt (2 * ε) ≤ K * Real.sqrt ((δ' / (4 * K)) ^ 2) := by gcongr
      _ = δ' / 4 := by
        rw [Real.sqrt_sq (by positivity)]
        field_simp
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨L₀, hL₀⟩ := Strong.torusPlaneGain η d v hd hv 0 T (by linarith) 0 0 ε hε
  obtain ⟨L₀', hL₀'⟩ := Strong.torusPlaneGain η d v hd hv 0 T (by linarith) z z ε hε
  set R := max (max L₀ L₀') (max L₁ d)
  set l : ℝ≥0∞ := ENNReal.ofReal R
  have hR : d ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hl0 : 0 < l := ENNReal.ofReal_pos.2 (hd.trans_le hR)
  have hdl : ENNReal.ofReal d ≤ l := ENNReal.ofReal_le_ofReal hR
  obtain ⟨Ω', mΩ', P', ξt, ξp, hP', hξt, hξp, hcoup⟩ :=
    Foundations.cellCoupling η l hl0 ENNReal.ofReal_lt_top
  refine ⟨l, ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)),
    ENNReal.ofReal_lt_top, hdl, Ω', mΩ', P', ξt, hP', hξt, ?_⟩
  have hc (x : Plane) := hcoup d v hd hv hdl 0 T hT0 (Icc (0 + 1) (T - 1))
    (Strong.isActiveSet_Icc _ _) x x
  have h0 := hL₀ l (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
    ENNReal.ofReal_lt_top hdl Ω' P' ξt ξp hξt hξp (hc 0)
  have hz := hL₀' l (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _)))
    ENNReal.ofReal_lt_top hdl Ω' P' ξt ξp hξt hξp (hc z)
  -- the law of the truncated gap of the coupled plane noise
  have hlaw := eLpNorm_trunc_congr (η := η) hd hv hξ hξp.toIsWhiteNoise hT z c K
  -- the bad event
  have hGt := (Foundations.twoEndedConvex η d v l hd hv hdl Ω' P' ξt hξt.toIsWhiteNoise 0 T
    (by linarith)).2.1
  have hGp := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω' P' ξp hξp.toIsWhiteNoise 0 T
    (by linarith)).2.1
  set B := {ω | ε ≤ |twoEndedHeight η d v ξt 0 T 0 0 ω - twoEndedHeight η d v ξp 0 T 0 0 ω|} ∪
    {ω | ε ≤ |twoEndedHeight η d v ξt 0 T z z ω - twoEndedHeight η d v ξp 0 T z z ω|}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((hGt 0 0).sub (hGp 0 0)))).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp
        ((hGt z z).sub (hGp z z))))
  have hPB : P' B ≤ ENNReal.ofReal (2 * ε) := by
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
    exact add_le_add h0 hz
  set ft : Ω' → ℝ := fun ω => min |heightGap η d v ξt T z c ω| K
  set fp : Ω' → ℝ := fun ω => min |heightGap η d v ξp T z c ω| K
  have hpt (ω : Ω') : ‖fp ω - ft ω‖ ≤ 2 * |c| * ε + B.indicator (fun _ => K) ω := by
    obtain ⟨h1, h2⟩ := abs_trunc_sub_le hK0.le (heightGap η d v ξp T z c ω)
      (heightGap η d v ξt T z c ω)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have : 0 ≤ 2 * |c| * ε := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
      refine h1.trans ?_
      have he : heightGap η d v ξp T z c ω - heightGap η d v ξt T z c ω =
          c * ((twoEndedHeight η d v ξp 0 T z z ω - twoEndedHeight η d v ξt 0 T z z ω) -
            (twoEndedHeight η d v ξp 0 T 0 0 ω - twoEndedHeight η d v ξt 0 T 0 0 ω)) := by
        simp only [heightGap]
        ring
      rw [he, abs_mul]
      have h3 := abs_sub (twoEndedHeight η d v ξp 0 T z z ω - twoEndedHeight η d v ξt 0 T z z ω)
        (twoEndedHeight η d v ξp 0 T 0 0 ω - twoEndedHeight η d v ξt 0 T 0 0 ω)
      rw [abs_sub_comm (twoEndedHeight η d v ξp 0 T z z ω), abs_sub_comm
        (twoEndedHeight η d v ξp 0 T 0 0 ω)] at h3
      have h4 : |(twoEndedHeight η d v ξp 0 T z z ω - twoEndedHeight η d v ξt 0 T z z ω) -
          (twoEndedHeight η d v ξp 0 T 0 0 ω - twoEndedHeight η d v ξt 0 T 0 0 ω)| ≤ 2 * ε := by
        linarith [hω.1, hω.2]
      calc |c| * _ ≤ |c| * (2 * ε) := by gcongr
        _ = 2 * |c| * ε := by ring
  have hmt : Measurable ft := (continuous_abs.measurable.comp
    (measurable_heightGap (η := η) hd hv hdl hξt.toIsWhiteNoise hT z c)).min measurable_const
  have hmp : Measurable fp := (continuous_abs.measurable.comp
    (measurable_heightGap (η := η) hd hv le_top hξp.toIsWhiteNoise hT z c)).min
      measurable_const
  have hdiff : eLpNorm (fp - ft) 2 P' ≤
      ENNReal.ofReal (2 * |c| * ε) + ENNReal.ofReal (K * (2 * ε) ^ (1 / 2 : ℝ)) := by
    calc eLpNorm (fp - ft) 2 P'
        ≤ eLpNorm ((fun _ => 2 * |c| * ε) + B.indicator (fun _ => K)) 2 P' :=
          eLpNorm_mono_real (hmp.sub hmt).aestronglyMeasurable fun ω => by
            simpa only [Pi.add_apply, Pi.sub_apply] using hpt ω
      _ ≤ eLpNorm (fun _ : Ω' => 2 * |c| * ε) 2 P' + eLpNorm (B.indicator fun _ => K) 2 P' :=
          eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal (2 * |c| * ε) + ENNReal.ofReal (K * (2 * ε) ^ (1 / 2 : ℝ)) := by
          gcongr
          · rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P'), measure_univ,
              ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
          · refine (eLpNorm_indicator_const_le K 2 hB.nullMeasurableSet).trans ?_
            rw [Real.enorm_eq_ofReal_abs, abs_of_pos hK0, ENNReal.ofReal_mul hK0.le,
              ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
            refine mul_le_mul_right ?_ _
            rw [show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num]
            exact ENNReal.rpow_le_rpow hPB (by norm_num)
  have htri : eLpNorm fp 2 P' ≤ eLpNorm ft 2 P' + eLpNorm (fp - ft) 2 P' := by
    have := eLpNorm_add_le (μ := P') (p := 2) (f := ft) (g := fp - ft) (by norm_num)
    rwa [add_sub_cancel] at this
  have htrunc : eLpNorm ft 2 P' ≤ eLpNorm (heightGap η d v ξt T z c) 2 P' := by
    refine eLpNorm_mono hmt.aestronglyMeasurable fun ω => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK0.le)]
    exact min_le_left _ _
  have hfp : eLpNorm fp 2 P' = ENNReal.ofReal β := by
    rw [← hlaw, ENNReal.ofReal_toReal hfin]
  by_contra hcon
  rw [not_lt] at hcon
  have hall : ENNReal.ofReal β ≤ ENNReal.ofReal (3 / 4 * a) +
      (ENNReal.ofReal (2 * |c| * ε) + ENNReal.ofReal (K * (2 * ε) ^ (1 / 2 : ℝ))) := by
    rw [← hfp]
    exact htri.trans (add_le_add (htrunc.trans hcon) hdiff)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hall
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hall
  simp only [δ'] at hε1 hε2
  linarith

end KPZ.SHF.ExitProof
