module

public import KPZ.Statements.Foundations.Regional
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Local versions of confined bridge masses and the probability of losing half the mass. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.DisjointPaths

def active (s t : ℝ) : Set ℝ := Icc (s + 1) (t - 1) ∩ Icc s t

def region (l : ℝ≥0∞) (d s t : ℝ) (x : Plane) (a : ℝ) : Set (ℝ × Plane) :=
  {p | p.1 ∈ active s t ∧ torusNorm l (p.2 - x) ≤ a + d / 8}

theorem measurable_region (l : ℝ≥0∞) (d s t : ℝ) (x : Plane) (a : ℝ) :
    MeasurableSet (region l d s t x a) := by
  have hm : Measurable (fun p : ℝ × Plane => torusNorm l (p.2 - x)) :=
    (Metric.continuous_infDist_pt (lattice l)).measurable.comp (measurable_snd.sub_const x)
  exact (measurable_fst (measurableSet_Icc.inter measurableSet_Icc)).inter
    (measurableSet_le hm measurable_const)

def diskPaths (s t : ℝ) (x : Plane) (a : ℝ) : Set Path :=
  {X | ∀ r ∈ active s t, X r ∈ Metric.closedBall x a}

private theorem measurable_diskPaths (s t : ℝ) (x : Plane) (a : ℝ) :
    MeasurableSet (diskPaths s t x a) := by
  have he : diskPaths s t x a = ⋂ r : active s t, (fun X : Path => X r) ⁻¹' Metric.closedBall x a := by
    ext X
    simp [diskPaths]
  rw [he]
  exact (isClosed_iInter fun r : active s t => Metric.isClosed_closedBall.preimage
    (continuous_eval_const (F := Path) (r : ℝ))).measurableSet

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]

def diskMass (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (s t : ℝ) (x y : Plane) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ X, (diskPaths s t x a).indicator (fun X => ENNReal.ofReal
    (weight η d v ξ (active s t) X ω)) X ∂bridge s t x y

theorem diskMass_le (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (s t : ℝ) (x y : Plane) (a : ℝ) (ω : Ω) :
    diskMass η d v ξ s t x y a ω ≤ twoEndedMass η d v ξ s t x y ω := by
  unfold diskMass twoEndedMass mass
  rw [Kernel.const_apply, lintegral_dirac]
  exact lintegral_mono fun _ => indicator_le_self' (fun _ _ => bot_le) _

variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    {η : Mollifier} {d v s t : ℝ}

theorem diskMass_version (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hst : s < t) (x y : Plane) (a : ℝ) :
    ∃ g : Ω → ℝ≥0∞, Measurable[noiseSigma ξ (region l d s t x a)] g ∧
      g =ᵐ[P] diskMass η d v ξ s t x y a := by
  obtain ⟨g, _, hEq, hlocal⟩ :=
    Foundations.diskMassLocality η d v l hd hv hdl Ω P ξ hξ _ measurableSet_Icc s t hst a
  obtain ⟨gx, hgx, hgxEq⟩ := hlocal x
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  let κ := Kernel.const Ω (Measure.dirac (x, (x, y)))
  refine ⟨fun ω => gx ((x, y), ω), hgx.comp (measurable_const.prodMk measurable_id), ?_⟩
  filter_upwards [hEq κ inferInstance, hgxEq ν inferInstance] with ω h₁ h₂
  dsimp only [κ, ν] at h₁ h₂
  simp only [Kernel.const_apply, ae_dirac_eq, eventually_pure] at h₁ h₂
  exact h₂.symm.trans h₁

omit [IsProbabilityMeasure P] in
private theorem measurable_bridgeWeight (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (ω : Ω) :
    Measurable (fun X : Path => ENNReal.ofReal (weight η d v ξ (active s t) X ω)) := by
  have hI : MeasurableSet (active s t) := measurableSet_Icc.inter measurableSet_Icc
  have hIb : Bornology.IsBounded (active s t) := (Metric.isBounded_Icc (s + 1) (t - 1)).subset
    inter_subset_left
  have hm : Measurable (fun p : Path × Ω => weight η d v ξ (active s t) p.1 p.2) :=
    Foundations.Measurability.measurable_weight (ξ := ξ) η hd hv
      (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hξ.measurable_uncurry hI hIb
  have hmap : Measurable (fun X : Path => (X, ω)) := measurable_id.prodMk measurable_const
  have hw := hm.comp hmap
  change Measurable (fun X : Path => weight η d v ξ (active s t) X ω) at hw
  exact ENNReal.measurable_ofReal.comp hw

private theorem diskHalf (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hst : s + 2 ≤ t) (x y : Plane) (a : ℝ) :
    P {ω | diskMass η d v ξ s t x y a ω <
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω))} ≤
      2 * sampledLaw η d v P ξ (Icc (s + 1) (t - 1)) s t
        (Kernel.const Ω (Measure.dirac (x, y))) (Prod.snd ⁻¹' (diskPaths s t x a)ᶜ) := by
  let U := diskPaths s t x a
  have hU : MeasurableSet U := measurable_diskPaths s t x a
  obtain ⟨K, hK, hμ, hKae⟩ :=
    SampledPath.sampledPath_fiber (η := η) (x := x) (y := y) hd hv hdl hξ hst
  let : IsMarkovKernel K := hK
  have hφ : Measurable (fun ω => K ω Uᶜ) := K.measurable_coe hU.compl
  let G := {ω | (2 : ℝ≥0∞)⁻¹ ≤ K ω Uᶜ}
  have hsub : {ω | diskMass η d v ξ s t x y a ω <
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω))}
      ≤ᵐ[P] G := by
    filter_upwards [hKae] with ω hω hw
    let z := Real.exp (twoEndedHeight η d v ξ s t x y ω)
    have hz : 0 < z := Real.exp_pos _
    have hW := measurable_bridgeWeight (η := η) (s := s) (t := t) hξ hd hv hdl ω
    have hKU : K ω U = (ENNReal.ofReal z)⁻¹ * diskMass η d v ξ s t x y a ω := by
      rw [hω, Real.exp_neg, ENNReal.ofReal_inv_of_pos hz, withDensity_apply _ hU]
      change (∫⁻ X in U, (ENNReal.ofReal z)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (active s t) X ω) ∂bridge s t x y) = _
      rw [lintegral_const_mul _ hW, diskMass, lintegral_indicator hU]
    have hle : K ω U ≤ (2 : ℝ≥0∞)⁻¹ := by
      rw [hKU]
      calc
        _ ≤ (ENNReal.ofReal z)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal z) :=
          by gcongr
        _ = _ := by
          rw [← mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne'
            ENNReal.ofReal_ne_top, mul_one]
    show (2 : ℝ≥0∞)⁻¹ ≤ K ω Uᶜ
    rw [measure_compl hU (measure_ne_top (K ω) U), measure_univ]
    calc
      (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by finiteness)).mp
        rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
        norm_num
      _ ≤ _ := tsub_le_tsub_left hle _
  have hmark : (2 : ℝ≥0∞)⁻¹ * P G ≤ ∫⁻ ω, K ω Uᶜ ∂P :=
    mul_meas_ge_le_lintegral hφ _
  rw [hμ, Measure.compProd_apply (measurable_snd hU.compl)]
  calc
    _ ≤ P G := measure_mono_ae hsub
    _ = 2 * ((2 : ℝ≥0∞)⁻¹ * P G) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * ∫⁻ ω, K ω Uᶜ ∂P := by gcongr

theorem diskMass_bad_le (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 < v)
    (hdl : ENNReal.ofReal d ≤ l) (hst : s + 2 ≤ t)
    {x y : Plane} {C c : ℝ}
    (htail : ∀ (z : ℝ), 0 ≤ z →
      sampledLaw η d v P ξ (Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x, y)))
        {p | ∃ r ∈ Icc s t, z * Real.sqrt ((t - s) * twoEndedGrowthSize η d v P ξ (t - s)) <
          ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ≤ ENNReal.ofReal (C * Real.exp (-c * z ^ 2)))
    {a b : ℝ} (hb : 0 ≤ b) (hxy : dist x y ≤ a)
    (hroot : b * Real.sqrt ((t - s) * twoEndedGrowthSize η d v P ξ (t - s)) ≤ a) :
    P {ω | diskMass η d v ξ s t x y (2 * a) ω <
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω))} ≤
      ENNReal.ofReal (2 * C * Real.exp (-c * b ^ 2)) := by
  have hdt : 0 < t - s := by linarith
  have hsub : Prod.snd ⁻¹' (diskPaths s t x (2 * a))ᶜ ⊆
      {p : Ω × Path | ∃ r ∈ Icc s t,
        b * Real.sqrt ((t - s) * twoEndedGrowthSize η d v P ξ (t - s)) <
          ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} := by
    intro p hp
    change ¬ ∀ r ∈ active s t, p.2 r ∈ Metric.closedBall x (2 * a) at hp
    push Not at hp
    obtain ⟨r, hr, hbad⟩ := hp
    refine ⟨r, hr.2, ?_⟩
    have hfrac : (r - s) / (t - s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hr.2.1) hdt.le, (div_le_one hdt).2 (sub_le_sub_right hr.2.2 _)⟩
    have hchord : ‖((r - s) / (t - s)) • (y - x)‖ ≤ a := by
      rw [norm_smul, Real.norm_of_nonneg hfrac.1, ← dist_eq_norm, dist_comm]
      exact (mul_le_of_le_one_left dist_nonneg hfrac.2).trans hxy
    have hdist : 2 * a < ‖p.2 r - x‖ := by
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hbad
    have htriangle := norm_add_le (p.2 r - x - ((r - s) / (t - s)) • (y - x))
      (((r - s) / (t - s)) • (y - x))
    rw [sub_add_cancel] at htriangle
    linarith only [hroot, hchord, hdist, htriangle]
  calc
    _ ≤ 2 * sampledLaw η d v P ξ (Icc (s + 1) (t - 1)) s t
        (Kernel.const Ω (Measure.dirac (x, y))) (Prod.snd ⁻¹' (diskPaths s t x (2 * a))ᶜ) :=
      diskHalf hξ.toIsWhiteNoise hd hv.le hdl hst x y _
    _ ≤ 2 * ENNReal.ofReal (C * Real.exp (-c * b ^ 2)) :=
      by gcongr; exact (measure_mono hsub).trans (htail b hb)
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]

end KPZ.DisjointPaths
