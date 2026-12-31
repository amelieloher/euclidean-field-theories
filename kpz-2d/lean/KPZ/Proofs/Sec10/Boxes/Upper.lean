module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Sec10.Boxes.TailMoment
import KPZ.Proofs.Sec10.Boxes.Moments
import KPZ.Proofs.Sec10.Comparison
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-! The finite endpoint mixture in the upper bound of Lemma 10.2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Boxes

private noncomputable def endpointAverage {n : ℕ} (a : Fin n → Plane × Plane) :
    Measure (Plane × Plane) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (a i)

private theorem endpointAverage_probability {n : ℕ} (hn : 0 < n) (a : Fin n → Plane × Plane) :
    IsProbabilityMeasure (endpointAverage a) := by
  constructor
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [endpointAverage, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn' (ENNReal.natCast_ne_top n)

private theorem average_mass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) {d v : ℝ} (ξ : NoiseSpace l → Ω → ℝ)
    {t : ℝ} {n : ℕ} (a : Fin n → Plane × Plane) (ω : Ω) :
    mass η d v ξ (Icc 1 (t - 1)) 0 t (Kernel.const Ω (endpointAverage a)) ω =
      (n : ℝ≥0∞)⁻¹ * ∑ i, twoEndedMass η d v ξ 0 t (a i).1 (a i).2 ω := by
  simp only [mass, Kernel.const_apply, endpointAverage, lintegral_smul_measure,
    lintegral_finsetSum_measure, lintegral_dirac, twoEndedMass, zero_add, smul_eq_mul]

private theorem average_log_bounds {n : ℕ} (hn : 0 < n) (H : Fin n → ℝ) :
    let S := (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (Real.exp (H i))
    let M := ⨆ i, H i
    Real.log S.toReal ≤ M ∧ ∀ i, H i ≤ Real.log S.toReal + Real.log n := by
  let S := ∑ i, Real.exp (H i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let i₀ : Fin n := ⟨0, hn⟩
  have hsingle (i : Fin n) : Real.exp (H i) ≤ S :=
    Finset.single_le_sum (f := fun i => Real.exp (H i)) (fun j _ => (Real.exp_pos (H j)).le)
      (Finset.mem_univ _)
  have hpos : 0 < S := (Real.exp_pos (H i₀)).trans_le (hsingle i₀)
  have hval : ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (Real.exp (H i))).toReal = S / n := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, S, div_eq_mul_inv, mul_comm]
  dsimp only
  rw [hval]
  refine ⟨?_, fun i => ?_⟩
  · rw [← Real.log_exp (⨆ i, H i)]
    apply Real.log_le_log (div_pos hpos hn')
    apply (div_le_iff₀ hn').2
    exact (Finset.sum_le_sum (fun i _ =>
      Real.exp_le_exp.mpr (le_ciSup (Finite.bddAbove_range _) i))).trans_eq (by simp [mul_comm])
  · rw [Real.log_div hpos.ne' hn'.ne', sub_add_cancel]
    exact (Real.log_exp (H i)).symm.trans_le (Real.log_le_log (Real.exp_pos _) (hsingle i))

/-- The positive part of the maximum on a finite family is bounded by the planar upper-box
moment and the logarithmic cost of the endpoint mixture. -/
public theorem upper_finite_norm (η : Mollifier) (Cw C₁ : ℝ) (hCw : 1 ≤ Cw) (hC₁ : 1 ≤ C₁)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (l : ℝ≥0∞), l < ⊤ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
      (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v → ENNReal.ofReal d ≤ l →
    ∀ (t B : ℝ), 4 ≤ t → 1 ≤ B → hatGrowthSize η d v P ξ t + Real.log t ≤ C₁ * B →
    ∀ (c₁ c₂ : Plane) (b₁ b₂ : ℝ), 0 ≤ b₁ → b₁ ≤ Real.sqrt (t * B) →
      0 ≤ b₂ → b₂ ≤ Real.sqrt (t * B) →
    ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → Plane × Plane),
      (∀ i, (a i).1 ∈ closedSquare c₁ b₁ ∧ (a i).2 ∈ closedSquare c₂ b₂) →
      eLpNorm (fun ω => max ((⨆ i, twoEndedHeight η d v ξl 0 t (a i).1 (a i).2 ω) -
        velocity η d v P ξ * t) 0) (ENNReal.ofReal p) Pl ≤
        ENNReal.ofReal (D * B + (p + 1) + Real.log n) := by
  obtain ⟨C, c, hC, hc, hbox⟩ := boxUpper η Cw hCw C₁ hC₁
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let D := p / (c / 2) * (1 + C) ^ (1 / p)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro l hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw hdl t B ht hB hsize
    c₁ c₂ b₁ b₂ hb₁ hb₁' hb₂ hb₂' n hn a ha
  have ht0 : (0 : ℝ) + 2 ≤ t := by linarith
  let m := velocity η d v P ξ * t
  let F := fun ω => max ((⨆ i, twoEndedHeight η d v ξ 0 t (a i).1 (a i).2 ω) - m) 0
  let G := fun ω => max ((⨆ i, twoEndedHeight η d v ξl 0 t (a i).1 (a i).2 ω) - m) 0
  let I := Icc 1 (t - 1)
  let L := fun ω => Real.log (mass η d v ξ I 0 t (Kernel.const Ω (endpointAverage a)) ω).toReal
  let Ll := fun ω => Real.log (mass η d v ξl I 0 t (Kernel.const Ωl (endpointAverage a)) ω).toReal
  have hI : IsActiveSet I := by
    classical
    refine ⟨{I}, ?_, by simp⟩
    intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩
  have hcomp := (periodicMassComparison η p hp l hlt Ωl Pl ξl hξl Ω P ξ hξ d v hw.d_pos hw.v_pos.le hdl
    0 t (by linarith) I hI (endpointAverage a) (endpointAverage_probability hn a)).2.2.2.2.2.2 m
  have hplane := Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top
    Ω P ξ hξ.toIsWhiteNoise 0 t ht0
  have htorus := Foundations.twoEndedConvex η d v l hw.d_pos hw.v_pos.le hdl
    Ωl Pl ξl hξl.toIsWhiteNoise 0 t ht0
  have hF : Measurable F := ((Measurable.iSup fun i => hplane.2.1 (a i).1 (a i).2).sub_const m).max measurable_const
  have hG : Measurable G := ((Measurable.iSup fun i => htorus.2.1 (a i).1 (a i).2).sub_const m).max measurable_const
  have hFbound : eLpNorm F (ENNReal.ofReal p) P ≤ ENNReal.ofReal (D * B) := by
    apply norm_of_tail hF (fun _ => le_max_right ..) (zero_lt_one.trans_le hB) hC hc hp0
    intro z hz
    refine (measureReal_mono ?_).trans
      (hbox Ω P ξ hξ d v hw t B ht hB hsize c₁ c₂ b₁ b₂ hb₁ hb₁' hb₂ hb₂' z hz)
    intro ω hω
    have hh : z * B < max ((⨆ i, twoEndedHeight η d v ξ 0 t (a i).1 (a i).2 ω) - m) 0 := hω
    rw [lt_max_iff] at hh
    have hlt : m + z * B < ⨆ i, twoEndedHeight η d v ξ 0 t (a i).1 (a i).2 ω := by
      have hh' := hh.resolve_right (not_lt_of_ge (mul_nonneg hz (zero_le_one.trans hB)))
      linarith only [hh']
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨(a i).1, (ha i).1, (a i).2, (ha i).2, hi⟩
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hL : eLpNorm (fun ω => max (L ω - m) 0) (ENNReal.ofReal p) P ≤
      eLpNorm F (ENNReal.ofReal p) P := by
    apply eLpNorm_mono_ae hcomp.2.1.aestronglyMeasurable
    filter_upwards [hplane.1] with ω hω
    have hh := (average_log_bounds hn (fun i => twoEndedHeight η d v ξ 0 t (a i).1 (a i).2 ω)).1
    have he : L ω = Real.log (((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal
        (Real.exp (twoEndedHeight η d v ξ 0 t (a i).1 (a i).2 ω)))).toReal := by
      dsimp only [L, I]
      rw [average_mass]
      simp_rw [hω]
    rw [Real.norm_of_nonneg (le_max_right ..), Real.norm_of_nonneg (show 0 ≤ F ω from le_max_right ..)]
    exact max_le_max_right _ (sub_le_sub_right (he.trans_le hh) _)
  have hGl : eLpNorm G (ENNReal.ofReal p) Pl ≤
      eLpNorm (fun ω => max (Ll ω - m) 0 + Real.log n) (ENNReal.ofReal p) Pl := by
    apply eLpNorm_mono_ae hG.aestronglyMeasurable
    filter_upwards [htorus.1] with ω hω
    have he : Ll ω = Real.log (((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal
        (Real.exp (twoEndedHeight η d v ξl 0 t (a i).1 (a i).2 ω)))).toReal := by
      dsimp only [Ll, I]
      rw [average_mass]
      simp_rw [hω]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hle : (⨆ i, twoEndedHeight η d v ξl 0 t (a i).1 (a i).2 ω) ≤ Ll ω + Real.log n :=
      ciSup_le fun i => by
        rw [he]
        exact (average_log_bounds hn (fun i => twoEndedHeight η d v ξl 0 t (a i).1 (a i).2 ω)).2 i
    rw [Real.norm_of_nonneg (show 0 ≤ G ω from le_max_right ..),
      Real.norm_of_nonneg (add_nonneg (le_max_right ..) hln)]
    refine max_le ?_ (add_nonneg (le_max_right ..) hln)
    linarith only [hle, le_max_left (Ll ω - m) 0]
  have h := hGl.trans (norm_add_const hp (Real.log n))
  refine h.trans ((add_le_add (hcomp.2.2.trans (add_le_add (hL.trans hFbound) le_rfl)) le_rfl).trans_eq ?_)
  rw [abs_of_nonneg hln, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hln]

end KPZ.Boxes
