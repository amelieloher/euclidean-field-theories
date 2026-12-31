module

public import Mathlib.Analysis.PSeries
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Haar.Haar03

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Symbols.Change`
- `YMFlow.M2.Proofs.BypartsP.GaugeH`
- `YMFlow.M1.Proofs.Symbols.ConjPair`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open YMFlow MeasureTheory

theorem box0_ae : YMFlow.Lib.Misc.box0 =ᵐ[volume] kbox := by
  have h := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Dir => (volume : Measure ℝ))
    (f := fun _ : Dir => -Real.pi) (g := fun _ : Dir => Real.pi))
  rw [← volume_pi] at h
  exact h

theorem measurableSet_box0 : MeasurableSet YMFlow.Lib.Misc.box0 :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem fm_image (ℓ : ℝ) (hℓ : 0 < ℓ) (z : Pt ℤ) : fm ℓ z '' YMFlow.Lib.Misc.box0 = subBox ℓ z := by
  ext k
  simp only [Set.mem_image, YMFlow.Lib.Misc.box0, subBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
  constructor
  · rintro ⟨x, hx, rfl⟩ α
    simp only [fm]
    obtain ⟨h1, h2⟩ := hx α
    constructor
    · rw [div_lt_div_iff_of_pos_right hℓ]; linarith
    · rw [div_le_div_iff_of_pos_right hℓ]; linarith
  · intro hk
    refine ⟨fun α => ℓ * k α - 2 * Real.pi * z α, fun α => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hk α
      rw [div_lt_iff₀ hℓ] at h1
      rw [le_div_iff₀ hℓ] at h2
      constructor <;> linarith
    · funext α
      simp only [fm]
      field_simp
      ring

theorem setIntegral_fm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ℝ) (hℓ : 0 < ℓ)
    (z : Pt ℤ) (Φ : (Dir → ℝ) → E) :
    ∫ k in fm ℓ z '' YMFlow.Lib.Misc.box0, Φ k = (ℓ ^ 4)⁻¹ • ∫ x in YMFlow.Lib.Misc.box0, Φ (fm ℓ z x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_box0
    (fun x _ => (hasFDerivAt_fm ℓ z x).hasFDerivWithinAt) (fm_injective ℓ hℓ z).injOn Φ]
  simp only [det_fm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ ^ 4)⁻¹)]
  rw [integral_smul]

theorem integrableOn_fm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ℝ) (hℓ : 0 < ℓ)
    (z : Pt ℤ) (Φ : (Dir → ℝ) → E) :
    IntegrableOn Φ (fm ℓ z '' YMFlow.Lib.Misc.box0) ↔ IntegrableOn (fun x => Φ (fm ℓ z x)) YMFlow.Lib.Misc.box0 := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_box0
    (fun x _ => (hasFDerivAt_fm ℓ z x).hasFDerivWithinAt) (fm_injective ℓ hℓ z).injOn Φ]
  simp only [det_fm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ ^ 4)⁻¹)]
  have : (ℓ ^ 4)⁻¹ ≠ 0 := by positivity
  exact integrable_smul_iff this _

theorem subBox_subset {ℓ : ℕ} (hℓ : Odd ℓ) {z : Pt ℤ} (hz : z ∈ centredCube ℓ) :
    subBox (ℓ : ℝ) z ⊆ YMFlow.Lib.Misc.box0 := by
  obtain ⟨m, rfl⟩ := hℓ
  have hℓpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  intro k hk α _
  rw [mem_centredCube_iff] at hz
  have hz1 := hz α
  have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
  rw [hm] at hz1
  have hz2 : -(m : ℝ) ≤ (z α : ℝ) := by exact_mod_cast hz1.1
  have hz3 : (z α : ℝ) ≤ m := by exact_mod_cast hz1.2
  obtain ⟨h1, h2⟩ := hk α (Set.mem_univ _)
  rw [div_lt_iff₀ hℓpos] at h1
  rw [le_div_iff₀ hℓpos] at h2
  have hπ := Real.pi_pos
  push_cast at h1 h2 hℓpos
  constructor
  · rw [← not_le]
    intro h
    have : (k α) * (2 * m + 1) ≤ -Real.pi * (2 * m + 1) := by nlinarith
    nlinarith
  · have : (z α : ℝ) * (2 * Real.pi) ≤ m * (2 * Real.pi) := by nlinarith
    nlinarith

theorem box0_subset_iUnion {ℓ : ℕ} (hℓ : Odd ℓ) :
    YMFlow.Lib.Misc.box0 ⊆ ⋃ z ∈ centredCube ℓ, subBox (ℓ : ℝ) z := by
  obtain ⟨m, rfl⟩ := hℓ
  intro k hk
  have hπ := Real.pi_pos
  have hℓpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have key : ∀ α, ∃ n : ℤ, -(m : ℤ) ≤ n ∧ n ≤ m ∧
      (2 * Real.pi * n - Real.pi) / ((2 * m + 1 : ℕ) : ℝ) < k α ∧
        k α ≤ (2 * Real.pi * n + Real.pi) / ((2 * m + 1 : ℕ) : ℝ) := by
    intro α
    obtain ⟨h1, h2⟩ := hk α (Set.mem_univ _)
    set s : ℝ := ((2 * m + 1 : ℕ) : ℝ) * k α / (2 * Real.pi) with hs
    have hs1 : -(((2 * m + 1 : ℕ) : ℝ) / 2) < s := by
      rw [hs, lt_div_iff₀ (by positivity)]
      nlinarith
    have hs2 : s ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 := by
      rw [hs, div_le_iff₀ (by positivity)]
      nlinarith
    refine ⟨⌈s - 1 / 2⌉, ?_, ?_, ?_, ?_⟩
    · have h := Int.le_ceil (s - 1 / 2)
      have : (-(m : ℝ) - 1) < (⌈s - 1 / 2⌉ : ℝ) := by push_cast at hs1; linarith
      have : -(m : ℤ) - 1 < ⌈s - 1 / 2⌉ := by exact_mod_cast this
      omega
    · have h := Int.ceil_lt_add_one (s - 1 / 2)
      have : (⌈s - 1 / 2⌉ : ℝ) < m + 1 := by push_cast at hs2; linarith
      have : ⌈s - 1 / 2⌉ < (m : ℤ) + 1 := by exact_mod_cast this
      omega
    · rw [div_lt_iff₀ hℓpos]
      have h := Int.ceil_lt_add_one (s - 1 / 2)
      have hk' : s * (2 * Real.pi) = ((2 * m + 1 : ℕ) : ℝ) * k α := by rw [hs]; field_simp
      nlinarith
    · rw [le_div_iff₀ hℓpos]
      have h := Int.le_ceil (s - 1 / 2)
      have hk' : s * (2 * Real.pi) = ((2 * m + 1 : ℕ) : ℝ) * k α := by rw [hs]; field_simp
      nlinarith
  choose n hn1 hn2 hn3 hn4 using key
  simp only [Set.mem_iUnion]
  refine ⟨n, ?_, ?_⟩
  · rw [mem_centredCube_iff]
    intro α
    have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by push_cast; omega
    rw [hm]
    exact ⟨hn1 α, hn2 α⟩
  · intro α _
    exact ⟨hn3 α, hn4 α⟩

theorem iUnion_subBox {ℓ : ℕ} (hℓ : Odd ℓ) :
    (⋃ z ∈ centredCube ℓ, subBox (ℓ : ℝ) z) = YMFlow.Lib.Misc.box0 := by
  refine Set.Subset.antisymm ?_ (box0_subset_iUnion hℓ)
  simp only [Set.iUnion_subset_iff]
  exact fun z hz => subBox_subset hℓ hz

/-- The alias decomposition of the integral over the fine cube. -/
theorem integral_kbox_decomp {ℓ : ℕ} (hℓ : Odd ℓ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : (Dir → ℝ) → E) (hΦ : IntegrableOn Φ kbox) :
    ∫ k in kbox, Φ k = ((ℓ : ℝ) ^ 4)⁻¹ •
      ∑ z ∈ centredCube ℓ, ∫ k in kbox, Φ (fm (ℓ : ℝ) z k) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hΦ0 : IntegrableOn Φ YMFlow.Lib.Misc.box0 := hΦ.congr_set_ae box0_ae
  have hint : ∀ z ∈ centredCube ℓ, IntegrableOn Φ (subBox (ℓ : ℝ) z) :=
    fun z hz => hΦ0.mono_set (subBox_subset hℓ hz)
  have e1 : ∫ k in kbox, Φ k = ∫ k in YMFlow.Lib.Misc.box0, Φ k := (setIntegral_congr_set box0_ae).symm
  rw [e1, ← iUnion_subBox hℓ, integral_biUnion_finset _ (fun z _ => measurableSet_subBox _ z)
    (fun z hz z' hz' h => subBox_disjoint _ hℓpos h) hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← fm_image _ hℓpos, setIntegral_fm _ hℓpos, setIntegral_congr_set box0_ae]

theorem integrableOn_fm_kbox {ℓ : ℕ} (hℓ : Odd ℓ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : (Dir → ℝ) → E) (hΦ : IntegrableOn Φ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube ℓ) : IntegrableOn (fun k => Φ (fm (ℓ : ℝ) z k)) kbox := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hΦ0 : IntegrableOn Φ YMFlow.Lib.Misc.box0 := hΦ.congr_set_ae box0_ae
  have : IntegrableOn Φ (fm (ℓ : ℝ) z '' YMFlow.Lib.Misc.box0) := by
    rw [fm_image _ hℓpos]
    exact hΦ0.mono_set (subBox_subset hℓ hz)
  rw [integrableOn_fm _ hℓpos] at this
  exact this.congr_set_ae box0_ae.symm

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Measure YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

theorem noiseExp_le (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m)
    (ω : Ω (F.side (m + 1))) :
    Real.exp (-(F.βs m * ∑ e, YMFlow.rho (V e * (K.Q (F.side_succ hm1) U ω e)⁻¹))) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (by linarith [(YMFlow.Lib.Misc.three_le_beta (F := F) (m := m) hm1.prev)])
    (Finset.sum_nonneg fun e _ => (rho_mem_Icc _).1)

theorem ofReal_Xi (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m) :
    ENNReal.ofReal (F.Xi m hm1 U V) = ∫⁻ ω, ENNReal.ofReal
      (Real.exp (-(F.βs m * ∑ e, YMFlow.rho (V e * (K.Q (F.side_succ hm1) U ω e)⁻¹))))
        ∂(omegaLaw (F.side (m + 1))) := by
  unfold Flow.Xi
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  refine Integrable.of_bound (measurable_noiseExp F m hm1 U V).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact noiseExp_le F m hm1 U V ω

theorem lintegral_condDensity (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m) :
    ∫⁻ p, F.condDensity m hm1 V p ∂((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))) =
      ∫⁻ U, ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U)) * ENNReal.ofReal (F.Xi m hm1 U V)
        ∂(haarField (F.side m)) := by
  have hH := measurable_energy_level F m hm1.prev
  have hmeas : Measurable (F.condDensity m hm1 V) := by
    unfold Flow.condDensity
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (hH.comp measurable_fst).neg.sub (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp ?_
    exact measurable_const.mul ((measurable_pi_apply e).comp (K.Q_meas (F.side_succ hm1))).inv
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun U => ?_
  rw [ofReal_Xi F m hm1 U V, ← lintegral_const_mul _ (measurable_noiseExp F m hm1 U V).ennreal_ofReal]
  refine lintegral_congr fun ω => ?_
  unfold Flow.condDensity
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open YMFlow Matrix MeasureTheory

theorem norm_fourierField_le (g : Field ℤ ℝ) (hg : Summable fun e => |g e|) (k : Dir → ℝ)
    (i : Dir) : ‖fourierField g k i‖ ≤ ∑' e, |g e| := by
  unfold fourierField
  have hn : ∀ x : Pt ℤ, ‖(g (x, i) : ℂ) * star (ewave k x)‖ = |g (x, i)| := fun x => by
    simp [norm_ewave]
  have h1 : Summable fun x : Pt ℤ => ‖(g (x, i) : ℂ) * star (ewave k x)‖ :=
    ((YMFlow.Lib.Series.summable_dir (A := g) hg i)).congr fun x => (hn x).symm
  refine (norm_tsum_le_tsum_norm h1).trans ?_
  simp_rw [hn]
  exact ((YMFlow.Lib.Series.summable_dir (A := g) hg i)).tsum_le_tsum_of_inj (fun x : Pt ℤ => ((x, i) : Link ℤ))
    (fun _ _ h => (Prod.ext_iff.1 h).1) (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hg

theorem continuous_fourierField (g : Field ℤ ℝ) (hg : Summable fun e => |g e|) (i : Dir) :
    Continuous fun k : Dir → ℝ => fourierField g k i := by
  unfold fourierField
  refine continuous_tsum (u := fun x : Pt ℤ => |g (x, i)|)
    (fun x => continuous_const.mul (continuous_ewave x).star) ((YMFlow.Lib.Series.summable_dir (A := g) hg i)) fun x k => ?_
  simp [norm_ewave]

end YMFlow.Lib.Haar
