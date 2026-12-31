module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Dual
public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Generator
public import SigmaModel.Proofs.FieldLimit.ScorePairing.Proof

/-! Conditional score pairing and perturbation, L8056–L8082. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

variable {n R : ℕ} [NeZero R]

local notation "Ω" => Config (Site R R) n

@[expose] noncomputable def scalarComplex (f : Ω → ℝ) : Ω → EuclideanSpace ℂ (Fin 1) :=
  fun q => WithLp.toLp 2 fun _ => (f q : ℂ)

omit [NeZero R] in
theorem scalarComplex_measurable {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (scalarComplex f) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => Complex.continuous_ofReal.measurable.comp hf)

omit [NeZero R] in
theorem scalarComplex_eLpNorm (f : Ω → ℝ) (hf : Measurable f) (p : ℝ≥0∞) (μ : Measure Ω) :
    eLpNorm (scalarComplex f) p μ = eLpNorm f p μ := by
  apply eLpNorm_congr_norm_ae (scalarComplex_measurable hf).aestronglyMeasurable
    hf.aestronglyMeasurable
  filter_upwards [] with q
  simp [scalarComplex, EuclideanSpace.norm_eq, Complex.norm_real,
    Real.sqrt_sq_eq_abs]

omit [NeZero R] in
theorem scalarComplex_memLp {f : Ω → ℝ} {p : ℝ≥0∞} {μ : Measure Ω}
    (hf : Measurable f) (hfL : MemLp f p μ) : MemLp (scalarComplex f) p μ := by
  rw [memLp_iff, scalarComplex_eLpNorm f hf]
  exact hfL

theorem scalar_drift_pair (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β r p c : ℝ} (hβ : 0 < β) (hr : 0 < r) (hp : 2 < p) (hc : 0 ≤ c)
    (Q : Finset (Site R R)) (V F : (Site R R → Amb n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hμ : torusLaw β R R n = Bg.spinEnergyLaw V)
    (hsupp : ∀ q x, x ∉ Q → ∀ j, fieldGradient F q (fun _ => (x,j)) = 0)
    (S E W : Ω → ℝ) (U : Ω → Site R R → Amb n)
    (hS : Measurable S) (hE : Measurable E) (hU : Measurable U) (hW : Continuous W)
    (hSL : MemLp S 2 (torusLaw β R R n)) (hEL : MemLp E 2 (torusLaw β R R n))
    (hUL : MemLp U 2 (torusLaw β R R n))
    (hw : PointWeakIdentity β Q (torusLaw β R R n) S E U)
    {d e a : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hgrad : eLpNorm (fun η => ‖Real.sqrt (pointTime β r) •
      FormCalc.boxCls β Q (fieldGradient F) η -
      c • pointProjection β Q (fun q => FormCalc.oneArr (fun x j => U q x j)) η‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal d)
    (herr : eLpNorm (fun η => (eLpNorm (fun q => E (glue Q q η)) 2 (condLaw β Q η)).toReal)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal e)
    (hres : eLpNorm (fun q => Real.sqrt (pointTime β r) * c * S q - W q)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal a) :
    eLpNorm (pointDual β r Q (scalarComplex (fun q =>
      -pointTime β r * Bg.spinDiffusionGen V F (ambient q) - W q)))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (d + Real.sqrt (pointTime β r) * c * e) + ENNReal.ofReal a := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let AF := fun q => -pointTime β r * Bg.spinDiffusionGen V F (ambient q)
  have hAF : Continuous AF := (FieldReverse.generator_smooth hV hF).continuous.comp
    LocFreeMoment.continuous_ambientConfig |>.const_mul _
  have hAFL : MemLp AF 2 μ :=
    hAF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z := fun q => AF q - Real.sqrt (pointTime β r) * c * S q
  let Zerr := fun q => Real.sqrt (pointTime β r) * c * S q - W q
  have hZ : Measurable Z := hAF.measurable.sub (measurable_const.mul hS)
  have hR' : Measurable Zerr := (measurable_const.mul hS).sub hW.measurable
  have hZL : MemLp Z 2 μ := hAFL.sub (hSL.const_mul _)
  have hRL : MemLp Zerr 2 μ := (hSL.const_mul _).sub
    (hW.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have h := FieldScorePairing.proof n R hn hR β r p c hβ hr hp hc Q F AF S E U hF
    hAF.measurable hS hE hU hAFL hSL hEL hUL hw
    (generator_box_pairing hn hR hβ Q V F hV hF hμ hsupp) d e hd he hgrad herr
  have heq : scalarComplex (fun q => AF q - W q) = scalarComplex Z + scalarComplex Zerr := by
    funext q
    ext j
    simp only [scalarComplex, Pi.add_apply, PiLp.add_apply, WithLp.ofLp_toLp]
    dsimp [Z,Zerr]
    push_cast
    ring
  change eLpNorm (pointDual β r Q (scalarComplex (fun q => AF q - W q))) _ μ ≤ _
  rw [heq]
  refine (dual_perturbation hn hβ hr hp.le Q (scalarComplex Z) (scalarComplex Zerr)
    (scalarComplex_measurable hZ) (scalarComplex_measurable hR')
    (scalarComplex_memLp hZ hZL) (scalarComplex_memLp hR' hRL)).trans ?_
  rw [scalarComplex_eLpNorm Zerr hR']
  exact add_le_add h hres

theorem vector_drift_bound (hn : 0 < n) {β r p A : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (Q : Finset (Site R R))
    (U : Ω → EuclideanSpace ℂ (Fin n)) (hU : Measurable U)
    (h : ∀ i, eLpNorm (pointDual β r Q (fun q =>
      (WithLp.toLp 2 fun _ : Fin 1 => U q i))) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal A) :
    eLpNorm (pointDual β r Q U) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (n * A) := by
  let μ := torusLaw β R R n
  let V := fun i => pointDual β r Q (fun q => (WithLp.toLp 2 fun _ : Fin 1 => U q i))
  obtain ⟨_, _, hdual⟩ := PointDual.proof n R R hn (Fin n) β r hβ hr Q
  calc
    _ ≤ eLpNorm (∑ i, V i) (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono_enorm (hdual U hU).1.aestronglyMeasurable
      intro η
      change pointDual β r Q U η ≤ (∑ i, V i) η
      rw [Finset.sum_apply]
      exact pointDual_components hn hβ Q U η
    _ ≤ ∑ i, eLpNorm (V i) (ENNReal.ofReal p) μ :=
      eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal A := Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hA)]
      simp [nsmul_eq_mul]

end SigmaModel.FieldDyadicDrift
