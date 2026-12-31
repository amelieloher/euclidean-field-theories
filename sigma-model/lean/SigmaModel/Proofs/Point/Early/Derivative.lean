module

public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Proofs.Point.Early.Scales
public import SigmaModel.Proofs.Point.Early.WeightedPairing
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-! # PointEarlyDerivative, l.point.early (L7775–L7779).
Pair the weighted gradients at half time and compare the two running lengths. -/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

open PointEarlyTools

private theorem weighted_gradient_pair {R n : ℕ} [NeZero R]
    {μ : Measure (Config (Site R R) n)}
    (x y : Site R R) {r : ℝ} (hr : 0 < r) (f g : FormL2 μ) :
    ENNReal.ofReal ‖⟪f, g⟫_ℂ‖ ≤ ENNReal.ofReal (Real.exp (-(siteDist x y : ℝ) / r)) *
      (rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) f ^ 2 +
       rangeWeightedNorm (fun z => Real.exp ((siteDist y z : ℝ) / r)) g ^ 2) := by
  apply weighted_pairing f g
  · exact (measurable_of_countable
      (fun z : Site R R => Real.exp ((siteDist x z : ℝ) / r))).comp measurable_snd
  · exact (measurable_of_countable
      (fun z : Site R R => Real.exp ((siteDist y z : ℝ) / r))).comp measurable_snd
  · positivity
  · intro z
    refine ⟨Real.exp_nonneg _, Real.exp_nonneg _, ?_⟩
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h := Bg.PathGeometry.dist_triangle x z.2 y
    rw [Bg.PathGeometry.dist_comm z.2 y] at h
    have h' : (siteDist x y : ℝ) ≤ (siteDist x z.2 : ℝ) + siteDist y z.2 := by
      exact_mod_cast h
    have hh := div_nonneg (sub_nonneg.mpr h') hr.le
    rw [sub_div, add_div] at hh
    rw [neg_div]
    linarith

private theorem sum_weighted_pair {R n : ℕ} [NeZero R] {I : Type*} [Fintype I]
    {μ : Measure (Config (Site R R) n)}
    (x y : Site R R) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (f g : I → FormL2 μ)
    (hf : (∑ i, rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) (f i) ^ 2)
      ≤ ENNReal.ofReal K)
    (hg : (∑ i, rangeWeightedNorm (fun z => Real.exp ((siteDist y z : ℝ) / r)) (g i) ^ 2)
      ≤ ENNReal.ofReal K) :
    |∑ i, (-⟪f i, g i⟫_ℂ).re| ≤ 2 * K * Real.exp (-(siteDist x y : ℝ) / r) := by
  let k := Real.exp (-(siteDist x y : ℝ) / r)
  have hnorm : ENNReal.ofReal (∑ i, ‖⟪f i, g i⟫_ℂ‖) ≤ ENNReal.ofReal (2 * K * k) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    calc
      _ ≤ ∑ i, ENNReal.ofReal k *
          (rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) (f i) ^ 2 +
            rangeWeightedNorm (fun z => Real.exp ((siteDist y z : ℝ) / r)) (g i) ^ 2) :=
        Finset.sum_le_sum fun i _ => weighted_gradient_pair x y hr (f i) (g i)
      _ ≤ ENNReal.ofReal k * (ENNReal.ofReal K + ENNReal.ofReal K) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add hK hK, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1
        ring
  have hn := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * K * k)).mp hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hn)
  simpa using Complex.abs_re_le_norm (⟪f i, g i⟫_ℂ)

private theorem derivative_pair {R n l : ℕ} [NeZero R]
    {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (x y : Site R R) {s : ℝ} (hs : 0 < s)
    (f g : (Fin l → Fin n) → FormL2 μ)
    (hf : ∀ i, WithLp.toLp 2 (heat μ (s / 2) (harmonicL2 μ l x i), f i) ∈ gradGraph μ)
    (hg : ∀ i, WithLp.toLp 2 (heat μ (s / 2) (harmonicL2 μ l y i), g i) ∈ gradGraph μ) :
    HasDerivAt (fun t => corrHarmonic μ l t x y) (∑ i, (-⟪f i, g i⟫_ℂ).re) s := by
  obtain ⟨P, hP, _, hheat⟩ := ModelHeatCalculus.proof μ hcl
  have hd (i : Fin l → Fin n) : HasDerivAt
      (fun t => (⟪harmonicL2 μ l x i, heat μ t (harmonicL2 μ l y i)⟫_ℂ).re)
      (-⟪f i, g i⟫_ℂ).re s := by
    have h := Bg.SpectrumCorrelationDerivative.proof _ _ _ P hP s
      (harmonicL2 μ l x i) (harmonicL2 μ l y i) (f i) (g i) hs
      (by rw [← hheat]; exact hf i) (by rw [← hheat]; exact hg i)
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
    simpa only [Function.comp_def, Complex.reCLM_apply, ← hheat] using hreal
  convert (HasDerivAt.sum (u := Finset.univ) fun i _ => hd i) using 1
  funext t
  simp only [corrHarmonic, Finset.sum_apply]

theorem PointEarlyDerivative.proof_of (hweight : PointEarlyWeight.Stmt) :
    PointEarlyDerivative.Stmt := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hw⟩ := hweight n hn a ha l hl
  let A := (n : ℝ) ^ (harmonicExponent n l - 1) * (2 : ℝ) ^ (harmonicExponent n l + 1)
  have hA : 0 < A := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [A]
    positivity
  refine ⟨2 * C * A, B₀, by positivity, hB₀, ?_⟩
  intro β s B hs hB hBB R _ hR hperiod x y
  let r := pointLength β s
  let u := pointLength β (s / 2)
  have hβ : 0 < β := (zero_lt_one.trans_le (hB₀.trans hBB)).trans_le (hB.le hn)
  have hu : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hur : u ≤ r := pointLength_mono hβ.le (by linarith)
  have hr0 : 0 < r := hu0.trans_le hur
  obtain ⟨b, hb, hBb⟩ := shorter_remaining hn hB hu hur
  have hbs : B₀ ≤ b := hBB.trans hBb
  let μ := torusLaw β R R n
  obtain ⟨f, hf, hfk⟩ := hw β (s / 2) b (by positivity) hb hbs R hR hperiod x
  obtain ⟨g, hg, hgk⟩ := hw β (s / 2) b (by positivity) hb hbs R hR hperiod y
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  refine ⟨_, derivative_pair hcl x y hs f g hf hg, ?_⟩
  have hpair := sum_weighted_pair x y hu0
    (show 0 ≤ C * pointGradientScale n l β u b ^ 2 by positivity) f g hfk hgk
  have hscale := gradientScale_compare hn hl hB hb (hB₀.trans hBB) hur
  have hp := exponent_sub_one_nonneg hn hl
  have hratio : r / u ≤ 2 := (div_le_iff₀ hu0).mpr (pointLength_half hβ.le hs.le)
  have hk : pointGradientScale n l β u b ^ 2 ≤ A * pointGradientScale n l β r B ^ 2 := by
    refine hscale.trans ?_
    dsimp [A]
    have hpow : (r / u) ^ (harmonicExponent n l + 1) ≤
        (2 : ℝ) ^ (harmonicExponent n l + 1) :=
      Real.rpow_le_rpow (by positivity) hratio (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
  have hexp : Real.exp (-(siteDist x y : ℝ) / u) ≤
      Real.exp (-(siteDist x y : ℝ) / r) := by
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (siteDist x y)) hu0 hur
    simpa only [neg_div] using neg_le_neg h
  refine hpair.trans ?_
  calc
    _ ≤ 2 * (C * (A * pointGradientScale n l β r B ^ 2)) *
        Real.exp (-(siteDist x y : ℝ) / r) := by gcongr
    _ = _ := by ring

end SigmaModel
