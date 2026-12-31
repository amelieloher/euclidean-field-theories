module

public import Phi44Eps.Proofs.S9.Size.HeatBounds
import Phi44Eps.Proofs.S9.Size.Fluctuation
import Phi44Eps.Proofs.S9.Size.Mean

/-!
# The size of an observation on a general group of sites

Lemma 9.9 (`paper/phi44eps.tex`, line 3033) for an observation `H = h + D φ + ζ` on a group of sites with the bounds `HeatBounds`; the tori and `ℤ³` are special cases. `IsObservationAt` contains what is used of the law of the field and of
the noise: the kernel `D` is a mixture of heat kernels, the exponential moments of the field are those of Lemma 5.5(iv), and its covariance at zero source is at most `G`, which satisfies the first hypothesis in e.src.sizehyp.
* `size_top`: the law without cutoff.
* `size_cut`: the law with the source `h` at the length `R`. The bound `|m_R(h)| ≤ G_R |h|` is a hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

/-- An observation `H = h + D φ + ζ` at the length `r`, with `D = ∫ p_t dκ(t)`. -/
structure IsObservationAt {X : Type} [AddCommGroup X] (p : ℝ → X → ℝ) (ε r : ℝ) (κ : Measure ℝ) (G : X → ℝ) (μ μ₀ : Measure (X → ℝ)) (h : X → ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (φ ζ H : Ω → X → ℝ) : Prop where
  finite : IsFiniteMeasure κ
  times : ∀ᵐ t ∂κ, r ^ 2 ≤ t
  mass : κ.real Set.univ ≤ 1 * r ^ (-alphaExp ε)
  cov_nonneg : ∀ x, 0 ≤ G x
  moments : HasExpMoments μ
  subgaussian : SubgaussianBy μ μ₀
  pair : ∀ x y, pairMoment μ₀ x y ≤ G (x - y)
  probability : IsProbabilityMeasure P
  measurable_field : Measurable φ
  law : P.map φ = μ
  measurable_noise : Measurable ζ
  indep : IndepFun φ ζ P
  gaussian : IsGaussianProcess (fun x ω => ζ ω x) P
  mean_zero : ∀ x, ∫ ω, ζ ω x ∂P = 0
  covariance : ∀ x y, cov[fun ω => ζ ω x, fun ω => ζ ω y; P] = mix κ p 0 (x - y)
  measurable_obs : Measurable H
  eq : ∀ ω x, H ω x = h x + ∑' y, mix κ p 0 (x - y) * φ ω y + ζ ω x

private theorem moment_mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → ℝ} {m : ℕ} {B B' : ℝ} (h : HasAmplitudeMoment P a m B) (hB : B ≤ B') : HasAmplitudeMoment P a m B' := ⟨h.1, h.2.trans hB⟩

section Constants

variable (K c W : ℝ) (D : ℕ → ℝ) (C₁ : ℝ)

/-- The constant in e.src.fluct. -/
@[expose] noncomputable def fluctConst : ℝ := 1 ^ 2 * (K * |C₁| * D 4) / 2 + (46656 + 8 * D 0) * 1 / 2

/-- The constant in the amplitude of the mean. -/
@[expose] noncomputable def meanConst : ℝ := 1 + decayConst c D 7 * (46656 + 8 * D 0) * 1 * |2 * c⁻¹ * W| * |C₁|

/-- The constants in the moments. -/
@[expose] noncomputable def sizeConst (m : ℕ) : ℝ :=
  Fintype.card DiffIndex * momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m * (1 + meanConst c W D C₁) ^ m

end Constants

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {ρ ρ' : X → ℝ} {e : Fin 3 → X} {K c W : ℝ} {D : ℕ → ℝ} {L : ℝ → Prop} {ε r C₁ : ℝ} {κ : Measure ℝ} {G : X → ℝ}
  {μ μ₀ : Measure (X → ℝ)} {h : X → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ ζ H : Ω → X → ℝ}

/-- The conclusion for the heat kernels against a covariance; `K` is the constant of `exists_ball_le`. -/
@[expose] def BallBound (K : ℝ) (p : ℝ → X → ℝ) (D : ℕ → ℝ) (ε C₁ r : ℝ) (G : X → ℝ) : Prop :=
  ∀ τ, r ^ 2 ≤ τ → ∑' x, ENNReal.ofReal (p τ x) * ENNReal.ofReal (G x) ≤ ENNReal.ofReal (K * |C₁| * D 4 * r ^ (alphaExp ε - 3))

private theorem fluctuation (hb : HeatBounds p ρ e c W D L) (hr : 1 ≤ r) (hL : L r) (hK : 0 ≤ K) (hball : BallBound K p D ε C₁ r G) (hO : IsObservationAt p ε r κ G μ μ₀ h P φ ζ H)
    (hm : ∀ x, Summable fun y => mix κ p 0 (x - y) * fieldMean μ y) :
    HasSmoothFluctuation ε (fluctConst K D C₁) r (fun x z => p (r ^ 2 / 4) (x - z)) H P ∧ ∀ x, ∫ ω, H ω x ∂P = h x + ∑' y, mix κ p 0 (x - y) * fieldMean μ y := by
  have instObsSizeFin := hO.finite
  have instObsSizeProb := hO.probability
  have hS := hb.siteKernels hr hL
  exact hasSmoothFluctuation_of (by linarith) hb.family hO.times hS.const_nonneg (mul_nonneg (mul_nonneg hK (abs_nonneg _)) (hb.const_nonneg 4)) hO.mass hS.diag hO.cov_nonneg hball hO.moments hO.subgaussian hO.pair
    hO.measurable_field hO.law hO.measurable_noise hO.indep hO.gaussian hO.mean_zero hO.covariance hm hO.eq

omit [Countable X] in
private theorem const_nonneg (hb : HeatBounds p ρ e c W D L) (hr : 1 ≤ r) (hL : L r) (m : ℕ) : 0 ≤ momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m := by
  have hS := hb.siteKernels hr hL
  exact momentConst_nonneg (mul_nonneg (hS.decay_nonneg _) hS.const_nonneg) m

omit [Countable X] in
private theorem meanConst_nonneg (hb : HeatBounds p ρ e c W D L) (hr : 1 ≤ r) (hL : L r) : 0 ≤ meanConst c W D C₁ := by
  have hS := hb.siteKernels hr hL
  have h1 := hS.decay_nonneg 7
  have h2 := hS.const_nonneg
  unfold meanConst
  positivity

private theorem one_le_card : (1 : ℝ) ≤ Fintype.card DiffIndex := by
  have h : 0 < Fintype.card DiffIndex := Fintype.card_pos_iff.2 ⟨⟨0, fun _ => 0⟩⟩
  exact_mod_cast h

/-- `(1 + C t)ᵐ ≤ (1 + C)ᵐ (1 + t)ᵐ`. -/
private theorem pow_split {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (m : ℕ) : (1 + C * t) ^ m ≤ (1 + C) ^ m * (1 + t) ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) m

/-- **Lemma 9.9 without cutoff.** -/
theorem size_top (hb : HeatBounds p ρ e c W D L) (hr : 1 ≤ r) (hL : L r) (hK : 0 ≤ K) (hball : BallBound K p D ε C₁ r G) (hO : IsObservationAt p ε r κ G μ μ₀ 0 P φ ζ H) (hm : ∀ y, fieldMean μ y = 0) :
    HasSmoothFluctuation ε (fluctConst K D C₁) r (fun x z => p (r ^ 2 / 4) (x - z)) H P ∧ ∀ ρ' : X → ℝ, IsView ρ ρ' r (46656 + 8 * D 0) → (∀ᵐ ω ∂P, amp ε r ρ' (H ω) < ⊤) ∧ ∀ m : ℕ,
      HasAmplitudeMoment P (fun ω => amplitudeFrom ε r ρ' (H ω)) m (sizeConst K c W D C₁ m) ∧
      HasAmplitudeMoment P (fun ω => ⨆ i : DiffIndex, amplitudeFrom ε r ρ' fun z => r ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) (H ω) z) m (sizeConst K c W D C₁ m) := by
  have instObsSizeProb := hO.probability
  have hr0 : 0 < r := by linarith
  obtain ⟨hF, hmean⟩ := fluctuation hb hr hL hK hball hO (fun x => by simp only [hm, mul_zero]; exact summable_zero)
  have h0 (x : X) : ∫ ω, H ω x ∂P = 0 := by rw [hmean]; simp [hm]
  have hS := hb.siteKernels hr hL
  refine ⟨hF, fun ρ' hV => ⟨ae_amp_lt_top hS hV hr0 hO.measurable_obs hF le_rfl (fun z => by rw [h0]; simp), fun m => ?_⟩⟩
  have hc := const_nonneg (K := K) (C₁ := C₁) hb hr hL m
  have hM := meanConst_nonneg (C₁ := C₁) hb hr hL
  have hg (dirs : List (Fin 3)) (z : X) : gdiffs e dirs (fun _ : X => (0 : ℝ)) z = 0 := by
    induction dirs generalizing z with
    | nil => rfl
    | cons k dirs ih => rw [gdiffs_cons, ih, ih, sub_zero]
  have h1 := hasAmplitudeMoment_plain hS hV hr0 hO.measurable_obs hF le_rfl (fun z => by rw [h0]; simp) m
  have h2 := hasAmplitudeMoment_diff hS hV hr0 hO.measurable_obs hF le_rfl (fun dirs _ z => by simp only [h0, hg]; simp) m
  have h3 : 1 ≤ (1 + meanConst c W D C₁) ^ m := one_le_pow₀ (by linarith)
  have h4 := one_le_card
  rw [add_zero, one_pow, mul_one] at h1 h2
  have h5 : Fintype.card DiffIndex * momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m ≤ sizeConst K c W D C₁ m := le_mul_of_one_le_right (by positivity) h3
  exact ⟨moment_mono h1 ((le_mul_of_one_le_left hc h4).trans h5), moment_mono h2 h5⟩

/-- **Lemma 9.9 with a source.** -/
theorem size_cut (hb : HeatBounds p ρ e c W D L) (hε : 0 ≤ ε) (hr : 1 ≤ r) (hL : L r) (hK : 0 ≤ K) (hball : BallBound K p D ε C₁ r G) (hO : IsObservationAt p ε r κ G μ μ₀ h P φ ζ H) {R : ℝ} (hrR : r ≤ R)
    (hκR : ∀ᵐ t ∂κ, t ≤ R ^ 2) {G' : X → ℝ} (hG' : ∀ x, 0 ≤ G' x) (hw : HasWeightedMass ε C₁ R ρ G') (hm : ∀ y, ENNReal.ofReal |fieldMean μ y| ≤ ∑' z, ENNReal.ofReal |G' (y - z) * h z|)
    (hV : IsView ρ ρ' r (46656 + 8 * D 0)) (hbd : ∀ dirs : List (Fin 3), dirs.length ≤ 2 → BddAbove (Set.range fun z => R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs e dirs h z| / (1 + ρ' z / R))) :
    HasSmoothFluctuation ε (fluctConst K D C₁) r (fun x z => p (r ^ 2 / 4) (x - z)) H P ∧ (∀ᵐ ω ∂P, amp ε r ρ' (H ω) < ⊤) ∧ ∀ m : ℕ,
      HasAmplitudeMoment P (fun ω => amplitudeFrom ε r ρ' (H ω)) m (sizeConst K c W D C₁ m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * amplitudeFrom ε R ρ' h) ^ m) ∧
      HasAmplitudeMoment P (fun ω => ⨆ i : DiffIndex, amplitudeFrom ε r ρ' fun z => r ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) (H ω) z) m
        (sizeConst K c W D C₁ m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * ⨆ i : DiffIndex, amplitudeFrom ε R ρ' fun z => R ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) h z) ^ m) := by
  have instObsSizeProb := hO.probability
  have instObsSizeFin := hO.finite
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hS := hb.siteKernels hr hL
  have hc (m : ℕ) := const_nonneg (K := K) (C₁ := C₁) hb hr hL m
  have hM := meanConst_nonneg (C₁ := C₁) hb hr hL
  have hS7 : 0 ≤ decayConst c D 7 * (46656 + 8 * D 0) := mul_nonneg (hS.decay_nonneg 7) hS.const_nonneg
  have hα : alphaExp ε / 2 ≤ alphaExp ε := by unfold alphaExp; linarith
  have hwR (z : X) : 0 < 1 + ρ' z / R := by have := div_nonneg (hV.dist_nonneg z) hR0.le; linarith
  -- the values of the differences of `h` from their amplitude
  have hval (dirs : List (Fin 3)) (hd : dirs.length ≤ 2) (z : X) :
      R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs e dirs h z| ≤ amplitudeFrom ε R ρ' (fun z => R ^ dirs.length * gdiffs e dirs h z) * (1 + ρ' z / R) :=
    (div_le_iff₀ (hwR z)).1 (le_ciSup (hbd dirs hd) z)
  have hval0 (z : X) : R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ amplitudeFrom ε R ρ' h * (1 + ρ' z / R) := by
    simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using hval [] (by simp) z
  have hG : ∑' x, ENNReal.ofReal (|G' x| * (1 + ρ x / R)) ≤ ENNReal.ofReal (|C₁| * R ^ alphaExp ε) := by
    refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (hw.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hR0.le _))))
    rw [abs_of_nonneg (hG' x), mul_comm]
  have hgrow (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R ^ 2) : ∑' x, ENNReal.ofReal (p t x * (1 + ρ x / R)) ≤ ENNReal.ofReal |2 * c⁻¹ * W| :=
    (hb.growth_le (hr.trans hrR) ht htR).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  -- the amplitude of the mean
  have key (A : ℝ) (hA : 0 ≤ A) (h0 : ∀ z, R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ A * (1 + ρ' z / R)) (dirs : List (Fin 3)) (hd : dirs.length ≤ 2)
      (h1 : ∀ z, R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs e dirs h z| ≤ A * (1 + ρ' z / R)) :=
    amp_mean_le hb.family e hε hr0 hrR hO.times hκR hb.dist_nonneg hV.dist_nonneg hV.triangle (abs_nonneg _) hS7 hA hO.mass hgrow (hS.tsum_weight_le hr0 hd) hG h0 h1 hm
  have hA0 : 0 ≤ amplitudeFrom ε R ρ' h := amplitudeFrom_nonneg hR0 hV.dist_nonneg
  obtain ⟨hF, hmean⟩ := fluctuation hb hr hL hK hball hO (key _ hA0 hval0 [] (by simp) (hval0 · |> fun h => by simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using h)).1
  have hq : 0 ≤ (r / R) ^ ((3 - alphaExp ε) / 2) := by positivity
  have hq' : 0 ≤ (r / R) ^ ((3 - alphaExp ε) / 2) * amplitudeFrom ε R ρ' h := mul_nonneg hq hA0
  have hplain (z : X) : r ^ ((3 + alphaExp ε) / 2) * |∫ ω, H ω z ∂P| ≤ meanConst c W D C₁ * ((r / R) ^ ((3 - alphaExp ε) / 2) * amplitudeFrom ε R ρ' h) * (1 + ρ' z / r) := by
    have h2 := (key _ hA0 hval0 [] (by simp) (fun z => by simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using hval0 z)).2 z
    simp only [List.length_nil, pow_zero, one_mul, gdiffs_nil] at h2
    rw [hmean]
    exact h2
  refine ⟨hF, ae_amp_lt_top hS hV hr0 hO.measurable_obs hF (mul_nonneg hM hq') hplain, fun m => ?_⟩
  have hfin (t : ℝ) (ht : 0 ≤ t) : momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m * (1 + meanConst c W D C₁ * t) ^ m ≤
      momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m * (1 + meanConst c W D C₁) ^ m * (1 + t) ^ m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_split hM ht m) (hc m)
  have hcard := one_le_card
  constructor
  · have ht := hq'
    have h1 := hasAmplitudeMoment_plain hS hV hr0 hO.measurable_obs hF (mul_nonneg hM ht) hplain m
    refine moment_mono h1 ((hfin _ ht).trans ?_)
    unfold sizeConst
    have h3 : 0 ≤ momentConst (decayConst c D (m + 6) * (46656 + 8 * D 0)) (fluctConst K D C₁) m * (1 + meanConst c W D C₁) ^ m * (1 + (r / R) ^ ((3 - alphaExp ε) / 2) * amplitudeFrom ε R ρ' h) ^ m :=
      mul_nonneg (mul_nonneg (hc m) (by positivity)) (by positivity)
    linarith [le_mul_of_one_le_left h3 hcard]
  · set A : ℝ := ⨆ i : DiffIndex, amplitudeFrom ε R ρ' fun z => R ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) h z with hA
    have hA' : 0 ≤ A := Real.iSup_nonneg fun i => amplitudeFrom_nonneg hR0 hV.dist_nonneg
    have hle (dirs : List (Fin 3)) (hd : dirs.length ≤ 2) : amplitudeFrom ε R ρ' (fun z => R ^ dirs.length * gdiffs e dirs h z) ≤ A := by
      have h1 := le_ciSup (Set.finite_range fun i : DiffIndex => amplitudeFrom ε R ρ' fun z => R ^ (i.1 : ℕ) * gdiffs e (List.ofFn i.2) h z).bddAbove ⟨⟨dirs.length, by omega⟩, dirs.get⟩
      simp only [List.ofFn_get] at h1
      exact h1
    have hvalA (dirs : List (Fin 3)) (hd : dirs.length ≤ 2) (z : X) : R ^ ((3 + alphaExp ε) / 2) * |R ^ dirs.length * gdiffs e dirs h z| ≤ A * (1 + ρ' z / R) :=
      (hval dirs hd z).trans (mul_le_mul_of_nonneg_right (hle dirs hd) (hwR z).le)
    have hvalA0 (z : X) : R ^ ((3 + alphaExp ε) / 2) * |h z| ≤ A * (1 + ρ' z / R) := by simpa only [List.length_nil, pow_zero, one_mul, gdiffs_nil] using hvalA [] (by simp) z
    have ht : 0 ≤ (r / R) ^ ((3 - alphaExp ε) / 2) * A := mul_nonneg hq hA'
    have h1 := hasAmplitudeMoment_diff hS hV hr0 hO.measurable_obs hF (mul_nonneg hM ht) (fun dirs hd z => by
      simp only [hmean]
      exact (key A hA' hvalA0 dirs hd (hvalA dirs hd)).2 z) m
    refine moment_mono h1 ?_
    have h3 := mul_le_mul_of_nonneg_left (hfin _ ht) (by linarith : (0 : ℝ) ≤ Fintype.card DiffIndex)
    unfold sizeConst
    linarith

end Phi44Eps.Proofs.ObsSize
