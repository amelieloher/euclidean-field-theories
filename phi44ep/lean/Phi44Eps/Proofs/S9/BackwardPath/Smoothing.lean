module

public import Phi44Eps.Proofs.S9.BackwardPath.System
import Phi44Eps.Proofs.S9.BackwardPath.ParamIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The smoothing by the kernels `Q_u`

The integral `∫_r^b ∑_j q_u(x,j) F_u(j) du` of the drift or of the response is the restriction of a `C²` function on `ℝ³`, whose derivatives of order `k ≤ 2` are bounded by `r^{-k} ∫_r^b ∑_y L'_u(ξ,y) |W_u(y)| du` with the kernel `L'` of the
envelope (`paper/phi44eps.tex`, lines 3224–3226 and 3240–3247: the derivatives fall on `Q_u`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed

/-- Differentiation under `∫ ∑_j`. -/
theorem contDiff_integral_tsum (n : ℕ) {J : Type} [Countable J] {μ : Measure ℝ} {f : ℝ → J → Space → ℝ} (hC : ∀ j, ∀ᵐ u ∂μ, ContDiff ℝ n (f u j)) (hm : ∀ j ξ, AEStronglyMeasurable (fun u => f u j ξ) μ)
    (hb : ∀ ξ, ∃ δ > (0 : ℝ), ∃ B : ℝ → J → ℝ, (∀ j, AEStronglyMeasurable (fun u => B u j) μ) ∧ ∑' j, ∫⁻ u, ENNReal.ofReal |B u j| ∂μ ≠ ⊤ ∧
      ∀ j, ∀ᵐ u ∂μ, ∀ ξ' ∈ Metric.ball ξ δ, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f u j) ξ'‖ ≤ B u j) :
    ContDiff ℝ n (fun ξ => ∫ u, ∑' j, f u j ξ ∂μ) ∧ ∀ k ≤ n, ∀ ξ, ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun ξ => ∫ u, ∑' j, f u j ξ ∂μ) ξ‖ ≤ ∑' j, ∫⁻ u, ENNReal.ofReal ‖iteratedFDeriv ℝ k (f u j) ξ‖ ∂μ := by
  let mJ : MeasurableSpace J := ⊤
  have hJ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have he (j : J) : MeasurableEmbedding fun u : ℝ => (u, j) := measurableEmbedding_prod_mk_right j
  let ν : Measure (ℝ × J) := Measure.sum fun j => μ.map fun u => (u, j)
  have hae {P : ℝ × J → Prop} (h : ∀ j, ∀ᵐ u ∂μ, P (u, j)) : ∀ᵐ ω ∂ν, P ω := Measure.ae_sum_iff.2 fun j => (he j).ae_map_iff.2 (h j)
  have hmeas {E : Type} [NormedAddCommGroup E] {g : ℝ × J → E} (h : ∀ j, AEStronglyMeasurable (fun u => g (u, j)) μ) : AEStronglyMeasurable g ν :=
    aestronglyMeasurable_sum_measure_iff.2 fun j => (he j).aestronglyMeasurable_map_iff.2 (h j)
  have hlin (g : ℝ × J → ℝ≥0∞) : ∫⁻ ω, g ω ∂ν = ∑' j, ∫⁻ u, g (u, j) ∂μ := by
    rw [lintegral_sum_measure]
    exact tsum_congr fun j => (he j).lintegral_map _
  have hBi {B : ℝ → J → ℝ} (h1 : ∀ j, AEStronglyMeasurable (fun u => B u j) μ) (h2 : ∑' j, ∫⁻ u, ENNReal.ofReal |B u j| ∂μ ≠ ⊤) : Integrable (fun ω : ℝ × J => B ω.1 ω.2) ν := by
    refine ⟨hmeas h1, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hlin]
    simpa only [Real.enorm_eq_ofReal_abs] using h2.lt_top
  have key := contDiff_integral (ν := ν) n (f := fun ω : ℝ × J => f ω.1 ω.2) (hae hC) (fun ξ => hmeas fun j => hm j ξ) fun ξ => by
    obtain ⟨δ, hδ, B, h1, h2, h3⟩ := hb ξ
    exact ⟨δ, hδ, fun ω => B ω.1 ω.2, hBi h1 h2, hae h3⟩
  have hint (ξ : Space) : ∫ ω, f ω.1 ω.2 ξ ∂ν = ∫ u, ∑' j, f u j ξ ∂μ := by
    obtain ⟨δ, hδ, B, h1, h2, h3⟩ := hb ξ
    have hle (j : J) : ∀ᵐ u ∂μ, ‖f u j ξ‖ ≤ B u j := (h3 j).mono fun u hu => by simpa only [norm_iteratedFDeriv_zero] using hu ξ (Metric.mem_ball_self hδ) 0 (Nat.zero_le _)
    have hi : Integrable (fun ω : ℝ × J => f ω.1 ω.2 ξ) ν := (hBi h1 h2).mono' (hmeas fun j => hm j ξ) (hae hle)
    rw [integral_sum_measure hi, integral_tsum (fun j => hm j ξ)]
    · exact tsum_congr fun j => (he j).integral_map _
    · refine ne_top_of_le_ne_top h2 (ENNReal.tsum_le_tsum fun j => lintegral_mono_ae ((hle j).mono fun u hu => ?_))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hu.trans (le_abs_self _))
  simp only [hint, hlin] at key
  exact key

variable {X I : Type}

/-- The envelope as a real number. -/
private noncomputable def env (p : I × Site → Space) (ε C₀ u : ℝ) (ξ : Space) (j : I × Site) : ℝ := C₀ * cutMass ε u * (u ^ 3)⁻¹ * Real.exp (-(‖ξ - p j‖ / u)) / u

section System

variable [Fintype I] {B : BackwardSystem X} {ε c β C' a b C₀ : ℝ} {p : I × Site → Space} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {Gb : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {cv : I → ℝ → Field → Site → Site → ℝ} {G : ℝ → I → Site → ℝ≥0∞} {Q : ℝ → Space → I × Site → ℝ}

/-- **The smoothing by `Q_u`.** -/
theorem IsSystem.exists_smooth (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hC₀ : 0 ≤ C₀) (hC' : 0 ≤ C') (hc : 0 < c) (ha : 0 < a) {W : ℝ → X → ℝ}
    (hW : Regular (fun x => 1 + ‖B.pos x‖) a b W) {F : ℝ → I × Site → ℝ} (hF : IsCoeff κ ρ G a b W F) {r : ℝ} (hr : r ∈ Icc a b) :
    ∃ S : Space → ℝ, ContDiff ℝ 2 S ∧ (∀ x, S (B.pos x) = ∫ u in r..b, ∑' j, q u x j * F u j) ∧
      ∀ k ≤ 2, ∀ ξ, ENNReal.ofReal ‖iteratedFDeriv ℝ k S ξ‖ ≤ ENNReal.ofReal (r⁻¹ ^ k) * ∫⁻ u in Ioc r b, ∑' y, driftMajorant κ (envelope p ε C₀ u) (G u) ξ y * ENNReal.ofReal |W u (ρ y)| := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hI {u : ℝ} (hu : u ∈ Ioc r b) : u ∈ Icc a b := ⟨hr.1.trans hu.1.le, hu.2⟩
  have hae {P : ℝ → Prop} (h : ∀ u ∈ Ioc r b, P u) : ∀ᵐ u ∂volume.restrict (Ioc r b), P u := (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h)
  have hFm (j : I × Site) : AEStronglyMeasurable (fun u => F u j) (volume.restrict (Ioc r b)) := (hF.meas j).mono_measure (Measure.restrict_mono (fun u hu => hI hu) le_rfl)
  have henv0 {u : ℝ} (hu : u ∈ Icc a b) (ξ : Space) (j : I × Site) : 0 ≤ env p ε C₀ u ξ j := by
    have hu0 := ha.trans_le hu.1
    have := cutMass_pos' hε hu0
    unfold env
    positivity
  have henvm (ξ : Space) (j : I × Site) : Measurable fun u => env p ε C₀ u ξ j := by
    unfold env cutMass
    fun_prop
  -- the sum of the integrals of the envelopes
  have hsum (ξ : Space) : ∑' j, ∫⁻ u in Ioc r b, ENNReal.ofReal (env p ε C₀ u ξ j) * ENNReal.ofReal |F u j| ≤ ∫⁻ u in Ioc r b, ∑' y, driftMajorant κ (envelope p ε C₀ u) (G u) ξ y * ENNReal.ofReal |W u (ρ y)| := by
    have hmm (j : I × Site) : AEMeasurable (fun u => ENNReal.ofReal (env p ε C₀ u ξ j) * ENNReal.ofReal |F u j|) (volume.restrict (Ioc r b)) :=
      ((henvm ξ j).ennreal_ofReal.aemeasurable).mul (hFm j).norm.aemeasurable.ennreal_ofReal
    rw [← lintegral_tsum hmm]
    exact setLIntegral_mono' measurableSet_Ioc fun u hu => hF.tsum_le (envelope p ε C₀ u) (hI hu) ξ
  have hfin (ξ : Space) : ∫⁻ u in Ioc r b, ∑' y, driftMajorant κ (envelope p ε C₀ u) (G u) ξ y * ENNReal.ofReal |W u (ρ y)| ≠ ⊤ := by
    obtain ⟨A, hA⟩ := hW.growth
    have h1 := fun u (hu : u ∈ Ioc r b) => H.rate'.tsum_growth_le hc ha (abs_nonneg A) (w := fun u y => W u (ρ y)) (fun u hu y => by
      rw [← H.pos y]
      exact (hA u hu _).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) (hI hu) ξ
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc fun u hu => (h1 u hu).trans (ENNReal.ofReal_le_ofReal (q := C' / r * (|A| * (1 + b / c) * (1 + c * ‖ξ - 0‖ / r))) ?_))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    · have hb0 := hr0.trans_le hr.2
      have h2 := hu.1.le
      have hu0 := hr0.trans hu.1
      have h3 : 0 ≤ |A| * (1 + b / c) * (1 + c * ‖ξ - 0‖ / u) := by positivity
      gcongr
  -- the bounds for the derivatives of the terms
  have hjet {u : ℝ} (hu : u ∈ Ioc r b) (j : I × Site) (ξ : Space) {k : ℕ} (hk : k ≤ 2) : ENNReal.ofReal ‖iteratedFDeriv ℝ k (fun ξ => Q u ξ j * F u j) ξ‖ ≤
      ENNReal.ofReal (r⁻¹ ^ k) * (ENNReal.ofReal (env p ε C₀ u ξ j) * ENNReal.ofReal |F u j|) := by
    have e1 : (fun ξ => Q u ξ j * F u j) = F u j • fun ξ => Q u ξ j := by
      funext ξ
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e1, iteratedFDeriv_const_smul_apply ((H.smooth u (hI hu) j).of_le (by exact_mod_cast hk)).contDiffAt, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs, mul_comm, ← mul_assoc]
    refine mul_le_mul_left ((H.jet u (hI hu) ξ j k hk).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
    exact pow_le_pow_left₀ (inv_nonneg.2 (hr0.trans hu.1).le) (inv_anti₀ hr0 hu.1.le) k
  let D : ℝ := (1 + r⁻¹) ^ 2 * Real.exp 1
  have hD : 0 ≤ D := by positivity
  have key := contDiff_integral_tsum 2 (μ := volume.restrict (Ioc r b)) (f := fun u j ξ => Q u ξ j * F u j) (fun j => hae fun u hu => by
      exact_mod_cast (H.smooth u (hI hu) j).mul contDiff_const)
    (fun j ξ => (((H.cont ξ j).mono fun u hu => hI hu).aestronglyMeasurable measurableSet_Ioc).mul (hFm j)) fun ξ => by
      refine ⟨r, hr0, fun u j => D * (env p ε C₀ u ξ j * |F u j|), fun j => ((henvm ξ j).aestronglyMeasurable.mul (hFm j).norm).const_mul _, ?_, fun j => hae fun u hu ξ' hξ' k hk => ?_⟩
      · refine ne_top_of_le_ne_top (b := ENNReal.ofReal D * ∑' j, ∫⁻ u in Ioc r b, ENNReal.ofReal (env p ε C₀ u ξ j) * ENNReal.ofReal |F u j|) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (hfin ξ) (hsum ξ))) ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => le_of_eq ?_
        have h0 := henv0 (hI hu) ξ j
        rw [abs_of_nonneg (by positivity), ENNReal.ofReal_mul hD, ENNReal.ofReal_mul h0]
      · have h0 := henv0 (hI hu) ξ j
        have h0' := henv0 (hI hu) ξ' j
        have h1 := hjet hu j ξ' hk
        rw [← ENNReal.ofReal_mul h0', ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
        have hu0 := hr0.trans hu.1
        have h2 : env p ε C₀ u ξ' j ≤ Real.exp 1 * env p ε C₀ u ξ j := by
          have h3 : -(‖ξ' - p j‖ / u) ≤ 1 + -(‖ξ - p j‖ / u) := by
            have h4 := norm_sub_le_norm_sub_add_norm_sub ξ ξ' (p j)
            have h5 : ‖ξ - ξ'‖ ≤ u := by
              rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hξ'
              exact hξ'.le.trans hu.1.le
            have h6 : ‖ξ - p j‖ / u ≤ (u + ‖ξ' - p j‖) / u := div_le_div_of_nonneg_right (by linarith) hu0.le
            rw [add_div, div_self hu0.ne'] at h6
            linarith
          have := cutMass_pos' hε hu0
          unfold env
          calc _ ≤ C₀ * cutMass ε u * (u ^ 3)⁻¹ * Real.exp (1 + -(‖ξ - p j‖ / u)) / u := by gcongr
            _ = _ := by rw [Real.exp_add]; ring
        have h7 : r⁻¹ ^ k ≤ (1 + r⁻¹) ^ 2 := by
          have h8 : 0 < r⁻¹ := inv_pos.2 hr0
          exact (pow_le_pow_left₀ h8.le (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)
        calc _ ≤ r⁻¹ ^ k * (env p ε C₀ u ξ' j * |F u j|) := h1
          _ ≤ (1 + r⁻¹) ^ 2 * (Real.exp 1 * env p ε C₀ u ξ j * |F u j|) := by gcongr
          _ = _ := by simp only [D]; ring
  refine ⟨_, by exact_mod_cast key.1, fun x => ?_, fun k hk ξ => (key.2 k hk ξ).trans ?_⟩
  · rw [intervalIntegral.integral_of_le hr.2]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu => tsum_congr fun j => by rw [H.ext u (hI hu)]
  · refine le_trans ?_ (mul_le_mul_right (hsum ξ) _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun u hu => hjet hu j ξ hk

end System

end Phi44Eps.Proofs.BackPath
