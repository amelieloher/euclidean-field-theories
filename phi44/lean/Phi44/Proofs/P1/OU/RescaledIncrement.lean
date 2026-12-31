module

public import Phi44.Proofs.P1.OU.LyonsZheng
public import Phi44.Proofs.P1.OU.CellSums
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The fourth moment of increments of the rescaled tested field

Theorem D, Step 1 (paper line 4946): `𝔼[(Φ_R(t)[f] − Φ_R(s)[f])⁴] ≤ C |t−s|² ‖f‖⁴_{L²}`, uniformly in
`R > 0`, for every reversible solution of (e.langevin) for which the tested field is integrable.
The lattice bound for finitely supported weights (`ou_langevin_increment_fourth`) is extended to the
weights `f_R` by Fatou's lemma.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m g : ℝ} {μ : Measure Field}
  {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}

/-- **Lyons–Zheng bound for the rescaled tested field** (Theorem D, Step 1, paper line 4946). -/
public theorem ou_rescaled_increment_fourth [IsProbabilityMeasure P]
    (hφ : IsLangevinSolution m g μ ξ φ P) (hrev : IsReversibleProcess φ P) (f : SchwartzTestFn)
    {R : ℝ} (hR : 0 < R)
    (hint : ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u →
      Integrable (fun y : Space => f y * (R * φ (R ^ 2 * u) ω (floorSite R y))))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, ‖rescaledTested φ R f t ω - rescaledTested φ R f s ω‖ₑ ^ 4 ∂P ≤
      ouGauss4 * (ENNReal.ofReal (2 * ((t - s) * ∫ y : Space, f y ^ 2))) ^ 2 := by
  have ht0 : 0 ≤ t := hs.trans hst
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter (Finset Site))
  set a : Site → ℝ := ouCellCoef f R with ha
  set S : ℕ → Ω → ℝ := fun K ω => ∑ x ∈ u K, a x * (φ (R ^ 2 * t) ω x - φ (R ^ 2 * s) ω x) with hS
  have hbound : ∀ K, ∫⁻ ω, ‖S K ω‖ₑ ^ 4 ∂P ≤
      ouGauss4 * (ENNReal.ofReal (2 * ((t - s) * ∫ y : Space, f y ^ 2))) ^ 2 := by
    intro K
    have h1 := ou_langevin_increment_fourth hφ hrev (u K) a (s := R ^ 2 * s) (t := R ^ 2 * t)
      (by positivity) (by gcongr)
    refine h1.trans (mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2) _)
    have h2 := ou_cellCoef_sq_le f hR (u K)
    have : (R ^ 2 * t - R ^ 2 * s) * ∑ x ∈ u K, a x ^ 2 =
        (t - s) * (R ^ 2 * ∑ x ∈ u K, a x ^ 2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t - s by linarith)
    linarith
  have hSm : ∀ K, AEMeasurable (S K) P := fun K => by
    refine Finset.aemeasurable_fun_sum _ fun x _ => ?_
    exact aemeasurable_const.mul (((measurable_pi_apply x).comp_aemeasurable
      (hrev.1 _ (by positivity))).sub ((measurable_pi_apply x).comp_aemeasurable
      (hrev.1 _ (by positivity))))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun K => S K ω) atTop
      (𝓝 (rescaledTested φ R f t ω - rescaledTested φ R f s ω)) := by
    filter_upwards [hint] with ω hω
    have ht := ou_hasSum_cells (ψ := fun x => φ (R ^ 2 * t) ω x) (hω t ht0)
    have hs' := ou_hasSum_cells (ψ := fun x => φ (R ^ 2 * s) ω x) (hω s hs)
    have := (ht.sub hs').comp hu
    refine this.congr fun K => ?_
    simp only [Function.comp_apply, hS, ha, mul_sub, Finset.sum_sub_distrib]
  have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
    (f := fun K ω => ‖S K ω‖ₑ ^ 4) fun K => (hSm K).enorm.pow_const 4
  have hlim : ∀ᵐ ω ∂P, liminf (fun K => ‖S K ω‖ₑ ^ 4) atTop =
      ‖rescaledTested φ R f t ω - rescaledTested φ R f s ω‖ₑ ^ 4 := by
    filter_upwards [hconv] with ω hω
    exact (((ENNReal.continuous_pow 4).comp continuous_enorm).tendsto _ |>.comp hω).liminf_eq
  calc ∫⁻ ω, ‖rescaledTested φ R f t ω - rescaledTested φ R f s ω‖ₑ ^ 4 ∂P
      = ∫⁻ ω, liminf (fun K => ‖S K ω‖ₑ ^ 4) atTop ∂P :=
        (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun K => ∫⁻ ω, ‖S K ω‖ₑ ^ 4 ∂P) atTop := hfat
    _ ≤ _ := (liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hbound))

private theorem ou_pi_enorm_pow_le {n : ℕ} (v : Fin n → ℝ) : ‖v‖ₑ ^ 4 ≤ ∑ j, ‖v j‖ₑ ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : v = 0 := Subsingleton.elim _ _
    simp [this]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) Finset.univ_nonempty
      (fun j => ‖v j‖₊)
    have hv : ‖v‖ₑ = ‖v j‖ₑ := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, Pi.nnnorm_def, hj]
    rw [hv]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ₑ ^ 4) (fun _ _ => zero_le) (Finset.mem_univ j)

/-- The fourth-moment bound for the joint tested path, uniformly in `R > 0`: the Kolmogorov bound
`𝔼‖X_t − X_s‖⁴ ≤ C |t−s|²` with `C = ∑ⱼ ouGauss4 · (2‖fⱼ‖²_{L²})²` (paper line 4946). Here `X` is
the path `t ↦ (Φ_R(t)[fⱼ])ⱼ`. -/
public theorem ou_rescaledPath_increment_fourth [IsProbabilityMeasure P]
    (hφ : IsLangevinSolution m g μ ξ φ P) (hrev : IsReversibleProcess φ P) {n : ℕ}
    (f : Fin n → SchwartzTestFn) {R : ℝ} (hR : 0 < R)
    (hreg : ∀ j, ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u →
        Integrable (fun y : Space => f j y * (R * φ (R ^ 2 * u) ω (floorSite R y))))
    (X : Ω → C(ℝ≥0, Fin n → ℝ)) (hXm : AEMeasurable X P)
    (hX : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (j : Fin n), X ω t j = rescaledTested φ R (f j) t ω)
    (s t : ℝ≥0) :
    ∫⁻ ω, ‖X ω t - X ω s‖ₑ ^ 4 ∂P ≤
      (∑ j, ouGauss4 * (ENNReal.ofReal (2 * ∫ y : Space, f j y ^ 2)) ^ 2) * edist s t ^ 2 := by
  wlog hst : s ≤ t generalizing s t
  · have := this t s (le_of_not_ge hst)
    simpa only [enorm_sub_rev (X _ s), edist_comm] using this
  have hcomp : ∀ j, ∫⁻ ω, ‖X ω t j - X ω s j‖ₑ ^ 4 ∂P ≤
      ouGauss4 * (ENNReal.ofReal (2 * ∫ y : Space, f j y ^ 2)) ^ 2 * edist s t ^ 2 := by
    intro j
    have h1 := ou_rescaled_increment_fourth hφ hrev (f j) hR (hreg j)
      (s := (s : ℝ)) (t := (t : ℝ)) s.2 (by exact_mod_cast hst)
    have : ∫⁻ ω, ‖X ω t j - X ω s j‖ₑ ^ 4 ∂P =
        ∫⁻ ω, ‖rescaledTested φ R (f j) t ω - rescaledTested φ R (f j) s ω‖ₑ ^ 4 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hX] with ω hω
      rw [hω t j, hω s j]
    rw [this]
    refine h1.trans ?_
    have e : edist s t = ENNReal.ofReal ((t : ℝ) - s) := by
      rw [edist_dist, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by simpa using hst)]
    have hI : 0 ≤ ∫ y : Space, f j y ^ 2 := integral_nonneg fun y => sq_nonneg _
    have e2 : ENNReal.ofReal (2 * (((t : ℝ) - s) * ∫ y : Space, f j y ^ 2)) =
        ENNReal.ofReal (2 * ∫ y : Space, f j y ^ 2) * ENNReal.ofReal ((t : ℝ) - s) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [e, e2, mul_pow, ← mul_assoc]
  have hmeas : ∀ j, AEMeasurable (fun ω => ‖X ω t j - X ω s j‖ₑ ^ 4) P := fun j => by
    have hc : ∀ u : ℝ≥0, AEMeasurable (fun ω => X ω u j) P := fun u =>
      ((measurable_pi_apply j).comp (ContinuousMap.measurable_eval u)).comp_aemeasurable hXm
    exact ((hc t).sub (hc s)).enorm.pow_const 4
  calc ∫⁻ ω, ‖X ω t - X ω s‖ₑ ^ 4 ∂P ≤ ∫⁻ ω, ∑ j, ‖X ω t j - X ω s j‖ₑ ^ 4 ∂P :=
        lintegral_mono fun ω => ou_pi_enorm_pow_le _
    _ = ∑ j, ∫⁻ ω, ‖X ω t j - X ω s j‖ₑ ^ 4 ∂P := lintegral_finsetSum' _ fun j _ => hmeas j
    _ ≤ ∑ j, ouGauss4 * (ENNReal.ofReal (2 * ∫ y : Space, f j y ^ 2)) ^ 2 * edist s t ^ 2 :=
        Finset.sum_le_sum fun j _ => hcomp j
    _ = _ := (Finset.sum_mul _ _ _).symm

end Phi44.Proofs
