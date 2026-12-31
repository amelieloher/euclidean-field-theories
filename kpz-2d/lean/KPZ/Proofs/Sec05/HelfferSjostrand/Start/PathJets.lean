module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Bridge
public import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Average
public import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import KPZ.Proofs.Foundations.Flow.KernelBound.ExpJet
import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Flow.RegularDeriv
import KPZ.Proofs.Foundations.Profile.Smoothness
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Moments of spatial derivatives of the short-time integrand

In (8.4) the free heat density is absorbed into the path law. Spatial derivatives act on the
initial mass and on the translated noise profile.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothStart

open KernelProof

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ}

private noncomputable def endpointMap : (Fin 2 → ℝ) →L[ℝ] Plane × Plane :=
  Primitive.plane.toContinuousLinearMap.prod Primitive.plane.toContinuousLinearMap

private noncomputable def translateProfile (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (t : ℝ) (o : Fin 2 → ℝ) (b : FlowStepParams) (z : Fin 2 → ℝ) : NoiseSpace l :=
  pathProfile η d v l (Icc 0 t) (flowStepPath 0 t (Primitive.plane (z - o)) b)

private theorem measurable_translateProfile (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (t : ℝ) (o : Fin 2 → ℝ) :
    Measurable (fun q : (Fin 2 → ℝ) × FlowStepParams =>
      translateProfile η d v l t o q.2 q.1) := by
  let y (q : (Fin 2 → ℝ) × FlowStepParams) := Primitive.plane (q.1 - o)
  have hy : Measurable y := Primitive.plane.continuous.measurable.comp
    (measurable_fst.sub_const o)
  have he : Measurable (fun q : (Fin 2 → ℝ) × FlowStepParams =>
      ((y q + Real.sqrt t • q.2.1, y q), q.2.2)) :=
    ((hy.add (measurable_snd.fst.const_smul (Real.sqrt t))).prodMk hy).prodMk measurable_snd.snd
  exact (Profile.continuous_profile η hd hv hl measurableSet_Icc
    (isCompact_Icc.measure_lt_top)).measurable.comp
      ((Measurability.measurable_bridgePath 0 (0 + t)).comp he)

private theorem exists_translated_bounds (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (m : ℕ) :
    ∃ B ≥ 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ o b,
      ContDiff ℝ (⊤ : ℕ∞) (translateProfile η d v l t o b) ∧
      ∀ α : List (Fin 2), α.length ≤ m → ∀ z,
        ‖coordinateDeriv α (translateProfile η d v l t o b) z‖ ≤ B := by
  obtain ⟨C, hC⟩ := profileDerivBound η d l hd hl m
  let A := endpointMap
  let M := max 1 ‖A‖
  refine ⟨max C 0 * Real.sqrt v * M ^ m, by positivity, ?_⟩
  intro t ht ht₁ o b
  let a := (Real.sqrt t • b.1, (0 : Plane)) - A o
  let F (e : Plane × Plane) :=
    pathProfile η d v l (Icc 0 t) (bridgePath 0 t e.1 e.2 b.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    Profile.smooth_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top 0 t b.2
  have he : translateProfile η d v l t o b = (fun q => F (q + a)) ∘ A := by
    funext z
    have hpair : A z + a =
        (Primitive.plane (z - o) + Real.sqrt t • b.1, Primitive.plane (z - o)) := by
      rw [map_sub]
      apply Prod.ext
      · change Primitive.plane z + (Real.sqrt t • b.1 - Primitive.plane o) =
          Primitive.plane z - Primitive.plane o + Real.sqrt t • b.1
        abel
      · change Primitive.plane z + (0 - Primitive.plane o) =
          Primitive.plane z - Primitive.plane o
        abel
    simp only [Function.comp_apply, hpair, F, translateProfile, flowStepPath, zero_add]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun q => F (q + a)) :=
    hF.comp (contDiff_id.add contDiff_const)
  have hg := hshift.comp A.contDiff
  refine ⟨he ▸ hg, fun α hα z => ?_⟩
  rw [he, coordinateDeriv_eq_iteratedFDeriv α hg,
    A.iteratedFDeriv_comp_right hshift z (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  have hvec (k : Fin α.length) : ‖A (Pi.single (α.get k) 1)‖ ≤ M :=
    (A.le_opNorm _).trans (by rw [Pi.norm_single, norm_one, mul_one]; exact le_max_right _ _)
  have hnorm := ContinuousMultilinearMap.le_opNorm_mul_pow_of_le
    (iteratedFDeriv ℝ α.length F (A z + a))
    ((pi_norm_le_iff_of_nonneg (by dsimp only [M]; positivity)).2 hvec)
  have hbound := hC v hv 0 t ht b.2 (A z + a) α.length hα
  rw [sub_zero] at hbound
  have hroot : Real.sqrt (v * t) ≤ Real.sqrt v :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right hv ht₁)
  exact hnorm.trans (mul_le_mul
    (hbound.trans (mul_le_mul (le_max_left _ _) hroot (Real.sqrt_nonneg _) (le_max_right _ _)))
    (pow_le_pow_right₀ (le_max_left _ _) hα) (by positivity) (by positivity))

/-- The averaged mass in (8.4), with a deterministic translated prefactor,
has spatial moments uniform over short intervals. -/
public theorem exists_mass_box_moments (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hlt : l < ⊤) (j : ℕ) {L : ℝ} (hL : 0 < L) (o : Fin 2 → ℝ)
    {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hper : IsPeriodic l g)
    (R : ℝ) :
    ∃ D : ℕ → ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ c : ℝ, |c| ≤ R →
        ∃ U : Ω → (Fin 2 → ℝ) → ℝ,
          Measurable (Function.uncurry U) ∧
          (∀ z, ∀ᵐ ω ∂P,
            Integrable (fun b => g (Primitive.plane (z - o) + Real.sqrt t • b.1) *
              Real.exp (ξ (pathProfile η d v l (Icc 0 t)
                (flowStepPath 0 t (Primitive.plane (z - o)) b)) ω + c)) flowStepLaw ∧
            U ω z = ∫ b, g (Primitive.plane (z - o) + Real.sqrt t • b.1) *
              Real.exp (ξ (pathProfile η d v l (Icc 0 t)
                (flowStepPath 0 t (Primitive.plane (z - o)) b)) ω + c) ∂flowStepLaw) ∧
          (∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (U ω)) ∧
          ∀ p : ℕ, 1 ≤ p →
            ∫⁻ ω, boxDerivSup j L (U ω) ^ p ∂P ≤ ENNReal.ofReal (D p) := by
  let A := Primitive.plane.toContinuousLinearMap
  let M := max 1 ‖A‖
  choose B hB hprof using fun m => exists_translated_bounds (η := η) hd hv hl m
  choose C hC₀ hC using exists_jet_bound hl hlt hper hg
  choose E hE hEm using fun m p => exists_expJetBound_moment (l := l) m 2 p (B m)
  let G (m : ℕ) := (∑ k ∈ Finset.range (m + 1), C k) * M ^ m
  have hG (m : ℕ) : 0 ≤ G m :=
    mul_nonneg (Finset.sum_nonneg fun k _ => hC₀ k) (by dsimp only [M]; positivity)
  let K (m : ℕ) := 2 ^ m * G m * Real.exp R
  let D₀ (m p : ℕ) := K (m + 2) ^ p * E (m + 2) p
  obtain ⟨D, hD⟩ := average_box_moments 2 j hL D₀
  refine ⟨D, ?_⟩
  intro Ω _ P _ ξ hξ t ht ht₁ c hc
  let f (z : Fin 2 → ℝ) (b : FlowStepParams) := g (A (z - o) + Real.sqrt t • b.1)
  let k := translateProfile η d v l t o
  let F (q : (Fin 2 → ℝ) × (Ω × FlowStepParams)) :=
    f q.1 q.2.2 * Real.exp c * Real.exp (ξ (k q.2.2 q.1) q.2.1)
  have hF : Measurable F := by
    have hm : Measurable (fun q : (Fin 2 → ℝ) × (Ω × FlowStepParams) =>
        f q.1 q.2.2) :=
      hg.continuous.measurable.comp
        ((A.continuous.measurable.comp (measurable_fst.sub_const o)).add
          (measurable_snd.snd.fst.const_smul (Real.sqrt t)))
    exact (hm.mul_const _).mul
      ((hξ.measurable_uncurry.comp
        (((measurable_translateProfile (η := η) hd hv hl t o).comp
          (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst)).exp)
  have hf (b : FlowStepParams) : ContDiff ℝ (⊤ : ℕ∞) (fun z => f z b) :=
    hg.comp ((A.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hkg (b : FlowStepParams) := (hprof 0 ht ht₁ o b).1
  have hs (b : FlowStepParams) :
      ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (fun z => ξ (k b z) ω) :=
    (regularDeriv l Ω P ξ hξ 2 (k b) (hkg b)).mono fun _ he => he.1
  have hFs (b : FlowStepParams) : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (fun z => F (z, (ω, b))) :=
    (hs b).mono fun _ he => ((hf b).mul contDiff_const).mul he.exp
  have hdet (m i : ℕ) (hi : i ≤ m) (b : FlowStepParams) (z : Fin 2 → ℝ) :
      ‖iteratedFDeriv ℝ i (fun z => f z b * Real.exp c) z‖ ≤ G m * Real.exp R := by
    let a := Real.sqrt t • b.1 - A o
    have he : (fun z => f z b * Real.exp c) =
        Real.exp c • ((fun x => g (x + a)) ∘ A) := by
      funext z
      simp only [f, map_sub, Pi.smul_apply, smul_eq_mul, Function.comp_apply, a]
      rw [mul_comm]
      congr 2
      abel
    have hga : ContDiff ℝ (⊤ : ℕ∞) (fun x => g (x + a)) :=
      hg.comp (contDiff_id.add contDiff_const)
    rw [he, iteratedFDeriv_const_smul_apply
      (((hga.comp A.contDiff).of_le (by simp)).contDiffAt),
      A.iteratedFDeriv_comp_right hga z (by simp), iteratedFDeriv_comp_add_right,
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm (Real.exp c)]
    have hCsum : C i ≤ ∑ k ∈ Finset.range (m + 1), C k :=
      Finset.single_le_sum (fun k _ => hC₀ k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hA : ‖A‖ ^ i ≤ M ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi)
    exact mul_le_mul
      (mul_le_mul ((hC i _).trans hCsum) hA (by positivity)
        (Finset.sum_nonneg fun k _ => hC₀ k))
      (Real.exp_le_exp.mpr ((le_abs_self _).trans hc)) (Real.exp_nonneg _) (hG _)
  have hbound (m : ℕ) (α : List (Fin 2)) (hα : α.length ≤ m + 2)
      (z : Fin 2 → ℝ) (b : FlowStepParams) (p : ℕ) (_hp : 1 ≤ p) :
      ∫⁻ ω, ‖jetField F α (z, (ω, b))‖ₑ ^ p ∂P ≤ ENNReal.ofReal (D₀ m p) := by
    let n := m + 2
    have hK : 0 ≤ K n := by
      dsimp only [K]
      exact mul_nonneg (mul_nonneg (by positivity) (hG n)) (Real.exp_nonneg _)
    have he := ae_coordinateDeriv_noise hξ regularDeriv (hkg b)
    refine (lintegral_mono_ae (g := fun ω =>
      ENNReal.ofReal ((K n * expJetBound n (k b) ξ z ω) ^ p)) ?_).trans ?_
    · filter_upwards [hFs b, hs b, he] with ω hFω hω hder
      have hExp (i : ℕ) (hi : i ≤ n) :
          ‖iteratedFDeriv ℝ i (fun z => Real.exp (ξ (k b z) ω)) z‖ ≤
            expJetBound n (k b) ξ z ω :=
        norm_iteratedFDeriv_exp_noise_le n hω ω z (fun β => hder β z) i hi
      have hExp₀ := (norm_nonneg _).trans (hExp 0 (Nat.zero_le _))
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      rw [jetField_eq F (ω, b) hFω, coordinateDeriv_eq_iteratedFDeriv α hFω]
      refine (ContinuousMultilinearMap.le_opNorm_mul_pow_of_le (b := 1) _ ?_).trans ?_
      · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by
          rw [Pi.norm_single, norm_one])
      rw [one_pow, mul_one]
      refine (norm_iteratedFDeriv_mul_le ((hf b).mul contDiff_const) hω.exp z
        (by simp)).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (α.length + 1),
          (α.length.choose i : ℝ) * (G n * Real.exp R * expJetBound n (k b) ξ z ω) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hdet n i (hi'.trans hα) b z)
                (hExp _ ((Nat.sub_le _ _).trans hα)) (norm_nonneg _)
                (mul_nonneg (hG _) (Real.exp_nonneg _))) (by positivity)
        _ = 2 ^ α.length * (G n * Real.exp R * expJetBound n (k b) ξ z ω) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
            norm_num
        _ ≤ _ := by
            dsimp only [K]
            rw [show 2 ^ n * G n * Real.exp R * expJetBound n (k b) ξ z ω =
              2 ^ n * (G n * Real.exp R * expJetBound n (k b) ξ z ω) by ring]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hα)
              (mul_nonneg (mul_nonneg (hG _) (Real.exp_nonneg _)) hExp₀)
    · simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hK _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul' le_rfl
          (hEm n p ξ hξ.toIsWhiteNoise (k b) z (fun β hβ =>
            (hprof n ht ht₁ o b).2 β hβ z))).trans_eq
          (ENNReal.ofReal_mul (pow_nonneg hK _)).symm
  obtain ⟨U, hUM, hU, hUs, hUm⟩ := hD flowStepLaw P F hF hFs hbound
  refine ⟨U, hUM, ?_, hUs, hUm⟩
  intro z
  have hm : Measurable (fun q : Ω × FlowStepParams => F (z, q)) :=
    hF.comp (measurable_prodMk_left (x := z))
  have hi : Integrable (fun q : Ω × FlowStepParams => F (z, q)) (P.prod flowStepLaw) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod_symm _ hm.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : FlowStepParams, ENNReal.ofReal (D₀ 0 1) ∂flowStepLaw :=
        lintegral_mono fun b => by
          simpa only [jetField, pow_one] using hbound 0 [] (by decide) z b 1 le_rfl
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  filter_upwards [hU z, hi.prod_right_ae] with ω he hi
  have hform (b : FlowStepParams) : F (z, (ω, b)) =
      g (Primitive.plane (z - o) + Real.sqrt t • b.1) *
        Real.exp (ξ (pathProfile η d v l (Icc 0 t)
          (flowStepPath 0 t (Primitive.plane (z - o)) b)) ω + c) := by
    simp only [F, f, k, A, translateProfile, ContinuousLinearEquiv.coe_coe, Real.exp_add]
    ring
  simpa only [hform] using And.intro hi he

end KPZ.Foundations.SmoothStart
