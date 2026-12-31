module

public import SigmaModel.Statements.Reflection.Edge
import SigmaModel.Proofs.Reflection.Form.Plane
import SigmaModel.Proofs.Reflection.Moments.Spin
import SigmaModel.Proofs.Reflection.Limits.Symmetry
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-!
# PlaneSpinRayleighLower (L6606, L6616)

The bond form turns a common upper bound for the diagonal Rayleigh quotients into
an estimate on every shifted spin coordinate.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace SigmaModel
namespace ReflectionRayleigh

local notation "Ω" => Config (Site 0 0)

variable {n : ℕ}

/-- A unit translation preserves the dyadic plane law. -/
theorem shift_preserving {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hμ : IsDyadicPlaneLimit hn β μ) : MeasurePreserving shiftOne μ.1 μ.1 := by
  have heq : (fun (q : Ω n) x =>
      q (((1, 0) : Site 0 0) + sqMap (false, false, false) x)) = shiftOne := by
    funext q x
    rcases x with ⟨a, b⟩
    simp [sqMap, shiftOne, Prod.mk_add_mk, add_comm]
  rw [← heq]
  exact DyadicPlaneSpatialSymmetry.proof n hn β μ hμ (1, 0) (false, false, false)

/-- Translation keeps a bounded finite-site test in the positive half-plane. -/
theorem halfLocal_shift {F : Ω n → ℝ} (hF : IsHalfLocal F) :
    IsHalfLocal (F ∘ shiftOne) := by
  classical
  obtain ⟨hm, ⟨C, hC⟩, A, hA, hdep⟩ := hF
  let step (x : Site 0 0) : Site 0 0 := (x.1 + 1, x.2)
  have hs : Measurable (shiftOne (n := n)) :=
    Measurable.of_eval fun x => measurable_pi_apply (step x)
  refine ⟨hm.comp hs, ⟨C, fun q => hC (shiftOne q)⟩, A.image step, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    change 0 ≤ coordInt y.1 + 1
    exact add_nonneg (hA y hy) zero_le_one
  · intro q r hqr
    exact hdep fun x hx => hqr (step x) (Finset.mem_image_of_mem step hx)

/-- Affine combinations keep the union of the finite supports. -/
theorem halfLocal_affine {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) (s : ℝ) :
    IsHalfLocal (fun q => F q + s * G q) := by
  classical
  obtain ⟨mF, ⟨C, hC⟩, A, hA, dA⟩ := hF
  obtain ⟨mG, ⟨D, hD⟩, B, hB, dB⟩ := hG
  refine ⟨mF.add (measurable_const.mul mG), ⟨C + |s| * D, fun q => ?_⟩,
    A ∪ B, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hC q)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD q) (abs_nonneg s)))
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hA x h
    · exact hB x h
  · intro q r h
    change F q + s * G q = F r + s * G r
    rw [dA (fun x hx => h x (Finset.mem_union_left _ hx)),
      dB (fun x hx => h x (Finset.mem_union_right _ hx))]

/-- Bounded half-plane tests belong to every `Lᵖ` of a finite measure. -/
theorem halfLocal_memLp {μ : Measure (Ω n)} [IsFiniteMeasure μ] {F : Ω n → ℝ}
    (hF : IsHalfLocal F) {p : ℝ≥0∞} : MemLp F p μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  exact MemLp.of_bound hF.1.aestronglyMeasurable C (Eventually.of_forall hC)

/-- The integrand of the reflection form is integrable on bounded local tests. -/
theorem integrable_pair {μ : Measure (Ω n)} [IsFiniteMeasure μ] {F G : Ω n → ℝ}
    (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    Integrable (fun q => F (reflect q) * G q) μ := by
  obtain ⟨C, hC⟩ := hF.2.1
  obtain ⟨D, hD⟩ := hG.2.1
  have hr : Measurable (reflect (n := n)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  apply Integrable.of_bound ((hF.1.comp hr).mul hG.1).aestronglyMeasurable (C * D)
  filter_upwards with q
  change ‖F (reflect q) * G q‖ ≤ C * D
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC (reflect q)))

private theorem reflForm_affine {μ : Measure (Ω n)} [IsFiniteMeasure μ]
    {F G H K : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G)
    (hH : IsHalfLocal H) (hK : IsHalfLocal K) (s : ℝ) :
    reflForm μ (fun q => F q + s * G q) (fun q => H q + s * K q) =
      reflForm μ G K * (s * s) + (reflForm μ F K + reflForm μ G H) * s +
        reflForm μ F H := by
  let a (q : Ω n) := (s * s) * (G (reflect q) * K q)
  let b (q : Ω n) := s * (F (reflect q) * K q + G (reflect q) * H q)
  have hFK := integrable_pair (μ := μ) hF hK
  have hGH := integrable_pair (μ := μ) hG hH
  have ha : Integrable a μ := (integrable_pair hG hK).const_mul _
  have hb : Integrable b μ := (hFK.add hGH).const_mul _
  have heq : reflForm μ (fun q => F q + s * G q) (fun q => H q + s * K q) =
      ∫ q, (a q + b q) + F (reflect q) * H q ∂μ := by
    unfold reflForm
    congr 1
    funext q
    dsimp [a, b]
    ring
  have houter := integral_add (ha.add hb) (integrable_pair hF hH)
  have hinner := integral_add ha hb
  have hcross := integral_add hFK hGH
  simp only [Pi.add_apply] at houter hinner hcross
  rw [heq, houter, hinner]
  simp only [a, b, integral_const_mul, hcross, reflForm]
  ring

/-- Cauchy–Schwarz for a symmetric reflection form with nonnegative diagonal. -/
theorem cut_cauchySchwarz {μ : Measure (Ω n)} [IsFiniteMeasure μ] (U : Ω n → Ω n)
    (hlocal : ∀ F, IsHalfLocal F → IsHalfLocal (F ∘ U))
    (hsymm : ∀ F G, IsHalfLocal F → IsHalfLocal G →
      reflForm μ F (G ∘ U) = reflForm μ G (F ∘ U))
    (hpos : ∀ F, IsHalfLocal F → 0 ≤ reflForm μ F (F ∘ U))
    {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) :
    |reflForm μ F (G ∘ U)| ≤
      √(reflForm μ F (F ∘ U)) * √(reflForm μ G (G ∘ U)) := by
  have hquad (s : ℝ) : 0 ≤
      reflForm μ G (G ∘ U) * (s * s) + (reflForm μ F (G ∘ U) + reflForm μ G (F ∘ U)) * s +
        reflForm μ F (F ∘ U) := by
    rw [← reflForm_affine hF hG (hlocal F hF) (hlocal G hG)]
    exact hpos _ (halfLocal_affine hF hG s)
  have hd := discrim_le_zero hquad
  rw [discrim, hsymm G F hG hF] at hd
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (hpos F hF), Real.sq_sqrt (hpos G hG)]
  nlinarith only [hd]

/-- The shifted reflection form is symmetric by translation and site reflection. -/
theorem bond_symm {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)} (hβ : 0 ≤ β)
    (hμ : IsDyadicPlaneLimit hn β μ) {F G : Ω n → ℝ} (hF : IsHalfLocal F)
    (hG : IsHalfLocal G) : reflForm μ.1 F (G ∘ shiftOne) = reflForm μ.1 G (F ∘ shiftOne) := by
  rw [(PlaneReflectionTransfer.proof n hn β hβ μ hμ F G hF hG).2.1]
  exact (PlaneReflectionTransfer.proof n hn β hβ μ hμ _ _ (halfLocal_shift hF) hG).1

/-- Integrals of measurable scalar observables are invariant under a preserving map. -/
theorem integral_preserving {μ : Measure (Ω n)} {U : Ω n → Ω n}
    (hU : MeasurePreserving U μ μ) {F : Ω n → ℝ} (hF : Measurable F) :
    (∫ q, F (U q) ∂μ) = ∫ q, F q ∂μ := by
  rw [← integral_map hU.measurable.aemeasurable hF.aestronglyMeasurable, hU.map_eq]

/-- Roots of nonnegative natural powers at positive distance. -/
theorem root_natPow {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    (b ^ (j + 1)) ^ (1 / ((j + 1 : ℕ) : ℝ)) = b := by
  rw [← Real.rpow_natCast_mul hb, mul_one_div_cancel (by positivity), Real.rpow_one]

private theorem upperBound_diagonal {hn : 0 < n} {β b : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    (hb : b ∈ upperBounds (transferRatios μ.1 (fun _ => True)))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ.1) = 0) :
    reflForm μ.1 F (F ∘ shiftOne) ≤ b * reflForm μ.1 F F := by
  let : IsProbabilityMeasure μ.1 := μ.2
  have hpos := PlaneCutPositivity.proof n hn β hβ μ hμ
  rcases (hpos F hF).1.eq_or_lt with hzero | hpositive
  · have hcs := cut_cauchySchwarz (μ := μ.1) id (fun _ h => h)
      (fun H K hH hK => (PlaneReflectionTransfer.proof n hn β hβ μ hμ H K hH hK).1)
      (fun H hH => (hpos H hH).1) hF (halfLocal_shift hF)
    simp only [Function.comp_id, ← hzero, Real.sqrt_zero, zero_mul, mul_zero] at hcs ⊢
    exact (le_abs_self _).trans hcs
  · exact (div_le_iff₀ hpositive).mp (hb ⟨F, hF, trivial, hmean, hpositive, rfl⟩)

private theorem shift_norm_bound {hn : 0 < n} {β b : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ) (hb₀ : 0 ≤ b)
    (hb : b ∈ upperBounds (transferRatios μ.1 (fun _ => True)))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ.1) = 0) :
    reflForm μ.1 (F ∘ shiftOne) (F ∘ shiftOne) ≤ b ^ 2 * reflForm μ.1 F F := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let G := F ∘ shiftOne
  have hG := halfLocal_shift hF
  have hGmean : (∫ q, G q ∂μ.1) = 0 :=
    (integral_preserving (shift_preserving hμ) hF.1).trans hmean
  have hpos := PlaneCutPositivity.proof n hn β hβ μ hμ
  have hcs := cut_cauchySchwarz shiftOne (fun _ => halfLocal_shift)
    (fun _ _ => bond_symm hβ hμ) (fun H hH => (hpos H hH).2) hF hG
  rw [(PlaneReflectionTransfer.proof n hn β hβ μ hμ F G hF hG).2.1] at hcs
  change |reflForm μ.1 G G| ≤ _ at hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hpos F hF).2, Real.sq_sqrt (hpos G hG).2] at hsq
  have hmul := mul_le_mul (upperBound_diagonal hβ hμ hb hF hmean)
    (upperBound_diagonal hβ hμ hb hG hGmean) (hpos G hG).2
    (mul_nonneg hb₀ (hpos F hF).1)
  change reflForm μ.1 G G ≤ _
  rcases (hpos G hG).1.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (sq_nonneg b) (hpos F hF).1
  · apply le_of_mul_le_mul_right _ hp
    calc
      reflForm μ.1 G G * reflForm μ.1 G G ≤ _ := by rw [← pow_two]; exact hsq
      _ ≤ _ := hmul
      _ = _ := by ring

/-- Nonnegative integer shifts preserve half-plane support. -/
theorem halfLocal_iterate {F : Ω n → ℝ} (hF : IsHalfLocal F) (k : ℕ) :
    IsHalfLocal (F ∘ shiftOne^[k]) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ]
    exact halfLocal_shift ih

/-- Move the first `k` shifts to the left slot of the reflection form. -/
theorem reflForm_split {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) (k l : ℕ) :
    reflForm μ.1 F (G ∘ shiftOne^[k + l]) =
      reflForm μ.1 (F ∘ shiftOne^[k]) (G ∘ shiftOne^[l]) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add]
    calc
      _ = reflForm μ.1 F ((G ∘ shiftOne^[k + l]) ∘ shiftOne) := by
        rw [Function.iterate_succ, Function.comp_assoc]
      _ = reflForm μ.1 (F ∘ shiftOne) (G ∘ shiftOne^[k + l]) :=
        (PlaneReflectionTransfer.proof n hn β hβ μ hμ _ _ hF
          (halfLocal_iterate hG (k + l))).2.1
      _ = _ := by
        simpa only [Function.iterate_succ', Function.comp_assoc] using ih (halfLocal_shift hF)

private theorem iterate_norm_bound {hn : 0 < n} {β b : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ) (hb₀ : 0 ≤ b)
    (hb : b ∈ upperBounds (transferRatios μ.1 (fun _ => True)))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ.1) = 0) (k : ℕ) :
    reflForm μ.1 (F ∘ shiftOne^[k]) (F ∘ shiftOne^[k]) ≤ b ^ (k + k) * reflForm μ.1 F F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmean' : (∫ q, (F ∘ shiftOne^[k]) q ∂μ.1) = 0 :=
      (integral_preserving ((shift_preserving hμ).iterate k) hF.1).trans hmean
    rw [Function.iterate_succ, ← Function.comp_assoc]
    calc
      _ ≤ b ^ 2 * reflForm μ.1 (F ∘ shiftOne^[k]) (F ∘ shiftOne^[k]) :=
        shift_norm_bound hβ hμ hb₀ hb (halfLocal_iterate hF k) hmean'
      _ ≤ b ^ 2 * (b ^ (k + k) * reflForm μ.1 F F) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg b)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 2 + (k + k) = k + 1 + (k + 1) by omega]

private theorem centered_moment_bound {hn : 0 < n} {β b : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ) (hb₀ : 0 ≤ b)
    (hb : b ∈ upperBounds (transferRatios μ.1 (fun _ => True)))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hmean : (∫ q, F q ∂μ.1) = 0) (t : ℕ) :
    reflForm μ.1 F (F ∘ shiftOne^[t]) ≤ b ^ t * reflForm μ.1 F F := by
  let k := t / 2
  have ht : t = k + k ∨ t = k + k + 1 := by dsimp [k]; omega
  have hnorm := iterate_norm_bound hβ hμ hb₀ hb hF hmean k
  rcases ht with ht | ht
  · rw [ht, reflForm_split hβ hμ hF hF]
    exact hnorm
  · rw [ht, Nat.add_assoc, reflForm_split hβ hμ hF hF, Function.iterate_succ,
      ← Function.comp_assoc]
    have hmean' : (∫ q, (F ∘ shiftOne^[k]) q ∂μ.1) = 0 :=
      (integral_preserving ((shift_preserving hμ).iterate k) hF.1).trans hmean
    calc
      _ ≤ b * reflForm μ.1 (F ∘ shiftOne^[k]) (F ∘ shiftOne^[k]) :=
        upperBound_diagonal hβ hμ hb (halfLocal_iterate hF k) hmean'
      _ ≤ b * (b ^ (k + k) * reflForm μ.1 F F) := mul_le_mul_of_nonneg_left hnorm hb₀
      _ = _ := by rw [← mul_assoc, ← pow_succ', ← Nat.add_assoc]

private def spinCoordinate (i : Fin n) (q : Ω n) : ℝ := (q (0, 0) : Amb n) i

private theorem halfLocal_spinCoordinate (i : Fin n) : IsHalfLocal (spinCoordinate i) := by
  have hc : Continuous (spinCoordinate i) :=
    (EuclideanSpace.proj i).continuous.comp
      (continuous_subtype_val.comp (continuous_apply (0, 0)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable, ⟨C, fun q => hC q (Set.mem_univ q)⟩, {(0, 0)}, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact le_rfl
  · intro q r h
    unfold spinCoordinate
    rw [h (0, 0) (by simp)]

private theorem spinCoordinate_mean_zero {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hμ : IsDyadicPlaneLimit hn β μ) (i : Fin n) : (∫ q, spinCoordinate i q ∂μ.1) = 0 := by
  let g : Amb n ≃ₗᵢ[ℝ] Amb n := LinearIsometryEquiv.neg ℝ
  have hpres := DyadicPlaneSpinSymmetry.proof n hn β μ hμ g
  have hi := integral_preserving hpres (halfLocal_spinCoordinate i).1
  have hneg (q : Ω n) : spinCoordinate i (rotConfig g q) = -spinCoordinate i q := by
    simp [g, spinCoordinate, rotConfig, rotSpin]
  simp only [hneg, integral_neg] at hi
  linarith

/-- Evaluation after `k` shifts translates the site by `k` rows. -/
theorem iterate_site (k : ℕ) (q : Ω n) (x : Site 0 0) :
    shiftOne^[k] q x = q (x.1 + k, x.2) := by
  induction k generalizing x with
  | zero =>
    rcases x with ⟨a, b⟩
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [shiftOne, ih, Nat.cast_succ]
    congr 2
    ac_rfl

private theorem axial_eq_sum (μ : ProbabilityMeasure (Ω n)) (k : ℕ) :
    axialCorr μ.1 k =
      ∑ i : Fin n, reflForm μ.1 (spinCoordinate i) (spinCoordinate i ∘ shiftOne^[k]) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  unfold axialCorr
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have heq (q : Ω n) (i : Fin n) :
      (q (0, 0) : Amb n) i * (q ((k : ZMod 0), 0) : Amb n) i =
        spinCoordinate i (reflect q) * (spinCoordinate i ∘ shiftOne^[k]) q := by
    simp [spinCoordinate, reflect, iterate_site]
  change (∫ q, ∑ i : Fin n, (q ((k : ZMod 0), 0) : Amb n) i *
    (q (0, 0) : Amb n) i ∂μ.1) = _
  calc
    _ = ∫ q, ∑ i : Fin n, spinCoordinate i (reflect q) *
        (spinCoordinate i ∘ shiftOne^[k]) q ∂μ.1 := by
      apply integral_congr_ae
      filter_upwards with q
      exact Finset.sum_congr rfl (fun i _ => (mul_comm _ _).trans (heq q i))
    _ = _ := integral_finsetSum _ fun i _ =>
      integrable_pair (halfLocal_spinCoordinate i)
        (halfLocal_iterate (halfLocal_spinCoordinate i) k)

end ReflectionRayleigh

open ReflectionRayleigh

theorem PlaneSpinRayleighLower.proof : PlaneSpinRayleighLower.Stmt := by
  intro n hn β hβ μ hμ ρ _ hρ b hb
  obtain ⟨hzero, _, hnonneg, _⟩ := PlaneSpinMoments.proof n hn β hβ μ hμ
  have hsum (t : ℕ) (c : ℝ)
      (ht : ∀ i : Fin n, reflForm μ.1 (spinCoordinate i) (spinCoordinate i ∘ shiftOne^[t]) ≤
        c * reflForm μ.1 (spinCoordinate i) (spinCoordinate i)) : axialCorr μ.1 t ≤ c := by
    rw [axial_eq_sum]
    calc
      _ ≤ ∑ i : Fin n, c * reflForm μ.1 (spinCoordinate i) (spinCoordinate i) :=
        Finset.sum_le_sum fun i _ => ht i
      _ = c := by
        rw [← Finset.mul_sum, ← show axialCorr μ.1 0 =
          ∑ i : Fin n, reflForm μ.1 (spinCoordinate i) (spinCoordinate i) by
            simpa using axial_eq_sum μ 0, hzero, mul_one]
  have hb₀ : 0 ≤ b := (hnonneg 1).trans (hsum 1 b fun i => by
    simpa using upperBound_diagonal hβ.le hμ hb (halfLocal_spinCoordinate i)
      (spinCoordinate_mean_zero hμ i))
  have hp (t : ℕ) : axialCorr μ.1 t ≤ b ^ t :=
    hsum t (b ^ t) fun i => centered_moment_bound hβ.le hμ hb₀ hb
      (halfLocal_spinCoordinate i) (spinCoordinate_mean_zero hμ i) t
  exact le_of_tendsto_of_tendsto' hρ tendsto_const_nhds fun j => by
    calc
      _ ≤ (b ^ (j + 1)) ^ (1 / ((j + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (hnonneg _) (hp _) (by positivity)
      _ = b := root_natPow hb₀ j

end SigmaModel
