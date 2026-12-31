module

public import SigmaModel.Proofs.Bg.Paths.Bessel.Modes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Bounded synthesis for the cutoff Bessel operators

The Schur bound compares the weighted Fourier series of L8245–L8249 with
planar Bessel norms as used in L522 and L8308–L8313.
-/

public section

open MeasureTheory FourierTransform Filter
open scoped ENNReal SchwartzMap

namespace SigmaModel.Bg.Bessel

abbrev Values (n : ℕ) := EuclideanSpace ℂ (Fin n)
noncomputable abbrev PlaneL2 (n : ℕ) := Lp (Values n) 2 (volume : Measure (Amb 2))

/-- Multiply a scalar Schwartz function by a constant vector. -/
noncomputable def vectorMode (f : 𝓢(Amb 2, ℂ)) {n : ℕ} (v : Values n) :
    𝓢(Amb 2, Values n) :=
  f.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)

@[simp] theorem vectorMode_apply (f : 𝓢(Amb 2, ℂ)) {n : ℕ} (v : Values n) (x : Amb 2) :
    vectorMode f v x = f x • v := by rw [vectorMode, SchwartzMap.postcompCLM_apply]; rfl

@[simp] theorem vectorMode_add (f : 𝓢(Amb 2, ℂ)) {n : ℕ} (v w : Values n) :
    vectorMode f (v + w) = vectorMode f v + vectorMode f w := by
  ext x
  simp [smul_add]

@[simp] theorem vectorMode_smul (f : 𝓢(Amb 2, ℂ)) {n : ℕ} (c : ℂ) (v : Values n) :
    vectorMode f (c • v) = c • vectorMode f v := by
  ext x
  simp [smul_comm (f x) c v]

@[simp] theorem vectorMode_zero (f : 𝓢(Amb 2, ℂ)) {n : ℕ} :
    vectorMode f (0 : Values n) = 0 := by
  ext x
  simp

private theorem weighted_sum_sq (I : Finset Mode) (b w : Mode → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    (∑ k ∈ I, w k * b k) ^ 2 ≤ (∑ k ∈ I, w k) * (∑ k ∈ I, w k * b k ^ 2) := by
  have hs (k : Mode) : √(w k) * √(w k) = w k := Real.mul_self_sqrt (hw k)
  simpa only [← mul_assoc, hs, mul_pow, Real.sq_sqrt (hw _)] using
    I.sum_mul_sq_le_sq_mul_sq (fun k => √(w k)) (fun k => √(w k) * b k)

private theorem norm_toLp_sq {n : ℕ} (f : 𝓢(Amb 2, Values n)) :
    ‖f.toLp 2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  let v := f.toLp 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]
  change (((‖f x‖ : ℝ) : ℂ) ^ (2 : ℕ)).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem synthesis_finset_bound {n : ℕ} {L A C : ℝ}
    (hrow : ∀ (I : Finset Mode) x, ∑ k ∈ I, decay (x - frequency L k) ≤ A)
    (K : Mode → 𝓢(Amb 2, ℂ)) (hK : ∀ k x, ‖K k x‖ ≤ C * decay (x - frequency L k))
    (I : Finset Mode) (z : Mode → Values n) :
    ‖(∑ k ∈ I, vectorMode (K k) (z k)).toLp 2‖ ^ 2 ≤
      (C ^ 2 * A * ∫ x, decay x) * ∑ k ∈ I, ‖z k‖ ^ 2 := by
  rw [norm_toLp_sq]
  let w := fun (k : Mode) (x : Amb 2) => decay (x - frequency L k)
  have hw (k : Mode) : Integrable (w k) := integrable_decay.comp_sub_right _
  have hwi (k : Mode) :
      Integrable (fun x => w k x * ‖z k‖ ^ 2) := (hw k).mul_const _
  have hi : Integrable (fun x => C ^ 2 * A * ∑ k ∈ I, w k x * ‖z k‖ ^ 2) :=
    (integrable_finsetSum I fun k _ => hwi k).const_mul _
  calc
    _ ≤ ∫ x, C ^ 2 * A * ∑ k ∈ I, w k x * ‖z k‖ ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
        (Eventually.of_forall fun x => ?_)
      simp only [sum_apply, vectorMode_apply]
      have hp : ‖∑ k ∈ I, K k x • z k‖ ≤ C * ∑ k ∈ I, w k x * ‖z k‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hK k x) (norm_nonneg _)
      calc
        _ ≤ (C * ∑ k ∈ I, w k x * ‖z k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
        _ ≤ C ^ 2 * A * ∑ k ∈ I, w k x * ‖z k‖ ^ 2 := by
          rw [mul_pow, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          refine (weighted_sum_sq I (fun k => ‖z k‖) (fun k => w k x)
            (fun k => decay_nonneg _)).trans ?_
          exact mul_le_mul_of_nonneg_right (hrow I x)
            (Finset.sum_nonneg fun k _ => mul_nonneg (decay_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ fun k _ => hwi k]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const, show (∫ x, w k x) = ∫ x, decay x from
        integral_sub_right_eq_self decay (frequency L k)]
      ring

private theorem synthesis_summable {n : ℕ} {C : ℝ} (hC : 0 < C)
    (K : Mode → 𝓢(Amb 2, ℂ))
    (h : ∀ (I : Finset Mode) (z : Mode → Values n),
      ‖∑ k ∈ I, (vectorMode (K k) (z k)).toLp 2‖ ^ 2 ≤ C * ∑ k ∈ I, ‖z k‖ ^ 2)
    (z : FourierSpace n) :
    Summable fun k => (vectorMode (K k) (z k)).toLp 2 := by
  have hz : Summable fun k => ‖z k‖ ^ 2 := by
    simpa using (memℓp_gen_iff (p := 2) (by simp)).mp (lp.memℓp z)
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨I, hI⟩ := summable_iff_vanishing_norm.mp hz (ε ^ 2 / C) (by positivity)
  refine ⟨I, fun J hJ => ?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  refine (h J z).trans_lt ?_
  rw [mul_comm, ← lt_div_iff₀ hC]
  exact (le_abs_self _).trans_lt (hI J hJ)

theorem synthesis {n : ℕ} (L : ℝ) (hL : 0 < L)
    (K : Mode → 𝓢(Amb 2, ℂ)) {C : ℝ}
    (hK : ∀ k x, ‖K k x‖ ≤ C * decay (x - frequency L k)) :
    ∃ T : FourierSpace n →L[ℂ] PlaneL2 n, ∀ z,
      HasSum (fun k => (vectorMode (K k) (z k)).toLp 2) (T z) := by
  obtain ⟨A, _, hrow⟩ := finite_decay_sum_bound L hL
  let B := max 1 (C ^ 2 * A * ∫ x, decay x)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have h (I : Finset Mode) (z : Mode → Values n) :
      ‖∑ k ∈ I, (vectorMode (K k) (z k)).toLp 2‖ ^ 2 ≤ B * ∑ k ∈ I, ‖z k‖ ^ 2 := by
    change ‖∑ k ∈ I, SchwartzMap.toLpCLM ℂ _ 2 volume (vectorMode (K k) (z k))‖ ^ 2 ≤ _
    rw [← map_sum]
    exact (synthesis_finset_bound hrow K hK I z).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hs := synthesis_summable hB K h
  let T : FourierSpace n →ₗ[ℂ] PlaneL2 n :=
    { toFun := fun z => ∑' k, (vectorMode (K k) (z k)).toLp 2
      map_add' := fun z w => by
        simpa only [lp.coeFn_add, Pi.add_apply, vectorMode_add, ← SchwartzMap.toLpCLM_apply
          (𝕜 := ℂ), map_add] using (hs z).tsum_add (hs w)
      map_smul' := fun c z => by
        simpa only [lp.coeFn_smul, Pi.smul_apply, vectorMode_smul, ← SchwartzMap.toLpCLM_apply
          (𝕜 := ℂ), map_smul, RingHom.id_apply, ContinuousLinearMap.lsmul_apply] using
          ((ContinuousLinearMap.lsmul ℂ ℂ c).map_tsum (hs z)).symm }
  refine ⟨T.mkContinuous (√B) fun z => ?_, fun z => (hs z).hasSum⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hB.le]
  refine le_of_tendsto' (((hs z).hasSum.norm).pow 2) fun I => ?_
  refine (h I z).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  have hz : HasSum (fun k => ‖z k‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by simp) z
  rw [← hz.tsum_eq]
  exact hz.summable.sum_le_tsum I fun _ _ => sq_nonneg _

theorem synthesis_single {n : ℕ} (K : Mode → 𝓢(Amb 2, ℂ))
    (T : FourierSpace n →L[ℂ] PlaneL2 n)
    (hT : ∀ z, HasSum (fun k => (vectorMode (K k) (z k)).toLp 2) (T z))
    (k : Mode) (v : Values n) :
    T (lp.single 2 k v) = (vectorMode (K k) v).toLp 2 := by
  classical
  have h := hT (lp.single 2 k v)
  rw [← h.tsum_eq, tsum_eq_single k]
  · simp
  · intro j hj
    simp only [lp.coeFn_single, Pi.single_eq_of_ne hj, vectorMode_zero,
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero]

end SigmaModel.Bg.Bessel
