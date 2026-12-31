module

public import Phi44.Defs.S8b.Waves
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Phi44.Proofs.S1314.Source.Hessian
import Phi44.Proofs.S1314.Source.WeightedMoment
import Phi44.Proofs.S8b.Zstep.Remainder

/-! The squared moment of the change in a gradient entry along the
random shifted field path, paper lines 4613–4617. -/

open MeasureTheory

namespace Phi44.Proofs.Source

variable {N : ℕ} [NeZero N] {H : TorusField N → ℂ}

private noncomputable def decay (r : ℝ) (x y : TorusSite N) : ℝ :=
  Real.exp (-r * torusDist x y)

private theorem decay_sum {r : ℝ} (hr : 0 < r) (y : TorusSite N) :
    ∑ x, decay r x y ≤ (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4 := by
  have hs (x : TorusSite N) : torusDist x y = torusDist y x := by
    unfold torusDist
    simp only [cdist, min_comm]
  simpa only [decay, hs] using zstep_sum_exp_dist_le hr y

omit [NeZero N] in
private theorem abs_segment (φ δ : TorusField N) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (u : TorusSite N) :
    |(s • (φ + t • δ)) u| ≤ |φ u| + |δ u| := by
  change |s * (φ u + t * δ u)| ≤ _
  rw [abs_mul, abs_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ((abs_add_le ..).trans ?_)
  rw [abs_mul, abs_of_nonneg ht.1]
  exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht.2) _

/-- A pointwise expansion of the majorant for the difference of the
classical gradients. The four displacement, field-size and exponential
factors are retained for the moment estimate. -/
private theorem gradient_difference_env (hH : ContDiff ℝ 3 H) (ho : ∀ φ, H (-φ) = -H φ)
    {A r : ℝ} (hA : 0 ≤ A)
    (hThird : ∀ φ xs, ‖derivEntryC 3 H φ xs‖ ≤ A * envGrowth r 1 xs φ)
    (φ δ : TorusField N) (x : TorusSite N) :
    ‖partialAt H x (φ + δ) - partialAt H x φ‖ ≤
      A * ∑ y, ∑ z, ∑ v, ∑ u, (decay r v x * decay r v y * decay r v z * decay r v u) *
        (|δ y| * (|φ z| + |δ z|) * Real.exp (|φ u|) * Real.exp (|δ u|)) := by
  let B (y z : TorusSite N) := A * ∑ v, ∑ u,
    (decay r v x * decay r v y * decay r v z * decay r v u) *
      (Real.exp (|φ u|) * Real.exp (|δ u|))
  have hB (y : TorusSite N) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖derivEntryC 2 H (φ + t • δ) ![y, x]‖ ≤
        ∑ z, (|φ z| + |δ z|) * B y z := by
    refine odd_hessian_on_segment hH ho φ δ x y (B y) (fun u hu s hs z => ?_) t ht
    refine (hThird _ _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have hxyz : Fin.cons z ![y, x] = ![z, y, x] := by
      funext i
      fin_cases i <;> rfl
    simp only [envGrowth, hxyz, Pi.one_apply, one_mul, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Finset.mul_sum]
    have hTail : Matrix.vecHead (Matrix.vecTail ![y, x]) = x := rfl
    rw [hTail]
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    have hh := Real.exp_le_exp.mpr (add_le_add_left (abs_segment φ δ hs hu w) (-r * torusDist v w))
    have hh' := mul_le_mul_of_nonneg_left hh
      (Real.exp_nonneg (-r * (torusDist v z + torusDist v y + torusDist v x)))
    simpa only [decay, mul_add, Real.exp_add, mul_assoc, mul_comm, mul_left_comm] using hh'
  refine (gradient_difference_of_hessian (hH.of_le (by norm_num)) φ δ x _ (fun t ht y => hB y t ht)).trans_eq ?_
  simp only [B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The expected squared change in a gradient entry is quadratic in the
displacement scale. The moment inputs allow arbitrary dependence between
the level field and the displacement. -/
public theorem gradient_difference_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hH : ContDiff ℝ 3 H) (ho : ∀ φ, H (-φ) = -H φ)
    {A r σ B : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hThird : ∀ φ xs, ‖derivEntryC 3 H φ xs‖ ≤ A * envGrowth r 1 xs φ)
    (φ δ : Ω → TorusField N) (hφ : Measurable φ) (hδ : Measurable δ)
    (hδ8 : ∀ y, Integrable (fun ω => (|δ ω y| / σ) ^ 8) μ ∧
      (∫ ω, (|δ ω y| / σ) ^ 8 ∂μ) ≤ B)
    (hφδ8 : ∀ z, Integrable (fun ω => (|φ ω z| + |δ ω z|) ^ 8) μ ∧
      (∫ ω, (|φ ω z| + |δ ω z|) ^ 8 ∂μ) ≤ B)
    (hEφ : ∀ u, Integrable (fun ω => Real.exp (|φ ω u|) ^ 8) μ ∧
      (∫ ω, Real.exp (|φ ω u|) ^ 8 ∂μ) ≤ B)
    (hEδ : ∀ u, Integrable (fun ω => Real.exp (|δ ω u|) ^ 8) μ ∧
      (∫ ω, Real.exp (|δ ω u|) ^ 8 ∂μ) ≤ B)
    (x : TorusSite N) :
    let F ω := ‖partialAt H x (φ ω + δ ω) - partialAt H x (φ ω)‖ ^ 2
    Integrable F μ ∧ ∫ ω, F ω ∂μ ≤
      (A * σ) ^ 2 * B * ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 8 := by
  intro F
  let I := TorusSite N × TorusSite N × TorusSite N × TorusSite N
  let w (a : I) := decay r a.2.2.1 x * decay r a.2.2.1 a.1 *
    decay r a.2.2.1 a.2.1 * decay r a.2.2.1 a.2.2.2
  let z (a : I) (ω : Ω) := (|δ ω a.1| / σ) * (|φ ω a.2.1| + |δ ω a.2.1|) *
    Real.exp (|φ ω a.2.2.2|) * Real.exp (|δ ω a.2.2.2|)
  let K := (2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4
  have hw (a : I) : 0 ≤ w a := by unfold w decay; positivity
  have hz (a : I) : Measurable (z a) := by unfold z; fun_prop
  have hZ (a : I) : Integrable (fun t => z a t ^ 2) μ ∧ (∫ t, z a t ^ 2 ∂μ) ≤ B := by
    obtain ⟨hI, hg⟩ := product_four_sq_integral (hδ8 a.1).1 (hφδ8 a.2.1).1
      (hEφ a.2.2.2).1 (hEδ a.2.2.2).1 ((hz a).pow_const _).aestronglyMeasurable
    exact ⟨hI, hg.trans (by linarith only [(hδ8 a.1).2, (hφδ8 a.2.1).2, (hEφ a.2.2.2).2, (hEδ a.2.2.2).2])⟩
  have hwSum : ∑ a, w a ≤ K ^ 4 := by
    simp only [I, Fintype.sum_prod_type, w]
    have hOrder :
        (∑ y : TorusSite N, ∑ z : TorusSite N, ∑ v : TorusSite N, ∑ u : TorusSite N,
          decay r v x * decay r v y * decay r v z * decay r v u) =
        ∑ v : TorusSite N, ∑ y : TorusSite N, ∑ z : TorusSite N, ∑ u : TorusSite N,
          decay r v x * decay r v y * decay r v z * decay r v u := by
      calc
        _ = ∑ y : TorusSite N, ∑ v : TorusSite N, ∑ z : TorusSite N, ∑ u : TorusSite N,
            decay r v x * decay r v y * decay r v z * decay r v u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hOrder]
    have hFactor (v : TorusSite N) :
        (∑ y : TorusSite N, ∑ z : TorusSite N, ∑ u : TorusSite N,
          decay r v x * decay r v y * decay r v z * decay r v u) =
        decay r v x * ((∑ y, decay r v y) * ((∑ z, decay r v z) * (∑ u, decay r v u))) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    simp only [hFactor]
    have hs (v : TorusSite N) : (∑ u, decay r v u) ≤ K := zstep_sum_exp_dist_le hr v
    have hs₀ (v : TorusSite N) : 0 ≤ ∑ u, decay r v u :=
      Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    calc
      _ ≤ ∑ v, decay r v x * (K * (K * K)) := by
        apply Finset.sum_le_sum
        intro v _
        have hv : 0 ≤ decay r v x := Real.exp_nonneg _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hs v) (mul_le_mul (hs v) (hs v) (hs₀ v) (by positivity))
            (mul_nonneg (hs₀ v) (hs₀ v)) (by positivity)) hv
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (decay_sum hr x) (by positivity)).trans_eq (by ring)
  obtain ⟨hI, hM⟩ := weighted_sum_second_moment Finset.univ w z (fun a _ => hw a)
    (fun a _ => (hz a).aestronglyMeasurable) (fun a _ => (hZ a).1) (fun a _ => (hZ a).2)
  have he (ω : Ω) : F ω ≤ (A * σ) ^ 2 * (∑ a, w a * z a ω) ^ 2 := by
    have hh := gradient_difference_env hH ho hA hThird (φ ω) (δ ω) x
    have hRewrite :
        A * (∑ y, ∑ z', ∑ v, ∑ u, (decay r v x * decay r v y * decay r v z' * decay r v u) *
          (|δ ω y| * (|φ ω z'| + |δ ω z'|) * Real.exp (|φ ω u|) * Real.exp (|δ ω u|))) =
        (A * σ) * ∑ a, w a * z a ω := by
      simp only [I, Fintype.sum_prod_type, w, z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z' _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      field_simp
    rw [hRewrite] at hh
    simpa only [F, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hfcont (i : TorusSite N) : Continuous (partialAt H i) :=
    (hH.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hF : Measurable F := by unfold F; fun_prop
  have hMaj := hI.const_mul ((A * σ) ^ 2)
  have hFI : Integrable F μ := hMaj.mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (show 0 ≤ F ω from sq_nonneg _)]
      exact he ω)
  refine ⟨hFI, (integral_mono hFI hMaj he).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hM.trans ?_) (sq_nonneg _)
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => hw a) hwSum 2
  rw [← pow_mul] at hh
  exact mul_le_mul_of_nonneg_left hh hB

end Phi44.Proofs.Source
