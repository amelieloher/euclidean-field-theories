module

public import SigmaModel.Statements.Spin.Harmonic
import SigmaModel.Proofs.Spin.Linear.Row
import SigmaModel.Proofs.Spin.Linear.Selected
import SigmaModel.Proofs.Spin.Linear.Window

/-!
# SpinLinear.Stmt

Derivative localization and the chord of the restored row mean, L3389–L3393.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel

open SpinLinearBounds

noncomputable section

private def meanMap {I : Type} [Fintype I] {n : ℕ} (p : I → ℝ) :
    (I → Amb n) →L[ℝ] Amb n :=
  ∑ i, p i • ContinuousLinearMap.proj i

private theorem meanMap_apply {I : Type} [Fintype I] {n : ℕ} (p : I → ℝ) (q : I → Amb n) :
    meanMap p q = ∑ i, p i • q i := by
  simp only [meanMap, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply]

end

private theorem meanMap_single {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (p : I → ℝ) (i : I) (v : Amb n) : meanMap p (Pi.single i v) = p i • v := by
  rw [meanMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem spinLinear_deriv_le {I : Type} [Fintype I] [DecidableEq I] {n l : ℕ}
    (hn : 2 ≤ n) (p : I → ℝ) (q : Config I n) {K : ℝ}
    (hb : ‖meanMap p (Bg.ambientConfig q)‖ ≤ 1 + 2 * K)
    {L : ℝ} (hL : 0 ≤ L)
    (hderiv : ∀ v : Amb n, ‖v‖ ≤ 1 + 2 * K → ‖fderiv ℝ (selectedHarmonic l) v‖ ≤ L)
    (y : I) :
    spinSiteDeriv (spinLinear l p) q y ≤ ENNReal.ofReal (L * |p y|) := by
  have hsm := (selected_smooth l hn).differentiable one_ne_zero
  have hd : fderiv ℝ (spinLinear l p) (Bg.ambientConfig q) =
      (fderiv ℝ (selectedHarmonic l) (meanMap p (Bg.ambientConfig q))).comp (meanMap p) := by
    have he : spinLinear (n := n) l p = selectedHarmonic l ∘ meanMap p := by
      funext z
      simp only [Function.comp_apply, meanMap_apply, selectedHarmonic, spinLinear]
    rw [he]
    exact ((hsm (meanMap p (Bg.ambientConfig q))).hasFDerivAt.comp
      (Bg.ambientConfig q) (meanMap p).hasFDerivAt).fderiv
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  rw [hd, ContinuousLinearMap.comp_apply, meanMap_single]
  calc
    _ ≤ ‖fderiv ℝ (selectedHarmonic l) (meanMap p (Bg.ambientConfig q))‖ *
         ‖p y • v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * |p y| := by
      apply mul_le_mul (hderiv _ hb) _ (norm_nonneg _) hL
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv

private theorem restored_mean_chord {o : Lattice} {r n : ℕ} (o' : spinWindow o r)
    (ho : o'.1 = o) {a b B : ℝ} {p : Lattice → ℝ} (ha : 0 < a)
    (hp : StarLe a o'.1 p B) (hm : HasSum p 1)
    (q : Config (spinWindow o r) n) (hq : spinGood b 3 q) :
    ‖(∑ y, spinSharp o' r p y • (q y : Amb n)) - q o'‖ ≤
      6 * B * spinNoise b * Real.log b ^ 2 := by
  have he :
      (∑ y, spinSharp o' r p y • ((q y : Amb n) - q o')) =
        (∑ y, spinSharp o' r p y • (q y : Amb n)) - q o' := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sharp_mass o' r hm, one_smul]
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y, (6 * spinNoise b * Real.log b ^ 2) *
          (|spinSharp o' r p y| * euclNorm (y.1 - o'.1)) := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_eq_abs]
      rw [ho]
      exact (mul_le_mul_of_nonneg_left (chord_from_centre o' ho q hq y) (abs_nonneg _)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sharp_moment (r := (r : ℝ)) o' ha hp) (by
        unfold spinNoise
        positivity)).trans_eq (by ring)

theorem SpinLinear.proof : SpinLinear.Stmt := by
  intro n l hn _ a B ha hB
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨K, hK, hD⟩ := selected_deriv_bound (n := n) l hn₂ (1 + 2 * B)
  let C := max (K * (1 + 2 * B)) (6 * B)
  have hC : 0 < C := (by positivity : 0 < 6 * B).trans_le (le_max_right _ _)
  refine ⟨a, C, 2, ha, hC, by norm_num, ?_⟩
  intro b _ o p hp hm r S o' ho p' G q
  have hp₀ : StarLe a o'.1 p B := ho ▸ hp
  have habs : ∑ y : S, |p' y| ≤ 1 + 2 * B := sharp_abs (r := r) o' ha hp₀ hm
  have hmean : ‖meanMap p' (Bg.ambientConfig q)‖ ≤ 1 + 2 * B := by
    rw [meanMap_apply]
    refine (norm_sum_le _ _).trans ?_
    simpa [norm_smul, Real.norm_eq_abs, Bg.ambientConfig] using habs
  constructor
  · intro y
    refine (spinLinear_deriv_le hn₂ p' q hmean hK.le hD y).trans ?_
    apply ENNReal.ofReal_le_ofReal
    by_cases hyo : y = o'
    · subst y
      have h0 : euclNorm (o'.1 - o) = 0 := by simp [ho, euclNorm]
      rw [h0, mul_zero, Real.exp_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun z _ => abs_nonneg (p' z)) (Finset.mem_univ o')).trans habs)
        hK.le).trans (le_max_left _ _)
    · have hpoint := sharp_pointwise (r := r) o' hp₀ hB y hyo
      rw [ho] at hpoint
      calc
        _ ≤ K * (B * Real.exp (-a * euclNorm (y.1 - o))) :=
          mul_le_mul_of_nonneg_left hpoint hK.le
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_left (by linarith) hK.le).trans (le_max_left _ _)
  · intro hq
    refine (restored_mean_chord o' ho ha hp₀ hm q hq).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold spinNoise; positivity))
      (sq_nonneg _)

end SigmaModel
