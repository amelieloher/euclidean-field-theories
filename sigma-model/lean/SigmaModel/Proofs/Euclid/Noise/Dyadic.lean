module

public import SigmaModel.Proofs.Euclid.Noise.GaussianProduct
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Consistent Gaussian dyadic increments
P2:L2570. Split each old increment into its two halves using a fresh Gaussian bridge.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix NNReal ENNReal ProbabilityTheory

namespace SigmaModel.EuclidNoiseProof

noncomputable section

private abbrev Source := (ℕ × ℕ) → ℝ

private def variance (b : ℝ) (n : ℕ) : ℝ := 2 / (b * (2 : ℝ)^n)

private def sourceLaw (b : ℝ) : Measure Source :=
  Measure.infinitePi fun p : ℕ × ℕ => gaussianReal 0 (variance b (p.1 - 1)).toNNReal

private instance (b : ℝ) : IsProbabilityMeasure (sourceLaw b) := by
  unfold sourceLaw
  infer_instance

private theorem variance_nonneg (b : ℝ) (hb : 0 < b) (n : ℕ) : 0 ≤ variance b n := by
  unfold variance
  positivity

private theorem source_hasLaw (b : ℝ) (p : ℕ × ℕ) :
    HasLaw (fun z : Source => z p) (gaussianReal 0 (variance b (p.1-1)).toNNReal)
      (sourceLaw b) :=
  ⟨(measurable_pi_apply p).aemeasurable, Measure.infinitePi_map_eval _ p⟩

private theorem source_indep (b : ℝ) :
    iIndepFun (fun p (z : Source) => z p) (sourceLaw b) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

private theorem source_gaussian (b : ℝ) :
    IsGaussianProcess (fun p (z : Source) => z p) (sourceLaw b) := by
  constructor
  intro I
  exact ((source_indep b).restrict I).hasGaussianLaw (fun p =>
    (source_hasLaw b p).hasGaussianLaw)

private def sign (k : ℕ) : ℝ := if k % 2 = 0 then 1 else -1

private def inc : ℕ → ℕ → Source → ℝ
  | 0, k, z => z (0,k)
  | n+1, k, z => (inc n (k/2) z + sign k * z (n+1,k/2)) / 2

private theorem inc_measurable (n k : ℕ) : Measurable (inc n k) := by
  induction n generalizing k with
  | zero => exact measurable_pi_apply _
  | succ n ih =>
    simp only [inc]
    exact ((ih _).add (measurable_const.mul (measurable_pi_apply _))).div_const _

private theorem inc_congr (n k : ℕ) (z w : Source)
    (h : ∀ p : ℕ × ℕ, p.1 ≤ n → p.2 ≤ k → z p = w p) :
    inc n k z = inc n k w := by
  induction n generalizing k with
  | zero => exact h _ (by simp) (by simp)
  | succ n ih =>
    simp only [inc]
    rw [ih (k/2) (fun p hp hq => h p (by omega) (by omega)), h _ (by simp) (by omega)]

private theorem inc_add (n k : ℕ) (z w : Source) :
    inc n k (z+w) = inc n k z + inc n k w := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [inc, ih, Pi.add_apply]
    ring

private theorem inc_smul (n k : ℕ) (a : ℝ) (z : Source) :
    inc n k (a • z) = a * inc n k z := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [inc, ih, Pi.smul_apply, smul_eq_mul]
    ring

private def supportBox (n k : ℕ) : Finset (ℕ × ℕ) :=
  (range (n+1)) ×ˢ (range (k+1))

private def pad (S : Finset (ℕ × ℕ)) (x : S → ℝ) : Source :=
  fun p => if h : p ∈ S then x ⟨p,h⟩ else 0

private theorem pad_agrees (n k : ℕ) (z : Source) :
    inc n k (pad (supportBox n k) ((supportBox n k).restrict z)) = inc n k z := by
  apply inc_congr
  intro p hp hq
  have h : p ∈ supportBox n k := by simp [supportBox, hp, hq]
  simp [pad, h]

private theorem pad_add (S : Finset (ℕ × ℕ)) (x y : S → ℝ) :
    pad S (x+y) = pad S x + pad S y := by
  funext p
  by_cases h : p ∈ S <;> simp [pad,h]

private theorem pad_smul (S : Finset (ℕ × ℕ)) (a : ℝ) (x : S → ℝ) :
    pad S (a • x) = a • pad S x := by
  funext p
  by_cases h : p ∈ S <;> simp [pad,h]

private def incLinear (n k : ℕ) : (supportBox n k → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => inc n k (pad (supportBox n k) x)
      map_add' := fun x y => by rw [pad_add, inc_add]
      map_smul' := fun a x => by rw [pad_smul, inc_smul, smul_eq_mul]; rfl }

private theorem inc_gaussian (b : ℝ) :
    IsGaussianProcess (fun p : ℕ × ℕ => inc p.1 p.2) (sourceLaw b) :=
  (source_gaussian b).of_isGaussianProcess fun p =>
    ⟨supportBox p.1 p.2, incLinear p.1 p.2, fun z => (pad_agrees p.1 p.2 z).symm⟩

private theorem source_cov (b : ℝ) (hb : 0 < b) (p q : ℕ × ℕ) :
    cov[fun z : Source => z p, fun z : Source => z q; sourceLaw b] =
      if p = q then variance b (p.1-1) else 0 := by
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl, covariance_self (source_hasLaw b p).aemeasurable,
      (source_hasLaw b p).variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg b hb _)]
  · rw [ite_eq_right h]
    exact ((source_indep b).indepFun h).covariance_eq_zero
      (source_hasLaw b p).hasGaussianLaw.memLp_two (source_hasLaw b q).hasGaussianLaw.memLp_two

private theorem inc_cross_cov (b : ℝ) (n k : ℕ) (p : ℕ × ℕ) (hp : n < p.1) :
    cov[inc n k, fun z : Source => z p; sourceLaw b] = 0 := by
  have hd : Disjoint (supportBox n k) {p} := by
    rw [Finset.disjoint_singleton_right]
    simp [supportBox]
    omega
  have hi := (source_indep b).indepFun_finset (supportBox n k) {p} hd
    (fun q => measurable_pi_apply q)
  have h := hi.comp (incLinear n k).continuous.measurable
    (measurable_pi_apply (⟨p, by simp⟩ : ({p} : Finset (ℕ × ℕ))))
  have h' : IndepFun (inc n k) (fun z : Source => z p) (sourceLaw b) := by
    convert h using 1
    · funext z
      exact (pad_agrees n k z).symm
    · rfl
  exact h'.covariance_eq_zero ((inc_gaussian b).hasGaussianLaw_eval (n,k)).memLp_two
    (source_hasLaw b p).hasGaussianLaw.memLp_two

private theorem inc_memLp (b : ℝ) (n k : ℕ) :
    MemLp (inc n k) 2 (sourceLaw b) :=
  ((inc_gaussian b).hasGaussianLaw_eval (n,k)).memLp_two

private theorem source_mean (b : ℝ) (p : ℕ × ℕ) :
    ∫ z, z p ∂sourceLaw b = 0 := by
  rw [(source_hasLaw b p).integral_eq, integral_id_gaussianReal]

private theorem inc_mean (b : ℝ) (n k : ℕ) :
    ∫ z, inc n k z ∂sourceLaw b = 0 := by
  induction n generalizing k with
  | zero => exact source_mean b _
  | succ n ih =>
    simp only [inc, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    rw [integral_const_mul, integral_add, ih, integral_const_mul, source_mean]
    · ring
    · exact (inc_memLp b n _).integrable (by norm_num)
    · exact (source_hasLaw b (n+1,k/2)).hasGaussianLaw.integrable.const_mul _

private theorem variance_succ (b : ℝ) (n : ℕ) :
    variance b (n+1) = variance b n / 2 := by
  unfold variance
  rw [pow_succ]
  ring

private theorem sign_mul_same (k : ℕ) : sign k * sign k = 1 := by
  unfold sign
  split <;> norm_num

private theorem sign_mul_diff {k l : ℕ} (h : k / 2 = l / 2) (hne : k ≠ l) :
    sign k * sign l = -1 := by
  unfold sign
  split <;> split <;> norm_num <;> omega

private theorem inc_cov (b : ℝ) (hb : 0 < b) (n k l : ℕ) :
    cov[inc n k, inc n l; sourceLaw b] = if k = l then variance b n else 0 := by
  induction n generalizing k l with
  | zero =>
    simpa [inc] using source_cov b hb (0,k) (0,l)
  | succ n ih =>
    let X := inc n (k/2)
    let Y := inc n (l/2)
    let U := fun z : Source => z (n+1,k/2)
    let V := fun z : Source => z (n+1,l/2)
    have hX : MemLp X 2 (sourceLaw b) := inc_memLp b n _
    have hY : MemLp Y 2 (sourceLaw b) := inc_memLp b n _
    have hU : MemLp U 2 (sourceLaw b) := (source_hasLaw b _).hasGaussianLaw.memLp_two
    have hV : MemLp V 2 (sourceLaw b) := (source_hasLaw b _).hasGaussianLaw.memLp_two
    have hXV : cov[X,V; sourceLaw b] = 0 := inc_cross_cov b n _ _ (by simp)
    have hUY : cov[U,Y; sourceLaw b] = 0 := by
      rw [covariance_comm]
      exact inc_cross_cov b n _ _ (by simp)
    change cov[fun z => (X z + sign k * U z) / 2,
      fun z => (Y z + sign l * V z) / 2; sourceLaw b] = _
    rw [covariance_fun_div_left, covariance_fun_div_right]
    change cov[X + sign k • U, Y + sign l • V; sourceLaw b] / 2 / 2 = _
    rw [covariance_add_left hX (hU.const_smul _) (hY.add (hV.const_smul _)),
      covariance_add_right hX hY (hV.const_smul _),
      covariance_add_right (hU.const_smul _) hY (hV.const_smul _)]
    simp only [covariance_smul_left, covariance_smul_right, hXV, hUY, mul_zero, add_zero,
      zero_add]
    have hXY := ih (k/2) (l/2)
    have hUV := source_cov b hb (n+1,k/2) (n+1,l/2)
    change cov[X,Y; sourceLaw b] = _ at hXY
    change cov[U,V; sourceLaw b] = _ at hUV
    rw [hXY,hUV, variance_succ]
    simp only [Prod.mk.injEq, true_and, Nat.add_sub_cancel]
    by_cases h : k = l
    · subst l
      simp only [ite_true]
      rw [← mul_assoc, sign_mul_same]
      ring
    · by_cases he : k/2 = l/2
      · simp only [he, ite_true, ite_eq_right h]
        rw [← mul_assoc, sign_mul_diff he.symm (Ne.symm h)]
        ring
      · simp [he,h]

private theorem inc_law (b : ℝ) (hb : 0 < b) (n m : ℕ) :
    (sourceLaw b).map (fun z (k : Fin m) => inc n k.val z) =
      Bg.gaussianCoords 0 (variance b n • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hG : HasGaussianLaw (fun z (k : Fin m) => inc n k.val z) (sourceLaw b) := by
    let f : Fin m → ℕ × ℕ := fun k => (n,k.val)
    have h := (inc_gaussian b).hasGaussianLaw (univ.image f)
    exact h.map (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
      (⟨f k, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩ : univ.image f))
  have hi := hG.iIndepFun_of_covariance_eq_zero fun i j hij => by
    rw [inc_cov b hb]
    exact ite_eq_right (fun h => hij (Fin.ext h))
  have hlaw := hi.map_fun_eq_pi_map (fun k : Fin m => (inc_measurable n k.val).aemeasurable)
  refine hlaw.trans ?_
  rw [Matrix.smul_one_eq_diagonal, gaussianCoords_diagonal _ (fun _ => variance_nonneg b hb n)]
  congr 1
  funext k
  rw [(hG.eval k).map_eq_gaussianReal, inc_mean, ← covariance_self
    (inc_measurable n k.val).aemeasurable, inc_cov b hb, ite_eq_left rfl]

private def grid (z : Source) (n k : ℕ) : ℝ := ∑ j ∈ range k, inc n j z

private theorem grid_measurable : Measurable grid := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_pi_iff.mpr
  intro k
  unfold grid
  exact Finset.measurable_sum _ (fun j _ => inc_measurable n j)

private theorem inc_split (z : Source) (n k : ℕ) :
    inc (n+1) (2*k) z + inc (n+1) (2*k+1) z = inc n k z := by
  simp only [inc, sign]
  have h₁ : 2*k/2 = k := by omega
  have h₂ : (2*k+1)/2 = k := by omega
  have h₃ : 2*k%2 = 0 := by omega
  have h₄ : (2*k+1)%2 ≠ 0 := by omega
  rw [h₁,h₂,ite_eq_left h₃,ite_eq_right h₄]
  ring

private theorem grid_consistent (z : Source) (n k : ℕ) :
    grid z (n+1) (2*k) = grid z n k := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    have h : 2*(k+1) = 2*k+1+1 := by omega
    rw [h, grid, sum_range_succ, sum_range_succ, ← grid, ih]
    rw [add_assoc, inc_split]
    simp only [grid, sum_range_succ]

end

end SigmaModel.EuclidNoiseProof

namespace SigmaModel

open EuclidNoiseProof in
theorem EuclidDyadicNoise.proof : EuclidDyadicNoise.Stmt := by
  intro b hb
  let ν := (sourceLaw b).map grid
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff grid_measurable.aemeasurable).2 inferInstance
  refine ⟨ν, hν, ?_, ?_⟩
  · apply (ae_map_iff grid_measurable.aemeasurable ?_).2
    · exact Filter.Eventually.of_forall fun z n k => ⟨by simp [grid], grid_consistent z n k⟩
    · rw [show {z : ℕ → ℕ → ℝ | ∀ n k, z n 0 = 0 ∧ z (n+1) (2*k) = z n k} =
          ⋂ n : ℕ, ⋂ k : ℕ, {z | z n 0 = 0} ∩ {z | z (n+1) (2*k) = z n k} by
          ext z; simp]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
        (measurableSet_eq_fun (by fun_prop) measurable_const).inter
          (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  · intro n m
    have hm : Measurable (fun (z : ℕ → ℕ → ℝ) (k : Fin m) => z n (k.val+1) - z n k.val) :=
      by fun_prop
    rw [Measure.map_map hm grid_measurable]
    have he : (fun (z : ℕ → ℕ → ℝ) (k : Fin m) => z n (k.val+1) - z n k.val) ∘ grid =
        fun z k => inc n k.val z := by
      funext z k
      simp [grid, sum_range_succ]
    rw [he, inc_law b hb]
    rfl

end SigmaModel

