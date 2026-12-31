module

public import SigmaModel.Statements.Bg.Kernels.KernelSymbol
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Kernel symbols and their products

`KernelSymbol` and `CellProductSymbol` supply the kernel calculus used at L975–L993,
L2310–L2332, and L6777–L6804.


-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace SigmaModel.Bg

private theorem latticeWave_periodic (x : Lattice) (i : Fin 2) (p : Fin 2 → ℂ) :
    latticeWave (Function.update p i (p i + (2 * Real.pi : ℝ))) x = latticeWave p x := by
  have he :
      Complex.I * (∑ j, Function.update p i (p i + (2 * Real.pi : ℝ)) j * (x j : ℂ)) =
        Complex.I * (∑ j, p j * (x j : ℂ)) + (x i : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [i.sum_univ_succAbove, i.sum_univ_succAbove]
    simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
    push_cast
    ring
  unfold latticeWave
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem latticeWave_add (p : Fin 2 → ℂ) (x y : Lattice) :
    latticeWave p (x + y) = latticeWave p x * latticeWave p y := by
  unfold latticeWave
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, Int.cast_add, mul_add]

private theorem latticeWave_norm_le {b : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ b)
    (x : Lattice) : ‖latticeWave p x‖ ≤ Real.exp (b * ∑ i, |(x i : ℝ)|) := by
  unfold latticeWave
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, one_mul, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero, zero_add]
  calc
    -((p i).im * (x i : ℝ)) ≤ |(p i).im * (x i : ℝ)| := neg_le_abs _
    _ = |(p i).im| * |(x i : ℝ)| := abs_mul _ _
    _ ≤ b * |(x i : ℝ)| := mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)

private noncomputable def latticeSize (x : Lattice) : ℝ :=
  ∑ i, |(x i : ℝ)|

private theorem latticeSize_nonneg (x : Lattice) : 0 ≤ latticeSize x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem kernelTerm_bound {a : ℝ} {K : Lattice → ℂ} {p : Fin 2 → ℂ}
    (hp : p ∈ momentumStrip a) (x : Lattice) :
    ‖K x * latticeWave p x‖ ≤ Real.exp (a * latticeSize x) * ‖K x‖ := by
  rw [norm_mul, mul_comm ‖K x‖]
  exact mul_le_mul_of_nonneg_right (latticeWave_norm_le (fun i => (hp i).le) x) (norm_nonneg _)

private theorem isOpen_momentumStrip (b : ℝ) : IsOpen (momentumStrip b) := by
  rw [show momentumStrip b = ⋂ i, {p : Fin 2 → ℂ | |(p i).im| < b} by
    ext p
    simp [momentumStrip]]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

private theorem convex_momentumStrip (b : ℝ) : Convex ℝ (momentumStrip b) := by
  intro p hp q hq s t hs ht hst i
  let m := max |(p i).im| |(q i).im|
  have hm : m < b := max_lt (hp i) (hq i)
  have hre : ((s • p + t • q) i).im = s * (p i).im + t * (q i).im := by simp
  rw [hre]
  calc
    _ ≤ |s * (p i).im| + |t * (q i).im| := abs_add_le _ _
    _ = s * |(p i).im| + t * |(q i).im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * m + t * m := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    _ = m := by rw [← add_mul, hst, one_mul]
    _ < b := hm

private noncomputable def momentumDotCLM (x : Lattice) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ∑ i, (x i : ℂ) • ContinuousLinearMap.proj i

private theorem momentumDotCLM_apply (x : Lattice) (p : Fin 2 → ℂ) :
    momentumDotCLM x p = ∑ i, p i * (x i : ℂ) := by
  simp [momentumDotCLM, mul_comm]

private theorem momentumDotCLM_norm (x : Lattice) : ‖momentumDotCLM x‖ ≤ latticeSize x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (latticeSize_nonneg x) fun p => ?_
  rw [momentumDotCLM_apply, latticeSize, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (abs_nonneg _)

private theorem kernelTerm_derivative (K : Lattice → ℂ) (x : Lattice) (q : Fin 2 → ℂ) :
    HasFDerivAt (fun p => K x * latticeWave p x)
      (K x • (latticeWave q x • (Complex.I • momentumDotCLM x))) q := by
  have h : HasFDerivAt (fun p : Fin 2 → ℂ => Complex.I * momentumDotCLM x p)
      (Complex.I • momentumDotCLM x) q :=
    (momentumDotCLM x).hasFDerivAt.const_mul _
  simpa only [momentumDotCLM_apply, latticeWave] using (h.cexp).const_mul (K x)

private theorem kernelDerivative_bound {a b : ℝ} (hba : b < a) (K : Lattice → ℂ)
    (x : Lattice) {q : Fin 2 → ℂ} (hq : q ∈ momentumStrip b) :
    ‖K x • (latticeWave q x • (Complex.I • momentumDotCLM x))‖ ≤
      (a - b)⁻¹ * (Real.exp (a * latticeSize x) * ‖K x‖) := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have hw := latticeWave_norm_le (fun i => (hq i).le) x
  have hsize : latticeSize x ≤ (a - b)⁻¹ * Real.exp ((a - b) * latticeSize x) := by
    rw [le_inv_mul_iff₀ hab]
    linarith [Real.add_one_le_exp ((a - b) * latticeSize x)]
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul]
  calc
    _ ≤ ‖K x‖ * (Real.exp (b * latticeSize x) *
          ((a - b)⁻¹ * Real.exp ((a - b) * latticeSize x))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hw ((momentumDotCLM_norm x).trans hsize) (norm_nonneg _) (Real.exp_pos _).le)
        (norm_nonneg _)
    _ = (a - b)⁻¹ * ((Real.exp (b * latticeSize x) *
          Real.exp ((a - b) * latticeSize x)) * ‖K x‖) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 4
      ring

private theorem kernelSeries_differentiable {a : ℝ} {K : Lattice → ℂ}
    (hs : Summable fun x => Real.exp (a * latticeSize x) * ‖K x‖) :
    DifferentiableOn ℂ (fun q => ∑' x, K x * latticeWave q x) (momentumStrip a) := by
  intro p hp
  obtain ⟨b, hb, hba⟩ := exists_between (max_lt (hp 0) (hp 1))
  have hpb : p ∈ momentumStrip b := by
    intro i
    fin_cases i
    · exact (le_max_left _ _).trans_lt hb
    · exact (le_max_right _ _).trans_lt hb
  have hsum := hs.of_nonneg_of_le (fun x => norm_nonneg (K x * latticeWave p x))
    (kernelTerm_bound hp)
  have h := hasFDerivAt_tsum_of_isPreconnected (hs.mul_left (a - b)⁻¹)
    (isOpen_momentumStrip b) (convex_momentumStrip b).isPreconnected
    (fun x q _ => kernelTerm_derivative K x q) (fun x _ hq => kernelDerivative_bound hba K x hq)
    hpb hsum.of_norm hpb
  exact h.differentiableAt.differentiableWithinAt

private noncomputable def cubeMomentum (u : Fin 2 → ℝ) : Fin 2 → ℂ :=
  fun i => ↑(2 * Real.pi * u i : ℝ)

private theorem latticeWave_negMomentum (p : Fin 2 → ℂ) (x : Lattice) :
    latticeWave (-p) x = latticeWave p (-x) := by
  simp only [latticeWave, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul]

private theorem cubeWave_norm (u : Fin 2 → ℝ) (n : Lattice) :
    ‖latticeWave (cubeMomentum u) n‖ = 1 := by
  rw [latticeWave, Complex.norm_exp, Complex.mul_re, Complex.im_sum]
  simp [cubeMomentum, Complex.mul_im]

private theorem integral_coordinateWave (n : ℤ) :
    (∫ u in Icc (-1 / 2 : ℝ) (1 / 2), Complex.exp (2 * Real.pi * Complex.I * n * u)) =
      if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  split_ifs with h
  · subst n
    simp
    norm_num
  · have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, h]
    rw [integral_exp_mul_complex hc]
    have hend : Complex.exp (2 * Real.pi * Complex.I * n * (1 / 2 : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * n * (-1 / 2 : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [hend, sub_self, zero_div]

private theorem integral_cubeWave (n : Lattice) :
    (∫ u in unitMomentumCube, latticeWave (cubeMomentum u) n) = if n = 0 then 1 else 0 := by
  have h (u : Fin 2 → ℝ) : latticeWave (cubeMomentum u) n =
      ∏ i, Complex.exp (2 * Real.pi * Complex.I * n i * u i) := by
    rw [latticeWave, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    unfold cubeMomentum
    push_cast
    ring
  simp_rw [h]
  rw [unitMomentumCube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin 2) (u : ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * n i * u))]
  simp_rw [integral_coordinateWave]
  rw [Fin.prod_univ_two]
  by_cases h0 : n 0 = 0 <;> by_cases h1 : n 1 = 0 <;>
    simp [h0, h1, funext_iff, Fin.forall_fin_two]

private theorem kernelSeries_coeff {K : Lattice → ℂ} (hK : Summable fun x => ‖K x‖)
    (x : Lattice) :
    planeCoeff (fun q => ∑' y, K y * latticeWave (fun i => (q i : ℂ)) y) x = K x := by
  let F (y : Lattice) (u : Fin 2 → ℝ) := K y * latticeWave (cubeMomentum u) (y - x)
  have hF (y : Lattice) : IntegrableOn (F y) unitMomentumCube := by
    have hc : Continuous (F y) := by unfold F latticeWave cubeMomentum; fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  have hFn (y : Lattice) (u : Fin 2 → ℝ) : ‖F y u‖ = ‖K y‖ := by
    simp only [F, norm_mul, cubeWave_norm, mul_one]
  have hvol : (volume.restrict unitMomentumCube).real Set.univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, unitMomentumCube, Real.volume_Icc_pi]
    norm_num
  have hsumF : Summable fun y => ∫ u in unitMomentumCube, ‖F y u‖ := by
    simpa only [hFn, integral_const, hvol, one_smul] using hK
  have hint (y : Lattice) : (∫ u in unitMomentumCube, F y u) = if y = x then K y else 0 := by
    simp only [F, integral_const_mul, integral_cubeWave, sub_eq_zero]
    split_ifs <;> simp
  have htsum := integral_tsum_of_summable_integral_norm hF hsumF
  simp_rw [hint] at htsum
  rw [tsum_ite_eq] at htsum
  rw [htsum]
  apply integral_congr_ae
  filter_upwards with u
  change (∑' y, K y * latticeWave (cubeMomentum u) y) *
    latticeWave (-cubeMomentum u) x = ∑' y, F y u
  rw [← tsum_mul_right]
  exact tsum_congr fun y => by
    rw [mul_assoc, latticeWave_negMomentum, ← latticeWave_add, ← sub_eq_add_neg]

theorem KernelSymbol.proof : KernelSymbol.Stmt := by
  intro a B ha K size hs hB f
  have hsum (p : Fin 2 → ℂ) (hp : p ∈ momentumStrip a) :
      Summable (fun x => ‖K x * latticeWave p x‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (kernelTerm_bound hp)
  have hK : Summable (fun x => ‖K x‖) := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (latticeSize_nonneg x)))
  have hperiod : MomentumPeriodic f := by
    intro i p
    exact tsum_congr fun x => by rw [latticeWave_periodic]
  have hbound (p : Fin 2 → ℂ) (hp : p ∈ momentumStrip a) : ‖f p‖ ≤ B :=
    (tsum_of_norm_bounded hs.hasSum (kernelTerm_bound hp)).trans hB
  exact ⟨⟨hperiod, kernelSeries_differentiable hs, hbound⟩, hsum, funext (kernelSeries_coeff hK)⟩

theorem CellProductSymbol.proof : CellProductSymbol.Stmt := by
  intro ι κ η _ K J p hK hJ i j
  let e : Lattice × Lattice ≃ Lattice × Lattice :=
    { toFun := fun q => (q.2, q.1 - q.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  let F (k : κ) (z w : Lattice) :=
    (K i k w * latticeWave p w) * (J k j (z - w) * latticeWave p (z - w))
  have hF (k : κ) : Summable (fun q : Lattice × Lattice => F k q.1 q.2) :=
    e.summable_iff.mpr (summable_mul_of_summable_norm (hK i k) (hJ k j))
  have hprod (k : κ) :
      (∑' z, K i k z * latticeWave p z) * (∑' z, J k j z * latticeWave p z) =
        ∑' z, ∑' w, F k z w := by
    rw [tsum_mul_tsum_of_summable_norm (hK i k) (hJ k j), ← e.tsum_eq, ← (hF k).tsum_prod]
    rfl
  simp_rw [hprod]
  rw [← Summable.tsum_finsetSum fun k _ => (hF k).prod]
  refine tsum_congr fun z => ?_
  have hfactor (k : κ) (w : Lattice) :
      F k z w = K i k w * J k j (z - w) * latticeWave p z := by
    have h := latticeWave_add p w (z - w)
    rw [add_sub_cancel] at h
    unfold F
    rw [h]
    ring
  simp_rw [hfactor, tsum_mul_right, ← Finset.sum_mul]
  congr 1
  have hz : latticeWave p z ≠ 0 := Complex.exp_ne_zero _
  have hsum (k : κ) : Summable (fun w => K i k w * J k j (z - w)) := by
    have h := (hF k).prod_factor z
    simp only [hfactor] at h
    exact (summable_mul_right_iff hz).mp h
  have hjoint : Summable (fun u : κ × Lattice => K i u.1 u.2 * J u.1 j (z - u.2)) := by
    refine Summable.of_norm
      ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => (hsum k).norm, ?_⟩)
    exact (hasSum_fintype _).summable
  unfold cellProduct
  rw [hjoint.tsum_prod' hsum, tsum_fintype]

end SigmaModel.Bg
