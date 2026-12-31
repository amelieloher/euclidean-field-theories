module

public import Phi44Eps.Statements.S10.LatticeOperations
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.LocalLimit.HeatLaw
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Signed measures with countably many atoms

`atoms w p = ∑_i w_i δ_{p_i}` for summable `w`. The measures `latticeMeasure R w` and `siteMeasure R q` of the paper (lines 1789–1793) have this form, and the operations of Section 7 (images,
convolutions, contacts, joins, trees) act on the weights and on the points.
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeOps

open KernelNorm

variable {ι κ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The signed measure `∑_i w_i δ_{p_i}`, for summable `w`. -/
@[expose] public def atoms {ι X : Type*} [MeasurableSpace X] (w : ι → ℝ) (p : ι → X) : SignedMeasure X :=
  signedDiff (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) (Measure.sum fun i => ENNReal.ofReal (-w i) • Measure.dirac (p i))

private theorem finite_sum_dirac {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) : IsFiniteMeasure (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact (ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hw.tsum_ofReal_ne_top.lt_top

private theorem hasSum_dirac [MeasurableSingletonClass X] {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) ∧
      HasSum (fun i => max (w i) 0 * f (p i)) (∫ x, f x ∂Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
  have := finite_sum_dirac hw p
  have hi : Integrable f (Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (p i)) := Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  refine ⟨hi, ?_⟩
  simpa only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal', smul_eq_mul] using hasSum_integral_measure hi

omit [MeasurableSpace X] in
/-- The sum of a bounded function against summable weights. -/
public theorem summable_mul_bdd {w : ι → ℝ} (hw : Summable fun i => |w i|) {g : ι → ℝ} {B : ℝ} (hB : ∀ i, |g i| ≤ B) : Summable fun i => |w i * g i| := by
  refine (hw.mul_right B).of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

public theorem integral_atoms {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ᵛ x, f x ∂•(atoms w p) = ∑' i, w i * f (p i) := by
  have hw' : Summable fun i => |-w i| := by simpa only [abs_neg] using hw
  have := finite_sum_dirac hw p
  have := finite_sum_dirac hw' p
  obtain ⟨i1, s1⟩ := hasSum_dirac hw p hf hB
  obtain ⟨i2, s2⟩ := hasSum_dirac hw' p hf hB
  rw [atoms, integral_signedDiff _ _ i1 i2, ← (s1.sub s2).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [← sub_mul]
  congr 1
  rcases le_total (w i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith only [h])]; ring
  · rw [max_eq_left h, max_eq_right (by linarith only [h])]; ring

public theorem atoms_map {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) {φ : X → Y} (hφ : Measurable φ) : (atoms w p).map φ = atoms w fun i => φ (p i) := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_map_bdd _ hφ hf hB, integral_atoms hw _ hf hB, integral_atoms hw p (f := fun x => f (φ x)) (hf.comp hφ) fun x => hB _]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
public theorem summable_mul_abs {w : ι → ℝ} {v : κ → ℝ} (hw : Summable fun i => |w i|) (hv : Summable fun i => |v i|) : Summable fun k : ι × κ => |w k.1 * v k.2| := by
  simpa only [Real.norm_eq_abs] using Summable.mul_norm (f := w) (g := v) (by simpa only [Real.norm_eq_abs] using hw) (by simpa only [Real.norm_eq_abs] using hv)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem tsum_prod_mul {w : ι → ℝ} {v : κ → ℝ} (hw : Summable fun i => |w i|) (hv : Summable fun i => |v i|) {f : ι → κ → ℝ} {B : ℝ} (hB : ∀ i j, |f i j| ≤ B) :
    ∑' i, w i * ∑' j, v j * f i j = ∑' k : ι × κ, w k.1 * v k.2 * f k.1 k.2 := by
  have hs : Summable fun k : ι × κ => w k.1 * v k.2 * f k.1 k.2 := (summable_mul_bdd (summable_mul_abs hw hv) fun k => hB k.1 k.2).of_abs
  rw [hs.tsum_prod]
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

public theorem atoms_prod {w : ι → ℝ} {v : κ → ℝ} (hw : Summable fun i => |w i|) (hv : Summable fun i => |v i|) (p : ι → X) (q : κ → Y) [MeasurableSingletonClass (X × Y)] :
    (atoms w p).prod (atoms v q) (ContinuousLinearMap.mul ℝ ℝ) = atoms (fun k : ι × κ => w k.1 * v k.2) fun k => (p k.1, q k.2) := by
  refine ext_integral fun f hf hB => ?_
  obtain ⟨C, hC⟩ := exists_bound_inner (atoms v q) hB
  rw [integral_prod_bdd _ _ hf hB, integral_atoms hw p (measurable_inner _ hf) hC, integral_atoms (summable_mul_abs hw hv) _ hf hB,
    ← tsum_prod_mul hw hv (f := fun i j => f (p i, q j)) fun i j => hB _]
  refine tsum_congr fun i => ?_
  rw [integral_atoms hv q (f := fun y => f (p i, y)) (hf.comp measurable_prodMk_left) fun y => hB _]

public theorem atoms_conv {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G] [Add G] [MeasurableAdd₂ G] {w : ι → ℝ} {v : κ → ℝ} (hw : Summable fun i => |w i|)
    (hv : Summable fun i => |v i|) (p : ι → G) (q : κ → G) : signedConv (atoms w p) (atoms v q) = atoms (fun k : ι × κ => w k.1 * v k.2) fun k => p k.1 + q k.2 := by
  rw [signedConv, atoms_prod hw hv, atoms_map (summable_mul_abs hw hv) _ measurable_add]

/-! ### Change of the index -/

/-- Summation over a part of the index: the measure with the atoms `p_i` and the weights `∑_s W(i,s)`. -/
public theorem atoms_fiber {σ : Type*} {W : ι → σ → ℝ} {v : κ → ℝ} (hv : Summable fun k => |v k|) (p : ι → X) (P : κ → X) (e : κ ≃ ι × σ)
    (h : ∀ k, v k = W (e k).1 (e k).2) (hP : ∀ k, P k = p (e k).1) :
    (Summable fun i => |∑' s, W i s|) ∧ atoms (fun i => ∑' s, W i s) p = atoms v P := by
  have hW : Summable fun k : ι × σ => W k.1 k.2 := by
    rw [← e.summable_iff]
    exact hv.of_abs.congr h
  have h1 : Summable fun i => |∑' s, W i s| := hW.prod.abs
  refine ⟨h1, ext_integral fun f hf hB => ?_⟩
  have h2 : Summable fun k : ι × σ => W k.1 k.2 * f (p k.1) := (summable_mul_bdd hW.abs fun k => hB (p k.1)).of_abs
  rw [integral_atoms h1 p hf hB, integral_atoms hv P hf hB]
  calc _ = ∑' k : ι × σ, W k.1 k.2 * f (p k.1) := by
        rw [h2.tsum_prod]
        exact tsum_congr fun i => tsum_mul_right.symm
    _ = _ := by
        rw [← e.tsum_eq]
        exact tsum_congr fun k => by rw [h, hP]

public theorem atoms_congr_equiv {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) (e : κ ≃ ι) : atoms (fun k => w (e k)) (fun k => p (e k)) = atoms w p := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_atoms hw p hf hB, integral_atoms ((e.summable_iff (f := fun i => |w i|)).2 hw) _ hf hB]
  exact e.tsum_eq fun i => w i * f (p i)

/-! ### The variation -/

public theorem lintegral_variation_atoms_le {w : ι → ℝ} (hw : Summable fun i => |w i|) (p : ι → X) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂(atoms w p).variation ≤ ∑' i, ENNReal.ofReal |w i| * f (p i) := by
  have hw' : Summable fun i => |-w i| := by simpa only [abs_neg] using hw
  have := finite_sum_dirac hw p
  have := finite_sum_dirac hw' p
  have h : (atoms w p).variation ≤ Measure.sum fun i => ENNReal.ofReal |w i| • Measure.dirac (p i) := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun s hs => ?_
    rw [atoms, signedDiff_apply _ _ hs]
    refine enorm_sub_le.trans ?_
    rw [Real.enorm_of_nonneg measureReal_nonneg, Real.enorm_of_nonneg measureReal_nonneg, ofReal_measureReal, ofReal_measureReal, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
      Measure.sum_apply _ hs, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [← add_mul]
    refine mul_le_mul_left (le_of_eq ?_) _
    rcases le_total (w i) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h, zero_add, abs_of_nonpos h]
    · rw [ENNReal.ofReal_of_nonpos (p := -w i) (by linarith only [h]), add_zero, abs_of_nonneg h]
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

public theorem le_lintegral_variation_atoms [Countable ι] {w : ι → ℝ} (hw : Summable fun i => |w i|) {p : ι → X} (hp : Function.Injective p) (f : X → ℝ≥0∞) :
    ∑' i, ENNReal.ofReal |w i| * f (p i) ≤ ∫⁻ x, f x ∂(atoms w p).variation := by
  have h1 (i : ι) : atoms w p {p i} = w i := by
    rw [← integral_indicator_set _ (measurableSet_singleton _), integral_atoms hw p (measurable_one.indicator (measurableSet_singleton _)) (abs_indicator_le _), tsum_eq_single i]
    · simp
    · intro j hj
      simp [hp.ne hj]
  calc _ ≤ ∑' i, f (p i) * (atoms w p).variation {p i} := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [mul_comm]
        gcongr
        refine le_trans (le_of_eq ?_) (VectorMeasure.enorm_measure_le_variation _ _)
        rw [h1, ← ofReal_norm, Real.norm_eq_abs]
    _ = ∑' a : Set.range p, f a * (atoms w p).variation {(a : X)} := (Equiv.ofInjective p hp).tsum_eq fun a : Set.range p => f a * (atoms w p).variation {(a : X)}
    _ = ∫⁻ x in Set.range p, f x ∂(atoms w p).variation := (lintegral_countable f (Set.countable_range p)).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-! ### Contacts, joins and trees -/

public theorem atoms_trace {k : Space → ℝ} (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) {K : ℝ} (hK : ∀ z, k z ≤ K) {m : ℕ} {w : ι → ℝ} (hw : Summable fun i => |w i|)
    (p : ι → Fin (m + 2) → Space) :
    signedConfigTrace k (atoms w p) = atoms (fun i => w i * k (p i (Fin.natAdd m 0) - p i (Fin.natAdd m 1))) fun i j => p i (Fin.castAdd 2 j) := by
  have hb (z : Space) : |k z| ≤ K := (abs_of_nonneg (hk0 z)).trans_le (hK z)
  refine ext_integral fun f hf hB => ?_
  rw [integral_trace hk hk0 hK _ hf hB, integral_atoms (summable_mul_bdd hw fun i => hb _) _ hf hB,
    integral_atoms hw p (f := fun z => k (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * f fun i => z (Fin.castAdd 2 i)) (B := K * 1)
      ((hk.comp (by fun_prop)).mul (hf.comp (by fun_prop))) fun z => ?_]
  · exact tsum_congr fun i => (mul_assoc _ _ _).symm
  · rw [abs_mul]
    exact mul_le_mul (hb _) (hB _) (abs_nonneg _) ((hk0 0).trans (hK 0))

public theorem summable_smoothingKernel (R : ℝ) : Summable fun x => |smoothingKernel R x| := (Kernels.hasSum_heatKernel (sq_nonneg R)).summable.abs

public theorem atoms_heatLaw (R : ℝ) : signedDiff (latticeHeatLaw R) 0 = atoms (smoothingKernel R) (scaledSite R) := by
  have h (x : Site) : ENNReal.ofReal (-smoothingKernel R x) • Measure.dirac (scaledSite R x) = 0 := by
    rw [ENNReal.ofReal_of_nonpos (by linarith only [show 0 ≤ smoothingKernel R x from Kernels.heatKernel_nonneg (sq_nonneg R) x]), zero_smul]
  simp only [atoms, h, Measure.sum_zero]
  rfl

public theorem atoms_join (R : ℝ) {n m m' : ℕ} (B : Finset (Fin n)) {w : ι → ℝ} {w' : κ → ℝ} (hw : Summable fun i => |w i|) (hw' : Summable fun i => |w' i|)
    (p : ι → Fin m → Space) (p' : κ → Fin m' → Space) :
    signedJoin (latticeHeatLaw R) B (atoms w p) (atoms w' p') =
      atoms (fun k : Site × (ι × κ) => smoothingKernel R k.1 * (w k.2.1 * w' k.2.2)) fun k => joinPoints B (p k.2.1) (p' k.2.2) (scaledSite R k.1) := by
  have := LocalLimit.probability_latticeHeatLaw R
  have h1 := summable_mul_abs hw hw'
  have h2 := summable_smoothingKernel R
  rw [signedJoin_eq_conv, atoms_heatLaw, atoms_prod hw hw', atoms_map h1 _ (measurable_joinBase B), atoms_map h2 _ (measurable_edgeShift _), atoms_conv h2 h1]
  simp only [joinPoints_eq]

private theorem atoms_unique {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G] [Unique ι] (a : G) : atoms (fun _ : ι => 1) (fun _ => a) = VectorMeasure.dirac a 1 := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_atoms (Summable.of_finite) _ hf hB, tsum_fintype, VectorMeasure.integral_dirac]
  simp

public theorem atoms_tree {m n : ℕ} (I : Fin n → Finset (Fin m)) {q : Fin n → ι → ℝ} (hq : ∀ e, Summable fun x => |q e x|) (p : ι → Space) :
    (Summable fun y : Fin n → ι => |∏ e, q e (y e)|) ∧
      treeMeasure I (fun e => atoms (q e) p) = atoms (fun y : Fin n → ι => ∏ e, q e (y e)) fun y => ∑ e, edgeShift (I e) (p (y e)) := by
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, atoms_unique]
    simp [treeMeasure]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun e => I e.succ) fun e => hq e.succ
    have h3 := summable_mul_abs (hq 0) h1
    let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) := (Fin.consEquiv fun _ => ι).symm
    have h4 : Summable fun y : Fin (n + 1) → ι => |∏ e, q e (y e)| := by
      refine ((e.summable_iff (f := fun k : ι × (Fin n → ι) => |q 0 k.1 * ∏ e : Fin n, q e.succ (k.2 e)|)).2 h3).congr fun y => ?_
      rw [Fin.prod_univ_succ]
      rfl
    refine ⟨h4, ?_⟩
    rw [treeMeasure_succ, h2, atoms_map (hq 0) _ (measurable_edgeShift _), atoms_conv (hq 0) h1, ← atoms_congr_equiv h3 _ e]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    rfl

end Phi44Eps.Proofs.LatticeOps
