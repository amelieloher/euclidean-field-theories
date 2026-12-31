module

public import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas
public import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Passing the symmetric Combes–Thomas bound to the lattice

Pass finite inverses to the limit while keeping the entrywise bound from L2334–L2340.
The compactness argument follows the lattice resolvent proof in this package's
`SigmaModel/Proofs/Bg/Kernels/Resolvent/CombesThomas.lean`.
-/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftSchur

private theorem finite_inverse_eq {ι : Type} [DecidableEq ι] (A : ι → ι → ℂ)
    (s : Finset ι) (B : Matrix s s ℂ)
    (hB : (Matrix.of fun x y : s => A x y) * B = 1) {x z : ι} (hx : x ∈ s) (hz : z ∈ s) :
    (∑' y, A x y * (if h : y ∈ s ∧ z ∈ s then B ⟨y, h.1⟩ ⟨z, h.2⟩ else 0)) =
      if x = z then 1 else 0 := by
  have he := congrFun (congrFun hB ⟨x, hx⟩) ⟨z, hz⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at he
  simp only [Subtype.mk.injEq] at he
  let f (y : ι) := A x y * (if h : y ∈ s ∧ z ∈ s then B ⟨y, h.1⟩ ⟨z, h.2⟩ else 0)
  change (∑' y, f y) = _
  rw [tsum_eq_sum (s := s) (fun y hy => by simp [f, hy]), ← he, ← Finset.sum_coe_sort s f]
  exact Finset.sum_congr rfl fun y _ => by simp [f, y.property, hz]

private theorem limit_inverse_eq {ι : Type} [DecidableEq ι] (A : ι → ι → ℂ)
    (F : Finset ι → ι → ι → ℂ) (G : ι → ι → ℂ) (U : Ultrafilter (Finset ι))
    (hU : (U : Filter (Finset ι)) ≤ atTop)
    (hG : ∀ x y, Tendsto (fun s => F s x y) U (𝓝 (G x y)))
    (hs : ∀ x, Summable (fun y => ‖A x y‖))
    {M : ℝ} (hM : ∀ s x y, ‖F s x y‖ ≤ M)
    (hfin : ∀ s x z, x ∈ s → z ∈ s →
      (∑' y, A x y * F s y z) = if x = z then 1 else 0) :
    ∀ x z, (∑' y, A x y * G y z) = if x = z then 1 else 0 := by
  intro x z
  have hm (s : Finset ι) (y : ι) : ‖A x y * F s y z‖ ≤ ‖A x y‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM s y z) (norm_nonneg _)
  have hl := tendsto_tsum_of_dominated_convergence ((hs x).mul_right M)
    (fun y => (hG y z).const_mul (A x y)) (Eventually.of_forall hm)
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  have hev : ∀ᶠ s in (U : Filter (Finset ι)), {x, z} ⊆ s :=
    hU (eventually_ge_atTop ({x, z} : Finset ι))
  exact hev.mono fun s h => (hfin s x z (h (by simp)) (h (by simp))).symm

theorem inverse_from_finite {ι : Type} [DecidableEq ι] (A : ι → ι → ℂ)
    (hs : ∀ x, Summable (fun y => ‖A x y‖)) (ht : ∀ y, Summable (fun x => ‖A x y‖))
    (b : ι → ι → ℝ) {M : ℝ} (hb : ∀ x y, 0 ≤ b x y ∧ b x y ≤ M)
    (hfin : ∀ s : Finset ι, ∃ B : Matrix s s ℂ,
      (Matrix.of fun x y : s => A x y) * B = 1 ∧
      B * (Matrix.of fun x y : s => A x y) = 1 ∧
      ∀ x y, ‖B x y‖ ≤ b x y) :
    ∃ G : ι → ι → ℂ, (∀ x y, ‖G x y‖ ≤ b x y) ∧
      (∀ x z, (∑' y, A x y * G y z) = if x = z then 1 else 0) ∧
      (∀ x z, (∑' y, G x y * A y z) = if x = z then 1 else 0) := by
  classical
  choose B hB hBt hBn using hfin
  let F (s : Finset ι) (x y : ι) : ℂ :=
    if h : x ∈ s ∧ y ∈ s then B s ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
  have hF (s : Finset ι) (x y : ι) : ‖F s x y‖ ≤ b x y := by
    unfold F
    split_ifs with h
    · exact hBn s ⟨x, h.1⟩ ⟨y, h.2⟩
    · rw [norm_zero]
      exact (hb x y).1
  let U : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset ι)) ≤ atTop := Ultrafilter.of_le _
  have hlim (x y : ι) : ∃ g, Tendsto (fun s => F s x y) U (𝓝 g) := by
    obtain ⟨g, -, hg⟩ := (isCompact_closedBall (0 : ℂ) (b x y)).ultrafilter_le_nhds
      (U.map fun s => F s x y) (by
        rw [le_principal_iff]
        have hmem : ∀ᶠ s in (U : Filter (Finset ι)),
            F s x y ∈ Metric.closedBall (0 : ℂ) (b x y) :=
          Eventually.of_forall fun s => mem_closedBall_zero_iff.mpr (hF s x y)
        exact hmem)
    exact ⟨g, hg⟩
  choose G hG using hlim
  have hFM (s : Finset ι) (x y : ι) : ‖F s x y‖ ≤ M := (hF s x y).trans (hb x y).2
  refine ⟨G, fun x y => le_of_tendsto (hG x y).norm (Eventually.of_forall fun s => hF s x y),
    limit_inverse_eq A F G U hU hG hs hFM (fun s _ _ hx hz =>
      finite_inverse_eq A s (B s) (hB s) hx hz), ?_⟩
  have htranspose (s : Finset ι) :
      (Matrix.of fun x y : s => A y x) * (B s)ᵀ = 1 := by
    have he : (Matrix.of fun x y : s => A x y)ᵀ = (Matrix.of fun x y : s => A y x) := rfl
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, he] using
      congrArg Matrix.transpose (hBt s)
  have hright := limit_inverse_eq (fun x y => A y x) (fun s x y => F s y x)
    (fun x y => G y x) U hU (fun x y => hG y x) ht (fun s x y => hFM s y x)
    (fun s x z hx hz => by
      rw [← finite_inverse_eq (fun x y : ι => A y x) s (B s)ᵀ (htranspose s) hx hz]
      apply tsum_congr
      intro y
      by_cases hy : y ∈ s <;> simp [F, hy, hz, Matrix.transpose_apply])
  intro x z
  simpa only [mul_comm, eq_comm (a := z)] using hright z x

theorem symmetricLatticeInverse {ι : Type} [DecidableEq ι] [PseudoMetricSpace ι]
    (A : ι → ι → ℂ) (a γ M : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hs : ∀ x, Summable (fun y => ‖A x y‖))
    (hherm : ∀ x y, star (A y x) = A x y)
    (hco : ∀ s : Finset ι, Bg.IsKernelCoercive (Matrix.of fun x y : s => A x y) γ)
    (hm : ∀ x (s : Finset ι), ∑ y ∈ s, dist x y ^ 2 *
      Real.exp (a * dist x y) * ‖A x y‖ ≤ M) :
    let c := min a (Real.sqrt (γ / (2 * (M + 1))))
    ∃ G : ι → ι → ℂ, (∀ x y, ‖G x y‖ ≤ 2 * γ⁻¹ * Real.exp (-c * dist x y)) ∧
      (∀ x z, (∑' y, A x y * G y z) = if x = z then 1 else 0) ∧
      (∀ x z, (∑' y, G x y * A y z) = if x = z then 1 else 0) := by
  intro c
  obtain ⟨hc, hfin⟩ := Bg.SymmetricCombesThomas.proof a γ M ha hγ hM
  let b (x y : ι) := 2 * γ⁻¹ * Real.exp (-c * dist x y)
  have hcols (y : ι) : Summable fun x => ‖A x y‖ := by
    convert hs y using 1
    ext x
    rw [← hherm x y, norm_star]
  have hb (x y : ι) : 0 ≤ b x y ∧ b x y ≤ 2 * γ⁻¹ := by
    have hc' : 0 ≤ c := hc.le
    refine ⟨by dsimp [b]; positivity, ?_⟩
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc') dist_nonneg))
  refine inverse_from_finite A hs hcols b hb fun s => ?_
  let P : Matrix s s ℂ := Matrix.of fun x y : s => A x y
  have hP : P.IsHermitian := by
    change Pᴴ = P
    apply Matrix.ext
    exact fun x y => hherm x y
  have hsum (x : s) : ∑ y : s, dist x y ^ 2 * Real.exp (a * dist x y) *
      ‖P x y‖ ≤ M := by
    change (∑ y : s, dist (x : ι) y ^ 2 * Real.exp (a * dist (x : ι) y) *
      ‖A x y‖) ≤ M
    rw [Finset.sum_coe_sort s (fun y : ι => dist (x : ι) y ^ 2 *
      Real.exp (a * dist (x : ι) y) * ‖A x y‖)]
    exact hm x s
  have hr := hfin s P hP (hco s) hsum 0 le_rfl
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hr
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hr.1
  refine ⟨P⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, ?_⟩
  intro x y
  change ‖P⁻¹ x y‖ ≤ 2 * γ⁻¹ * Real.exp (-c * dist (x : ι) (y : ι))
  exact hr.2 x y

private noncomputable def latticePoint (x : Lattice) : ℂ :=
  ⟨(x 0 : ℝ), (x 1 : ℝ)⟩

private theorem norm_latticePoint (x y : Lattice) :
    ‖latticePoint x - latticePoint y‖ = euclNorm (x - y) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [latticePoint, euclNorm, pow_two]

theorem latticeExpSummable (t : ℝ) (ht : 0 < t) :
    Summable (fun x : Lattice => Real.exp (-t * euclNorm x)) := by
  let f (n : ℤ) := Real.exp (-(t / 2) * |(n : ℝ)|)
  have hg : Summable (fun n : ℕ => Real.exp (-(t / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(t / 2))] using hg
  have hp := hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  have hsum : Summable (fun x : Lattice => Real.exp (-(t / 2) * FreeStep.latticeSize x)) := by
    simpa [Function.comp_def, f, finTwoArrowEquiv, FreeStep.latticeSize, Fin.sum_univ_two,
      mul_add, Real.exp_add] using he
  refine hsum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun x => Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (FreeStep.latticeSize_le_twice_euclNorm x) ht.le
  linarith only [h]

private theorem kernelBound_of_exp {C : Lattice → Lattice → ℝ} {r M : ℝ}
    (hr : 0 < r) (hC : ∀ x y, |C x y| ≤ M * Real.exp (-r * euclNorm (x - y))) :
    ∃ B : ℝ, KernelLe (fun x y => euclNorm (x - y)) (r / 2) C B B := by
  let b x := M * Real.exp (-(r / 2) * euclNorm x)
  have hb : Summable b := (latticeExpSummable (r / 2) (half_pos hr)).mul_left M
  have hle (x y : Lattice) :
      Real.exp (r / 2 * euclNorm (x - y)) * ‖C x y‖ ≤ b (x - y) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hC x y) (Real.exp_pos _).le).trans_eq ?_
    unfold b
    rw [mul_comm _ (M * _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨∑' x, b x, ?_, ?_⟩
  · intro x
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft x)
    have he (y : Lattice) : e y = x - y := by simp [e, sub_eq_add_neg]
    have hcomp : (fun y => b (x - y)) = b ∘ e :=
      funext fun y => congrArg b (he y).symm
    have hsum : Summable (fun y => b (x - y)) := hcomp ▸ e.summable_iff.mpr hb
    have h := hsum.of_nonneg_of_le (fun _ => by positivity) (hle x)
    refine ⟨h, (h.tsum_le_tsum (hle x) hsum).trans_eq ?_⟩
    rw [hcomp]
    exact e.tsum_eq b
  · intro y
    let e := Equiv.subRight y
    have hsum : Summable (fun x => b (x - y)) := e.summable_iff.mpr hb
    have h := hsum.of_nonneg_of_le (fun _ => by positivity) (fun x => hle x y)
    exact ⟨h, (h.tsum_le_tsum (fun x => hle x y) hsum).trans_eq (e.tsum_eq b)⟩

theorem covarianceOfCoercivity {g : StepGrid} {κ : Lattice → ℝ} {a γ M : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hs : ∀ x, Summable (fun y => |g.precision κ x y|))
    (hsym : ∀ x y, g.precision κ x y = g.precision κ y x)
    (hco : ∀ s : Finset Lattice,
      Bg.IsKernelCoercive (Matrix.of fun x y : s => (g.precision κ x y : ℂ)) γ)
    (hm : ∀ x (s : Finset Lattice), ∑ y ∈ s, euclNorm (x - y) ^ 2 *
      Real.exp (a * euclNorm (x - y)) * |g.precision κ x y| ≤ M) :
    let r := min a (Real.sqrt (γ / (2 * (M + 1))))
    ∃ C, g.IsCovariance κ C ∧
      ∀ x y, |C x y| ≤ 2 * γ⁻¹ * Real.exp (-r * euclNorm (x - y)) := by
  classical
  intro r
  let : PseudoMetricSpace Lattice :=
    PseudoMetricSpace.induced latticePoint inferInstance
  have hdist (x y : Lattice) : dist x y = euclNorm (x - y) :=
    (dist_eq_norm _ _).trans (norm_latticePoint x y)
  let A (x y : Lattice) := (g.precision κ x y : ℂ)
  have hA (x : Lattice) : Summable (fun y => ‖A x y‖) := by
    simpa only [A, Complex.norm_real, Real.norm_eq_abs] using hs x
  have hherm (x y : Lattice) : star (A y x) = A x y := by
    simp only [A, Complex.star_def, Complex.conj_ofReal, hsym y x]
  have hm' (x : Lattice) (s : Finset Lattice) :
      ∑ y ∈ s, dist x y ^ 2 * Real.exp (a * dist x y) * ‖A x y‖ ≤ M := by
    simpa only [hdist, A, Complex.norm_real, Real.norm_eq_abs] using hm x s
  obtain ⟨G, hG, hleft, hright⟩ := symmetricLatticeInverse A a γ M ha hγ hM hA hherm hco hm'
  have hr : 0 < r := lt_min ha (Real.sqrt_pos_of_pos (by positivity))
  have hM' : 0 ≤ 2 * γ⁻¹ := by positivity
  have hv (x y : Lattice) : ‖G x y‖ ≤ 2 * γ⁻¹ := (hG x y).trans
    (mul_le_of_le_one_right hM' (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) dist_nonneg)))
  let C (x y : Lattice) := (G x y).re
  have hCp (x y : Lattice) : |C x y| ≤ 2 * γ⁻¹ * Real.exp (-r * euclNorm (x - y)) := by
    exact (Complex.abs_re_le_norm _).trans (by simpa only [hdist] using hG x y)
  obtain ⟨B, hB⟩ := kernelBound_of_exp hr hCp
  refine ⟨C, ⟨⟨r / 2, B, half_pos hr, hB⟩, ?_, ?_⟩, hCp⟩
  · funext x z
    have hsum : Summable (fun y => G x y * A y z) := by
      apply Summable.of_norm
      refine ((hA z).mul_left (2 * γ⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
      rw [norm_mul, ← hherm y z, norm_star]
      exact mul_le_mul_of_nonneg_right (hv x y) (norm_nonneg _)
    have he := congrArg Complex.re (hright x z)
    change Complex.reCLM (∑' y, G x y * A y z) = _ at he
    rw [Complex.reCLM.map_tsum hsum] at he
    by_cases hx : x = z <;>
      simpa [kerMul, kerOne, C, A, Complex.mul_re, hx] using he
  · funext x z
    have hsum : Summable (fun y => A x y * G y z) := by
      apply Summable.of_norm
      refine ((hA x).mul_right (2 * γ⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv y z) (norm_nonneg _)
    have he := congrArg Complex.re (hleft x z)
    change Complex.reCLM (∑' y, A x y * G y z) = _ at he
    rw [Complex.reCLM.map_tsum hsum] at he
    by_cases hx : x = z <;>
      simpa [kerMul, kerOne, C, A, Complex.mul_re, hx] using he

end SigmaModel.DriftSchur
