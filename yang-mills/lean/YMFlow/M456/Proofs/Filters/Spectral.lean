module

public import YMFlow.M456.Proofs.Filters.Kernel
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# x.filters: the `ℓ²` bound of a polynomial of a kernel

"Its image under `ψ_j(K_m)` or `ψ_j(𝒦)` has `ℓ²` norm at most `Cj²`, by (e.filterdecay)" (13:176). A symmetric
kernel `k` whose finite sections are `≥ 0` and bounded by `L` on `ℓ²` satisfies
`‖p(k)v‖ ≤ sup_{[0,L]} |p| ‖v‖` for finitely supported `v`: on the finite sections by the spectral theorem
(`LinearMap.IsSymmetric.eigenvectorBasis`), and in the limit of the sections by dominated convergence.
-/

public section

noncomputable section

open Polynomial Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace YMFlow.M456.Proofs.Filters

/-! ## The finite-dimensional case -/

section Finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem inner_iterate_eigen (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {μ : ℝ} {b : E}
    (hb : T b = μ • b) (u : E) (m : ℕ) : ⟪b, T^[m] u⟫ = μ ^ m * ⟪b, u⟫ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← hT, hb, inner_smul_left, ih]
    simp only [conj_trivial]; ring

/-- `‖p(T)u‖ ≤ M‖u‖` for a symmetric `T ≥ 0` with `‖T‖ ≤ L` and `|p| ≤ M` on `[0,L]`. -/
theorem finite_spectral (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ u, 0 ≤ ⟪T u, u⟫)
    {L : ℝ} (hL : ∀ u, ‖T u‖ ≤ L * ‖u‖) (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ x, 0 ≤ x → x ≤ L → |p.eval x| ≤ M) (u : E) : ‖polyApply p T u‖ ≤ M * ‖u‖ := by
  set b := hT.eigenvectorBasis rfl
  set μ := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = μ i • b i := fun i => by
    exact hT.apply_eigenvectorBasis rfl i
  have hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ L := fun i => by
    have h1 := hpos (b i)
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hb, inner_smul_left, real_inner_self_eq_norm_sq, hn] at h1
    simp only [conj_trivial, one_pow, mul_one] at h1
    refine ⟨h1, ?_⟩
    have h2 := hL (b i)
    rw [hb, norm_smul, hn, mul_one, mul_one, Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans h2
  have hcoef : ∀ i, ⟪b i, polyApply p T u⟫ = p.eval (μ i) * ⟪b i, u⟫ := fun i => by
    rw [polyApply, inner_sum, eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, inner_iterate_eigen T hT (hb i)]; ring
  have hsq : ‖polyApply p T u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [← b.sum_sq_inner_right, mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoef, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := hp _ (hμ i).1 (hμ i).2
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Finite

/-! ## Finite sections of a kernel -/

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

attribute [local instance] Classical.propDecidable

/-- The space of the functions on a finite set `s`, with the `ℓ²` norm. -/
private abbrev Sec (s : Finset I) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  PiLp 2 (fun _ : s => H)

/-- The section `k_s` of the kernel on `s`, an operator of `Sec s H`. -/
private def secOp (k : I → I → ℝ) (s : Finset I) : Sec s H →ₗ[ℝ] Sec s H where
  toFun u := WithLp.toLp 2 fun i => ∑ i' : s, k i i' • u i'
  map_add' u w := by
    ext i; simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i' _ => smul_comm _ _ _

private theorem secOp_apply (k : I → I → ℝ) (s : Finset I) (u : Sec s H) (i : s) :
    secOp k s u i = ∑ i' : s, k i i' • u i' := rfl

/-- The extension by zero of a function on `s`. -/
private def extL (s : Finset I) : Sec s H →ₗ[ℝ] (I → H) where
  toFun u i := if h : i ∈ s then u ⟨i, h⟩ else 0
  map_add' u w := by funext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' a u := by funext i; by_cases h : i ∈ s <;> simp [h]

/-- The kernel restricted to `s × s`. -/
private def ktr (k : I → I → ℝ) (s : Finset I) : I → I → ℝ := fun i i' => if i ∈ s ∧ i' ∈ s then k i i' else 0

private theorem extL_apply (s : Finset I) (u : Sec s H) (i : I) :
    extL s u i = if h : i ∈ s then u ⟨i, h⟩ else 0 := rfl

private theorem kact_ktr_extL (k : I → I → ℝ) (s : Finset I) (u : Sec s H) :
    kact (ktr k s) (extL s u) = extL s (secOp k s u) := by
  funext i
  simp only [kact, extL, LinearMap.coe_mk, AddHom.coe_mk, ktr]
  rw [tsum_eq_sum (s := s) fun i' hi' => by simp [hi']]
  by_cases hi : i ∈ s
  · simp only [hi, true_and, dite_true, secOp_apply]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i' _ => by simp [i'.2]
  · simp [hi]

private theorem polyApply_ktr_extL (k : I → I → ℝ) (s : Finset I) (p : ℝ[X]) (u : Sec s H) :
    polyApply p (kact (ktr k s)) (extL s u) = extL s (polyApply p (secOp k s) u) := by
  have hit : ∀ n, (kact (ktr k s))^[n] (extL s u) = extL s ((secOp k s)^[n] u) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, kact_ktr_extL, Function.iterate_succ_apply']
  simp only [polyApply, map_sum, map_smul, hit]

/-- The finite sections of `k` are symmetric, `≥ 0` and bounded by `L`, from the scalar hypotheses. -/
private theorem secOp_props [FiniteDimensional ℝ H] (k : I → I → ℝ) (hsym : ∀ i i', k i i' = k i' i)
    (hpsd : ∀ (s : Finset I) (v : I → ℝ), 0 ≤ ∑ i ∈ s, ∑ i' ∈ s, v i * k i i' * v i')
    {L : ℝ} (hL0 : 0 ≤ L)
    (hbd : ∀ (s : Finset I) (v : I → ℝ), ∑ i ∈ s, (∑ i' ∈ s, k i i' * v i') ^ 2 ≤ L ^ 2 * ∑ i ∈ s, v i ^ 2)
    (s : Finset I) :
    (secOp (H := H) k s).IsSymmetric ∧ (∀ u, 0 ≤ ⟪secOp (H := H) k s u, u⟫) ∧
      ∀ u, ‖secOp (H := H) k s u‖ ≤ L * ‖u‖ := by
  let b := stdOrthonormalBasis ℝ H
  -- coordinates of `u` along the basis, as functions on `I`
  let c : Sec s H → Fin (Module.finrank ℝ H) → I → ℝ := fun u β i => ⟪b β, extL s u i⟫
  have hU : ∀ (u : Sec s H) (i : s), u i = extL s u i := fun u i => by simp [extL, i.2]
  refine ⟨fun u w => ?_, fun u => ?_, fun u => ?_⟩
  · simp only [PiLp.inner_apply, secOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by rw [hsym, real_inner_comm]
  · have key : ∀ i i' : s, k i i' * ⟪u i', u i⟫ = ∑ β, c u β i * k i i' * c u β i' := fun i i' => by
      rw [← b.sum_inner_mul_inner (u i') (u i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [c, ← hU]; rw [real_inner_comm (u i') (b β)]; ring
    have : ⟪secOp k s u, u⟫ = ∑ β, ∑ i ∈ s, ∑ i' ∈ s, c u β i * k i i' * c u β i' := by
      calc ⟪secOp k s u, u⟫ = ∑ i : s, ∑ i' : s, k i i' * ⟪u i', u i⟫ := by
            simp only [PiLp.inner_apply, secOp_apply, sum_inner, inner_smul_left, conj_trivial]
        _ = ∑ i : s, ∑ i' : s, ∑ β, c u β i * k i i' * c u β i' :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => key i i'
        _ = ∑ i : s, ∑ β, ∑ i' : s, c u β i * k i i' * c u β i' :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ β, ∑ i : s, ∑ i' : s, c u β i * k i i' * c u β i' := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_coe_sort s (fun i => ∑ i' : s, c u β i * k i i' * c u β i')]
            exact Finset.sum_congr rfl fun i _ =>
              Finset.sum_coe_sort s (fun i' => c u β i * k i i' * c u β i')
    rw [this]; exact Finset.sum_nonneg fun β _ => hpsd s (c u β)
  · have hsq : ‖secOp k s u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 := by
      calc ‖secOp k s u‖ ^ 2 = ∑ i : s, ‖secOp k s u i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
        _ = ∑ i : s, ∑ β, (∑ i' : s, k i i' * c u β i') ^ 2 := Finset.sum_congr rfl fun i _ => by
            rw [← b.sum_sq_inner_right]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [secOp_apply, inner_sum]
            congr 1
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [inner_smul_right]; simp only [c, ← hU]
        _ = ∑ β, ∑ i : s, (∑ i' : s, k i i' * c u β i') ^ 2 := Finset.sum_comm
        _ = ∑ β, ∑ i ∈ s, (∑ i' ∈ s, k i i' * c u β i') ^ 2 := by
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_coe_sort s (fun i => (∑ i' : s, k i i' * c u β i') ^ 2)]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_coe_sort s (fun i' => k i i' * c u β i')]
        _ ≤ ∑ β, L ^ 2 * ∑ i ∈ s, c u β i ^ 2 := Finset.sum_le_sum fun β _ => hbd s (c u β)
        _ = L ^ 2 * ∑ i : s, ‖u i‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            rw [← Finset.sum_coe_sort s]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← b.sum_sq_inner_right]
            simp only [c, ← hU]
        _ = (L * ‖u‖) ^ 2 := by rw [mul_pow, PiLp.norm_sq_eq_of_L2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ## The limit of the sections -/

variable {k : I → I → ℝ} {S : ℝ} [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_iter_ktr_le (hrow : ∀ i, Summable (fun i' => |k i i'|) ∧ ∑' i', |k i i'| ≤ S)
    (hS : 0 ≤ S) {v : I → H} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (s : Finset I) (m : ℕ) (i : I) :
    ‖(kact (ktr k s))^[m] v i‖ ≤ S ^ m * B := by
  induction m generalizing i with
  | zero => simpa using hv i
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hg := ((hrow i).1.mul_right (S ^ m * B)).hasSum
    refine (tsum_of_norm_bounded hg fun i' => ?_).trans ?_
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul ?_ (ih i') (norm_nonneg _) (abs_nonneg _)
      simp only [ktr]; split_ifs <;> simp
    · rw [tsum_mul_right, pow_succ, mul_comm (S ^ m) S, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrow i).2 (by positivity)

private theorem tendsto_iter_ktr (hrow : ∀ i, Summable (fun i' => |k i i'|) ∧ ∑' i', |k i i'| ≤ S)
    (hS : 0 ≤ S) {v : I → H} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (m : ℕ) (i : I) :
    Tendsto (fun s : Finset I => (kact (ktr k s))^[m] v i) atTop (𝓝 ((kact k)^[m] v i)) := by
  induction m generalizing i with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    refine tendsto_tsum_of_dominated_convergence (bound := fun i' => |k i i'| * (S ^ m * B))
      ((hrow i).1.mul_right _) (fun i' => ?_) (Eventually.of_forall fun s i' => ?_)
    · have he : ∀ᶠ s : Finset I in atTop, ktr k s i i' = k i i' := by
        filter_upwards [eventually_ge_atTop ({i, i'} : Finset I)] with s hs
        simp only [ktr, hs (Finset.mem_insert_self _ _), hs (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)), and_self, if_true]
      have := (ih i').const_smul (k i i')
      refine this.congr' ?_
      filter_upwards [he] with s hs; rw [hs]
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul ?_ (norm_iter_ktr_le hrow hS hB hv s m i') (norm_nonneg _) (abs_nonneg _)
      simp only [ktr]; split_ifs <;> simp

/-- **The `ℓ²` bound.** `Σ_i ‖p(k)v_i‖² ≤ M² Σ_i ‖v_i‖²` for `v` supported in a finite set `S₀`, a
symmetric kernel with summable rows, `≥ 0` and bounded by `L` on its finite sections, and `|p| ≤ M` on
`[0, L]`. -/
theorem l2_polyApply_le [FiniteDimensional ℝ H] (hsym : ∀ i i', k i i' = k i' i)
    (hrow : ∀ i, Summable (fun i' => |k i i'|) ∧ ∑' i', |k i i'| ≤ S) (hS : 0 ≤ S)
    (hpsd : ∀ (s : Finset I) (v : I → ℝ), 0 ≤ ∑ i ∈ s, ∑ i' ∈ s, v i * k i i' * v i')
    {L : ℝ} (hL0 : 0 ≤ L)
    (hbd : ∀ (s : Finset I) (v : I → ℝ), ∑ i ∈ s, (∑ i' ∈ s, k i i' * v i') ^ 2 ≤ L ^ 2 * ∑ i ∈ s, v i ^ 2)
    (p : ℝ[X]) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ x, 0 ≤ x → x ≤ L → |p.eval x| ≤ M)
    (S₀ : Finset I) (v : I → H) (hv : ∀ i, i ∉ S₀ → v i = 0) :
    ∑' i, ENNReal.ofReal (‖polyApply p (kact k) v i‖ ^ 2) ≤
      ENNReal.ofReal (M ^ 2 * ∑ i ∈ S₀, ‖v i‖ ^ 2) := by
  set B := ∑ i ∈ S₀, ‖v i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvB : ∀ i, ‖v i‖ ≤ B := fun i => by
    by_cases hi : i ∈ S₀
    · exact Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) hi
    · rw [hv i hi, norm_zero]; exact hB
  -- the bound on every section containing `S₀`
  have hsec : ∀ s : Finset I, S₀ ⊆ s → ∀ F : Finset I,
      ∑ i ∈ F, ‖polyApply p (kact (ktr k s)) v i‖ ^ 2 ≤ M ^ 2 * ∑ i ∈ S₀, ‖v i‖ ^ 2 := by
    intro s hs F
    obtain ⟨h1, h2, h3⟩ := secOp_props (H := H) k hsym hpsd hL0 hbd s
    obtain ⟨u, hu⟩ : ∃ u : Sec s H, ∀ i : s, u i = v i := ⟨WithLp.toLp 2 fun i => v i, fun _ => rfl⟩
    have hvu : v = extL s u := by
      funext i
      rw [extL_apply]
      by_cases h : i ∈ s
      · rw [dif_pos h, hu]
      · rw [dif_neg h]; exact hv i fun h' => h (hs h')
    have hP := polyApply_ktr_extL k s p u
    rw [← hvu] at hP
    rw [hP]
    generalize hwdef : polyApply p (secOp k s) u = w
    haveI : FiniteDimensional ℝ (Sec s H) := inferInstance
    have hw : ‖polyApply p (secOp k s) u‖ ≤ M * ‖u‖ := finite_spectral (E := Sec s H) (secOp k s) h1 h2 h3 p hM hp u
    rw [hwdef] at hw
    have hext : ∀ i, ‖extL s w i‖ ^ 2 = if h : i ∈ s then ‖w ⟨i, h⟩‖ ^ 2 else 0 := fun i => by
      rw [extL_apply]; split_ifs <;> simp
    calc ∑ i ∈ F, ‖extL s w i‖ ^ 2 ≤ ∑ i ∈ F ∪ s, ‖extL s w i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
      _ = ∑ i ∈ s, ‖extL s w i‖ ^ 2 := by
          refine (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm
          rw [hext, dif_neg hi]
      _ = ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort s]
          exact Finset.sum_congr rfl fun i _ => by rw [hext, dif_pos i.2]
      _ ≤ (M * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ = M ^ 2 * ∑ i ∈ S₀, ‖v i‖ ^ 2 := by
          rw [mul_pow, PiLp.norm_sq_eq_of_L2]
          congr 1
          simp only [hu]
          rw [Finset.sum_coe_sort s (fun i => ‖v i‖ ^ 2)]
          refine (Finset.sum_subset hs fun i _ hi => ?_).symm
          rw [hv i hi, norm_zero]; ring
  -- the limit
  have hlim : ∀ F : Finset I, ∑ i ∈ F, ‖polyApply p (kact k) v i‖ ^ 2 ≤ M ^ 2 * ∑ i ∈ S₀, ‖v i‖ ^ 2 := by
    intro F
    have ht : Tendsto (fun s : Finset I => ∑ i ∈ F, ‖polyApply p (kact (ktr k s)) v i‖ ^ 2) atTop
        (𝓝 (∑ i ∈ F, ‖polyApply p (kact k) v i‖ ^ 2)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      refine ((Tendsto.norm ?_).pow 2)
      simp only [polyApply_apply]
      exact tendsto_finsetSum _ fun n _ => (tendsto_iter_ktr hrow hS hB hvB n i).const_smul _
    exact le_of_tendsto ht (by filter_upwards [eventually_ge_atTop S₀] with s hs using hsec s hs F)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (hlim F)

end YMFlow.M456.Proofs.Filters
