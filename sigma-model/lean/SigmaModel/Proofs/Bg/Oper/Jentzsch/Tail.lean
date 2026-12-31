module

public import SigmaModel.Statements.Bg.Oper.Jentzsch
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# JentzschTail

The normalized spectral tail tends to zero (L6570–L6576, L7282–L7286).
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

private theorem basis_coordinate_eigen
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ)
    (he : TraceClass.IsEigenbasis A e ev) (v : E) (i : ι) :
    ⟪e i, A v⟫_ℂ = (ev i : ℂ) * ⟪e i, v⟫_ℂ := by
  classical
  have h := ((e.hasSum_repr v).mapL A).mapL (innerSL ℂ (e i))
  have hi : HasSum (fun j : ι => if j = i then (ev i : ℂ) * ⟪e i, v⟫_ℂ else 0)
      ⟪e i, A v⟫_ℂ := by
    change HasSum _ (((innerSL ℂ) (e i)) (A v))
    convert h using 1
    funext j
    by_cases hji : j = i
    · subst j
      simp [HilbertBasis.repr_apply_apply, (he i).2, e.orthonormal.norm_eq_one, mul_comm]
    · simp [hji, (he j).2, e.orthonormal.inner_eq_zero (Ne.symm hji)]
  rw [← hi.tsum_eq, tsum_ite_eq]

private theorem exists_top_index
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (v : E) (hv : ‖v‖ = 1) (hAv : A v = (‖A‖ : ℂ) • v)
    (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev) :
    ∃ i, ev i = ‖A‖ := by
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  obtain ⟨i, hi⟩ : ∃ i, ⟪e i, v⟫_ℂ ≠ 0 := by
    by_contra! h
    apply hv0
    apply e.repr.injective
    apply lp.ext
    funext i
    simpa [e.repr_apply_apply] using h i
  have h := basis_coordinate_eigen A e ev he v i
  rw [hAv, inner_smul_right] at h
  refine ⟨i, ?_⟩
  exact_mod_cast (mul_right_cancel₀ hi h).symm

private theorem top_index_unique
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (v : E)
    (hs : ∀ f, A f = (‖A‖ : ℂ) • f → ∃ c : ℂ, f = c • v)
    (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (he : TraceClass.IsEigenbasis A e ev)
    {i j : ι} (hi : ev i = ‖A‖) (hj : ev j = ‖A‖) : i = j := by
  obtain ⟨c, hc⟩ := hs (e i) (by simpa only [hi] using (he i).2)
  obtain ⟨d, hd⟩ := hs (e j) (by simpa only [hj] using (he j).2)
  have hc0 : c ≠ 0 := by
    intro h
    have hn := e.orthonormal.norm_eq_one i
    simp [hc, h] at hn
  have hji : e j = (d / c) • e i := by
    rw [hc, hd, smul_smul, div_mul_cancel₀ _ hc0]
  by_contra hij
  have hzero := e.orthonormal.inner_eq_zero hij
  rw [hji, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one i] at hzero
  have hd0 : d / c = 0 := by simpa using hzero
  have hn := e.orthonormal.norm_eq_one j
  simp [hji, hd0] at hn

private theorem normalized_tail_tendsto {ι : Type*} {ev : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (hsum : Summable (fun i => ev i ^ 2)) (j : ι)
    (hlo : ∀ i, 0 ≤ ev i) (hlt : ∀ i, i ≠ j → ev i < r) :
    Tendsto (fun m : ℕ => ∑' i : {i // i ≠ j}, (ev i.val / r) ^ (m + 2))
      atTop (𝓝 0) := by
  let q := fun i : {i // i ≠ j} => ev i.val / r
  have hq0 (i) : 0 ≤ q i := div_nonneg (hlo i.val) hr.le
  have hq1 (i) : q i < 1 := (div_lt_one hr).2 (hlt i.val i.property)
  have hmaj : Summable (fun i => q i ^ 2) := by
    simpa only [q, div_pow, Function.comp_apply] using
      (hsum.subtype (fun i => i ≠ j)).div_const (r ^ 2)
  simpa only [tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := fun m : ℕ => fun i => q i ^ (m + 2))
      (g := fun _ => (0 : ℝ)) hmaj
      (fun i => (tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 i) (hq1 i)).comp
        (tendsto_add_atTop_nat 2))
      (Eventually.of_forall fun m i => by
        rw [Real.norm_of_nonneg (pow_nonneg (hq0 i) _), pow_add]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hq0 i) (hq1 i).le)))

theorem JentzschTail.proof : JentzschTail.Stmt := by
  intro E _ _ _ A v hA hv hAv hs ι e ev he hsum
  obtain ⟨j, hj⟩ := exists_top_index A v hv hAv e ev he
  refine ⟨j, ⟨hj, ?_⟩, fun i hi => top_index_unique A v hs e ev he hi.1 hj⟩
  apply normalized_tail_tendsto hA hsum j (fun i => (he i).1.1)
  exact fun i hij => lt_of_le_of_ne (he i).1.2
    (fun hi => hij (top_index_unique A v hs e ev he hi hj))

end SigmaModel.Bg
