module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# `SpectrumWaveRegularization.Stmt`

Bounded commuting graph regularizations for the wave at L7402–L7407.
The scaling of the second coordinate follows the graph construction in
`SigmaModel/Proofs/Bg/Oper/Residual/Operator.lean`.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg
namespace SpectrumWaveRegularization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "pair" => WithLp.toLp 2
local notation "L²" => WithLp 2 (V × V)

private abbrev SelfAdjointGraph (K : Submodule ℂ L²) : Prop :=
  ∀ f g : V, pair (f, g) ∈ K ↔ GraphAdjoint K f g

private noncomputable def scaleSecond (a : ℂ) : L² →L[ℂ] L² :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V V).symm.toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℂ V V).prod (a • WithLp.sndL 2 ℂ V V)

private noncomputable abbrev Scaled (K : Submodule ℂ L²) (c : ℂ) :=
  K.comap (scaleSecond c⁻¹).toLinearMap

private theorem scaled_mem {K : Submodule ℂ L²} {c : ℂ} (hc : c ≠ 0) {x y : V}
    (h : pair (x, y) ∈ K) : pair (x, c • y) ∈ Scaled K c := by
  change pair (x, c⁻¹ • (c • y)) ∈ K
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem norm_sum {K : Submodule ℂ L²}
    (hK : SelfAdjointGraph K) {c : ℂ} (hc : c ≠ 0) (hskew : star c = -c) (p : Scaled K c) :
    ‖p.val.fst + p.val.snd‖ = ‖p‖ := by
  let x := p.val.fst
  let y := c⁻¹ • p.val.snd
  have hy : c • y = p.val.snd := by
    simp only [y, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hm : pair (x, y) ∈ K := p.property
  have hsym : ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := (hK _ _).mp hm _ hm
  have hcross : ⟪p.val.snd, x⟫_ℂ = -⟪x, p.val.snd⟫_ℂ := by
    rw [← hy, inner_smul_left, inner_smul_right]
    change star c * ⟪y, x⟫_ℂ = -(c * ⟪x, y⟫_ℂ)
    rw [hskew, hsym, neg_mul]
  have he : ⟪x + p.val.snd, x + p.val.snd⟫_ℂ = ⟪p.val, p.val⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change _ = ⟪x, x⟫_ℂ + ⟪p.val.snd, p.val.snd⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_add_right, hcross]
    abel
  simp only [inner_self_eq_norm_sq_to_K] at he
  norm_cast at he
  change ‖x + p.val.snd‖ = ‖p.val‖
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    (sq_eq_sq_iff_abs_eq_abs ‖x + p.val.snd‖ ‖p.val‖).mp he


private noncomputable def shiftMap {K : Submodule ℂ L²}
    (hK : SelfAdjointGraph K) {c : ℂ} (hc : c ≠ 0) (hskew : star c = -c) :
    Scaled K c →ₗᵢ[ℂ] V :=
  { toLinearMap :=
      ((WithLp.fstL 2 ℂ V V + WithLp.sndL 2 ℂ V V).comp (Scaled K c).subtypeL).toLinearMap
    norm_map' := norm_sum hK hc hskew }

private theorem shiftMap_surjective [CompleteSpace V] {K : Submodule ℂ L²}
    (hclosed : IsClosed (K : Set L²)) (hK : SelfAdjointGraph K)
    {c : ℂ} (hc : c ≠ 0) (hskew : star c = -c) :
    Function.Surjective (shiftMap hK hc hskew) := by
  let S := shiftMap hK hc hskew
  let J := S.toLinearMap.range
  have hC : IsClosed (Scaled K c : Set L²) := hclosed.preimage (scaleSecond c⁻¹).continuous
  let : CompleteSpace (Scaled K c) := hC.completeSpace_coe
  have hJ : IsClosed (J : Set V) := S.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace J := hJ.completeSpace_coe
  have hbot : Jᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    have hz (x y : V) (hxy : pair (x, y) ∈ K) : ⟪u, x + c • y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hu _ ⟨⟨pair (x, c • y), scaled_mem hc hxy⟩, rfl⟩
    have hgraph : pair (c • u, u) ∈ K := by
      apply (hK _ _).mpr
      intro p hp
      have he := hz p.fst p.snd hp
      rw [inner_add_right, inner_smul_right] at he
      change ⟪u, p.fst⟫_ℂ = ⟪c • u, p.snd⟫_ℂ
      rw [inner_smul_left]
      change ⟪u, p.fst⟫_ℂ = star c * ⟪u, p.snd⟫_ℂ
      rw [hskew, neg_mul]
      exact eq_neg_of_add_eq_zero_left he
    have he := hz (c • u) u hgraph
    rw [← two_smul ℂ (c • u), inner_smul_right, inner_smul_right, ← mul_assoc] at he
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hc))
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp hbot)


private structure Shift (K : Submodule ℂ L²) (c : ℂ) where
  fst : V →L[ℂ] V
  snd : V →L[ℂ] V
  mem (x : V) : pair (fst x, snd x) ∈ K
  decompose (x : V) : fst x + c • snd x = x
  recover {x y : V} : pair (x, y) ∈ K → snd (x + c • y) = y
  contract (x : V) : ‖fst x‖ ≤ ‖x‖

variable [CompleteSpace V]

private noncomputable def makeShift {K : Submodule ℂ L²} (hclosed : IsClosed (K : Set L²))
    (hK : SelfAdjointGraph K) {c : ℂ} (hc : c ≠ 0) (hskew : star c = -c) : Shift K c := by
  let e := LinearIsometryEquiv.ofSurjective (shiftMap hK hc hskew)
    (shiftMap_surjective hclosed hK hc hskew)
  let P := (Scaled K c).subtypeL ∘L e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨WithLp.fstL 2 ℂ V V ∘L P, c⁻¹ • (WithLp.sndL 2 ℂ V V ∘L P), ?_, ?_, ?_, ?_⟩
  · intro x
    exact (e.symm x).property
  · intro x
    change (P x).fst + c • (c⁻¹ • (P x).snd) = x
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact e.apply_symm_apply x
  · intro x y hxy
    let p : Scaled K c := ⟨pair (x, c • y), scaled_mem hc hxy⟩
    have he : e p = x + c • y := rfl
    change c⁻¹ • (P (x + c • y)).snd = y
    rw [← he]
    change c⁻¹ • (e.symm (e p)).val.snd = y
    rw [e.symm_apply_apply]
    change c⁻¹ • (c • y) = y
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro x
    exact (WithLp.norm_fst_le V (P x)).trans_eq (e.symm.norm_map x)


omit [CompleteSpace V] in
private theorem second_eq_first {K : Submodule ℂ L²} {c : ℂ} (S : Shift K c)
    {x y : V} (h : pair (x, y) ∈ K) : S.snd x = S.fst y := by
  have hr := S.recover h
  rw [map_add, map_smul] at hr
  exact add_right_cancel (hr.trans (S.decompose y).symm)

private theorem shift_adjoint {K : Submodule ℂ L²} (hK : SelfAdjointGraph K)
    {c : ℂ} (hc : star c = -c) (S : Shift K c) (T : Shift K (-c)) :
    S.snd = T.snd.adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  conv_lhs => rw [← T.decompose y]
  conv_rhs => rw [← S.decompose x]
  have h := (hK _ _).mp (S.mem x) _ (T.mem y)
  change ⟪S.snd x, T.fst y⟫_ℂ = ⟪S.fst x, T.snd y⟫_ℂ at h
  rw [inner_add_right, inner_add_left, h, inner_smul_right, inner_smul_left]
  change _ = _ + star c * ⟪S.snd x, T.snd y⟫_ℂ
  rw [hc]

omit [CompleteSpace V] in
private theorem shift_identity {K : Submodule ℂ L²} {c d : ℂ}
    (S : Shift K c) (T : Shift K d) (x : V) :
    S.snd x - T.snd x = (d - c) • S.snd (T.snd x) := by
  have h := S.recover (T.mem x)
  rw [map_add, map_smul] at h
  have hd := congrArg S.snd (T.decompose x)
  rw [map_add, map_smul] at hd
  rw [← hd, eq_sub_of_add_eq h, sub_smul]
  abel

omit [CompleteSpace V] in
private theorem shift_commute {K : Submodule ℂ L²} {c d : ℂ}
    (S : Shift K c) (T : Shift K d) : Commute S.snd T.snd := by
  by_cases hc : c = d
  · subst d
    have he : S.snd = T.snd := by
      ext x
      exact (congrArg S.snd (T.decompose x)).symm.trans (S.recover (T.mem x))
    rw [he]
  · show S.snd * T.snd = T.snd * S.snd
    ext x
    change S.snd (T.snd x) = T.snd (S.snd x)
    apply smul_right_injective V (sub_ne_zero.mpr (Ne.symm hc))
    change (d - c) • S.snd (T.snd x) = (d - c) • T.snd (S.snd x)
    rw [← shift_identity S T x, ← neg_sub c d, neg_smul, ← shift_identity T S x, neg_sub]


omit [CompleteSpace V] in
private theorem first_error {K : Submodule ℂ L²} {c : ℂ} (S : Shift K c)
    {x y : V} (h : pair (x, y) ∈ K) : dist (S.fst x) x ≤ ‖c‖ * ‖y‖ := by
  have he : S.fst x - x = -(c • S.snd x) := by
    rw [eq_sub_of_add_eq (S.decompose x)]
    abel
  rw [dist_eq_norm, he, norm_neg, norm_smul, second_eq_first S h]
  exact mul_le_mul_of_nonneg_left (S.contract y) (norm_nonneg _)

omit [CompleteSpace V] in
private theorem first_tendsto {K : Submodule ℂ L²} (hK : Spectrum.IsClosedGraph K)
    {c : ℕ → ℂ} (S : ∀ j, Shift K (c j)) (hc : Tendsto (fun j => ‖c j‖) atTop (𝓝 0))
    (x : V) : Tendsto (fun j => (S j).fst x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, ⟨z, hz⟩, hxy⟩ :=
    Metric.mem_closure_iff.mp (hK.dense_domain x) (ε / 3) (by positivity)
  have hc' : Tendsto (fun j => ‖c j‖ * ‖z‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const ‖z‖
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc' (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hsmall := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hcontract : dist ((S j).fst x) ((S j).fst y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (S j).contract _
  have h₁ := dist_triangle ((S j).fst x) ((S j).fst y) x
  have h₂ := dist_triangle ((S j).fst y) y x
  have h₃ := first_error (S j) hz
  rw [dist_comm y x] at h₂
  linarith

private noncomputable def shiftParameter (j : ℕ) : ℂ :=
  Complex.I * ↑(((j + 1 : ℕ) : ℝ)⁻¹)

private theorem parameter_ne (j : ℕ) : shiftParameter j ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))

private theorem parameter_skew (j : ℕ) : star (shiftParameter j) = -shiftParameter j := by
  simp [shiftParameter, star_mul, Complex.conj_I, mul_comm]

private theorem parameter_tendsto : Tendsto (fun j => ‖shiftParameter j‖) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have he (j : ℕ) : ‖shiftParameter j‖ = ((j + 1 : ℕ) : ℝ)⁻¹ := by
    rw [shiftParameter, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [he] using (show Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0)
    from (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h).congr (fun j => (he j).symm)


end SpectrumWaveRegularization

open SpectrumWaveRegularization in
/-- Averaged imaginary-shift inverses give the required self-adjoint approximations. -/
theorem SpectrumWaveRegularization.proof : SpectrumWaveRegularization.Stmt := by
  intro V _ _ _ K hK hself
  let S (j : ℕ) := makeShift hK.closed hself (parameter_ne j) (parameter_skew j)
  let T (j : ℕ) := makeShift hK.closed hself (neg_ne_zero.mpr (parameter_ne j))
    (by rw [star_neg, parameter_skew])
  let B (j : ℕ) := (2 : ℂ)⁻¹ • ((S j).snd + (T j).snd)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    have ha : (S j).snd = star (T j).snd := shift_adjoint hself (parameter_skew j) (S j) (T j)
    have hb : star (S j).snd = (T j).snd := by rw [ha, star_star]
    change star (B j) = B j
    have hc : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      change (starRingEnd ℂ) ((2 : ℂ)⁻¹) = _
      rw [map_inv₀]
      exact congrArg Inv.inv (map_ofNat (starRingEnd ℂ) 2)
    simp only [B, star_smul, star_add, hb, ← ha, hc, add_comm]
  · intro j k
    have h := ((shift_commute (S j) (S k)).add_right (shift_commute (S j) (T k))).add_left
      ((shift_commute (T j) (S k)).add_right (shift_commute (T j) (T k)))
    exact (h.smul_left ((2 : ℂ)⁻¹)).smul_right ((2 : ℂ)⁻¹)
  · intro f g hfg
    have hs := first_tendsto hK S parameter_tendsto g
    have ht := first_tendsto hK T (by simpa only [norm_neg] using parameter_tendsto) g
    have hS := hs.congr (fun j => (second_eq_first (S j) hfg).symm)
    have hT := ht.congr (fun j => (second_eq_first (T j) hfg).symm)
    have h := (hS.add hT).const_smul ((2 : ℂ)⁻¹)
    simpa only [B, smul_apply, add_apply, ← two_smul ℂ g, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] using h

end SigmaModel.Bg


