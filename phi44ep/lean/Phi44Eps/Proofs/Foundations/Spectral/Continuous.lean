module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Continuous calculus for positive contractions on real Hilbert spaces

For a self-adjoint operator, the real spectral mapping estimate follows by factoring real
polynomials. A nonreal conjugate pair gives a coercive quadratic factor. The polynomial
calculus then extends by Stone–Weierstrass.
-/

public section

noncomputable section

open Set Polynomial ContinuousLinearMap
open scoped Polynomial NNReal InnerProductSpace

namespace Phi44Eps.Proofs.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem selfAdjoint_algMap (c : ℝ) : IsSelfAdjoint (algebraMap ℝ (H →L[ℝ] H) c) :=
  (show IsSelfAdjoint c from rfl).algebraMap _

private theorem selfAdjoint_aeval {T : (H →L[ℝ] H)} (hT : IsSelfAdjoint T) (p : ℝ[X]) :
    IsSelfAdjoint (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
    change star (algebraMap ℝ (H →L[ℝ] H) a * T ^ n) = _
    rw [star_mul, (selfAdjoint_algMap a).star_eq, (hT.pow n).star_eq]
    exact (Algebra.commute_algebraMap_left _ _).eq.symm

private theorem isUnit_sq_add_scalar {T : (H →L[ℝ] H)} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c) :
    IsUnit (T ^ 2 + algebraMap ℝ (H →L[ℝ] H) c) := by
  let d : ℝ≥0 := ⟨c, hc.le⟩
  apply isUnit_of_forall_le_norm_inner_map _ (c := d) hc
  intro x
  have he : ⟪T (T x), x⟫_ℝ = ⟪T x, T x⟫_ℝ := hT.isSymmetric _ _
  change ‖x‖ ^ 2 * c ≤ ‖⟪(T ^ 2 + algebraMap ℝ (H →L[ℝ] H) c) x, x⟫_ℝ‖
  apply le_trans _ (Real.le_norm_self _)
  rw [add_apply, sq T, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    smul_apply, one_apply_eq_self, inner_add_left, real_inner_smul_left, he,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_comm _ c]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem quadratic_coeffs {p : ℝ[X]} (hdeg : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  apply Polynomial.ext
  intro n
  rcases n with _ | _ | _ | n
  · simp [C_mul_X_pow_eq_monomial, coeff_monomial]
  · simp [C_mul_X_pow_eq_monomial, coeff_monomial]
  · simp [C_mul_X_pow_eq_monomial]
  · have hn : p.natDegree < n + 1 + 1 + 1 := by omega
    simp [C_mul_X_pow_eq_monomial, coeff_monomial, coeff_eq_zero_of_natDegree_lt hn]

private theorem isUnit_aeval_irreducible {T : (H →L[ℝ] H)} (hT : IsSelfAdjoint T) {p : ℝ[X]}
    (hp : Irreducible p) (h : ∀ x ∈ spectrum ℝ T, p.eval x ≠ 0) :
    IsUnit (aeval T p) := by
  have hp0 := hp.natDegree_pos
  have hp2 := hp.natDegree_le_two
  rcases (show p.natDegree = 1 ∨ p.natDegree = 2 by omega) with hp1 | hp2
  · let a := p.coeff 1
    let x := -p.coeff 0 / a
    have ha : a ≠ 0 := by
      change p.coeff 1 ≠ 0
      rw [← hp1, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp.ne_zero
    have hform : p = C a * (X - C x) := by
      have hh : a * x = -p.coeff 0 := by dsimp [x]; field_simp
      rw [eq_X_add_C_of_natDegree_le_one hp1.le, mul_sub, ← C_mul, hh, map_neg, sub_neg_eq_add]
    have hx : x ∉ spectrum ℝ T := by
      intro hx
      exact h x hx (by conv_lhs => rw [hform]; simp)
    rw [hform, map_mul, map_sub, aeval_X, aeval_C, aeval_C]
    exact ((isUnit_iff_ne_zero.mpr ha).map _).mul
      (IsUnit.sub_iff.mp (spectrum.notMem_iff.mp hx))
  · let a := p.coeff 2
    let b := p.coeff 1 / a
    let c := p.coeff 0 / a
    let d := c - (b / 2) ^ 2
    have ha : a ≠ 0 := by
      change p.coeff 2 ≠ 0
      rw [← hp2, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp.ne_zero
    have hb : a * b = p.coeff 1 := by dsimp [b]; field_simp
    have hc : a * c = p.coeff 0 := by dsimp [c]; field_simp
    have hnice : p = C a * ((X + C (b / 2)) ^ 2 + C d) := by
      calc
        p = C a * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := quadratic_coeffs hp2.le
        _ = C a * (X ^ 2 + C b * X + C c) := by
          rw [mul_add, mul_add, ← mul_assoc, ← C_mul, hb, ← C_mul, hc]
        _ = C a * ((X + C (b / 2)) ^ 2 + C d) := by
          dsimp [d]
          simp only [map_sub, map_pow]
          have he : C (b / 2) + C (b / 2) = C b := by rw [← map_add]; congr 1; ring
          linear_combination -(C a * X) * he
    have hd : 0 < d := by
      by_contra! hneg
      let x : ℝ := Real.sqrt (-d) - b / 2
      have hs := Real.sq_sqrt (neg_nonneg.mpr hneg)
      apply hp.not_isRoot_of_natDegree_ne_one (by omega : p.natDegree ≠ 1) (x := x)
      rw [IsRoot.def, hnice, eval_mul, eval_C, eval_add, eval_pow, eval_add, eval_X, eval_C, eval_C]
      have hsum : x + b / 2 = Real.sqrt (-d) := by dsimp [x]; ring
      rw [hsum, hs, neg_add_cancel, mul_zero]
    rw [hnice, map_mul, map_add, map_pow, map_add, aeval_X, aeval_C, aeval_C, aeval_C]
    exact ((isUnit_iff_ne_zero.mpr ha).map _).mul (isUnit_sq_add_scalar (hT.add (selfAdjoint_algMap _)) hd)

private theorem isUnit_aeval_of_nonzero {T : (H →L[ℝ] H)} (hT : IsSelfAdjoint T) (p : ℝ[X])
    (h : ∀ x ∈ spectrum ℝ T, p.eval x ≠ 0) (hne : p ≠ 0) :
    IsUnit (aeval T p) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit u hu => exact hu.map (aeval T)
  | mul p i hp hi ih =>
    rw [map_mul]
    refine (isUnit_aeval_irreducible hT hi ?_).mul (ih ?_ hp)
    · intro x hx hzero
      exact h x hx (by simp [eval_mul, hzero])
    · intro x hx hzero
      exact h x hx (by simp [eval_mul, hzero])

private theorem norm_or_neg_norm_mem_spectrum {T : (H →L[ℝ] H)} [Nontrivial H] (hT : IsSelfAdjoint T) :
    ‖T‖ ∈ spectrum ℝ T ∨ -‖T‖ ∈ spectrum ℝ T := by
  by_contra! h
  obtain ⟨c, hc, hbound⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp h.1))
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp h.2))
  have he : ‖T‖ ≤ ‖T‖ - c := by
    exact (T.norm_eq_iSup_rayleighQuotient hT.isSymmetric).trans_le (ciSup_le hbound)
  linarith

/-- Polynomial evaluation at a self-adjoint operator is bounded by the supremum on any
nonempty compact interval containing its real spectrum. -/
private theorem norm_aeval_le_of_spectrum_subset {T : (H →L[ℝ] H)} (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (p : ℝ[X]) :
    ‖aeval T p‖ ≤ ‖Polynomial.toContinuousMapOnAlgHom unitInterval p‖ := by
  nontriviality H
  have hspec : spectrum ℝ (aeval T p) ⊆ (fun x => p.eval x) '' unitInterval := by
    intro k hk
    by_contra! hnot
    let g : ℝ[X] := C k - p
    have hno (x : ℝ) (hx : x ∈ unitInterval) : g.eval x ≠ 0 := by
      intro hz
      have he : k - p.eval x = 0 := by simpa [g] using hz
      exact hnot ⟨x, hx, (sub_eq_zero.mp he).symm⟩
    have hne : g ≠ 0 := by
      intro hz
      exact hno 0 ⟨le_rfl, zero_le_one⟩ (by simp [hz])
    apply (spectrum.notMem_iff.mpr _) hk
    simpa only [g, map_sub, aeval_C] using
      isUnit_aeval_of_nonzero hT g (fun x hx => hno x (hs hx)) hne
  rcases norm_or_neg_norm_mem_spectrum (selfAdjoint_aeval hT p) with hv | hv
  · obtain ⟨x, hx, he⟩ := hspec hv
    simpa [he] using (Polynomial.toContinuousMapOnAlgHom unitInterval p).norm_coe_le_norm ⟨x, hx⟩
  · obtain ⟨x, hx, he⟩ := hspec hv
    simpa [he] using (Polynomial.toContinuousMapOnAlgHom unitInterval p).norm_coe_le_norm ⟨x, hx⟩

private theorem restriction_injective : Function.Injective (Polynomial.toContinuousMapOnAlgHom unitInterval) := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply eq_zero_of_infinite_isRoot
  refine (Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)).mono fun x hx => ?_
  have h := congrArg (fun f : C(unitInterval, ℝ) => f ⟨x, hx⟩) hpq
  change (p - q).eval x = 0
  rw [eval_sub]
  exact sub_eq_zero.mpr h

private theorem restriction_denseRange : DenseRange (Polynomial.toContinuousMapOnAlgHom unitInterval) := by
  rw [DenseRange, ← polynomialFunctions_coe]
  change ∀ f : C(unitInterval, ℝ), f ∈ ((polynomialFunctions unitInterval).topologicalClosure : Set C(unitInterval, ℝ))
  rw [polynomialFunctions.topologicalClosure]
  intro f
  trivial

private abbrev polynomialRange : Submodule ℝ C(unitInterval, ℝ) :=
  (Polynomial.toContinuousMapOnAlgHom unitInterval).toLinearMap.range

private def polynomialOp (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval) :
    polynomialRange →L[ℝ] (H →L[ℝ] H) :=
  let e : ℝ[X] ≃ₗ[ℝ] polynomialRange :=
    LinearEquiv.ofInjective (Polynomial.toContinuousMapOnAlgHom unitInterval).toLinearMap restriction_injective
  let L : polynomialRange →ₗ[ℝ] (H →L[ℝ] H) :=
    (aeval T).toLinearMap.comp e.symm.toLinearMap
  L.mkContinuous 1 fun p => by
    change ‖aeval T (e.symm p)‖ ≤ 1 * ‖(p : C(unitInterval, ℝ))‖
    rw [one_mul]
    have he : Polynomial.toContinuousMapOnAlgHom unitInterval (e.symm p) = (p : C(unitInterval, ℝ)) :=
      congrArg Subtype.val (e.apply_symm_apply p)
    exact (norm_aeval_le_of_spectrum_subset hT hs (e.symm p)).trans_eq (congrArg norm he)

private def intervalCalcLinear (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval) :
    C(unitInterval, ℝ) →L[ℝ] (H →L[ℝ] H) :=
  (polynomialOp T hT hs).extend polynomialRange.subtypeL

private theorem intervalCalcLinear_polynomial (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (p : ℝ[X]) :
    intervalCalcLinear T hT hs (toContinuousMapOnAlgHom unitInterval p) = aeval T p := by
  let P := polynomialRange
  let e : ℝ[X] ≃ₗ[ℝ] P :=
    LinearEquiv.ofInjective (Polynomial.toContinuousMapOnAlgHom unitInterval).toLinearMap restriction_injective
  have hd : DenseRange P.subtypeL := by
    change Dense (Set.range (Subtype.val : P → C(unitInterval, ℝ)))
    rw [Subtype.range_coe]
    exact restriction_denseRange
  change (polynomialOp T hT hs).extend P.subtypeL (P.subtypeL (e p)) = _
  rw [(polynomialOp T hT hs).extend_eq hd isUniformEmbedding_subtype_val.isUniformInducing]
  change aeval T (e.symm (e p)) = _
  rw [e.symm_apply_apply]

private theorem intervalCalcLinear_selfAdjoint (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (g : C(unitInterval, ℝ)) : IsSelfAdjoint (intervalCalcLinear T hT hs g) := by
  refine restriction_denseRange.induction_on g ?_ ?_
  · exact isClosed_eq (intervalCalcLinear T hT hs).continuous.star
      (intervalCalcLinear T hT hs).continuous
  · intro p
    rw [intervalCalcLinear_polynomial]
    exact selfAdjoint_aeval hT p

/-- Continuous real functional calculus on the unit interval for a self-adjoint operator
whose real spectrum lies in that interval. -/
def intervalCalc (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval) :
    C(unitInterval, ℝ) →⋆ₐ[ℝ] (H →L[ℝ] H) :=
  let F := intervalCalcLinear T hT hs
  { toFun := F
    map_zero' := F.map_zero
    map_one' := by
      change intervalCalcLinear T hT hs 1 = 1
      rw [← map_one (Polynomial.toContinuousMapOnAlgHom unitInterval), intervalCalcLinear_polynomial, map_one]
    map_add' := F.map_add
    map_mul' := by
      intro f g
      refine restriction_denseRange.induction_on₂ ?_ ?_ f g
      · exact isClosed_eq (F.continuous.comp (continuous_fst.mul continuous_snd))
          ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      · intro p q
        change intervalCalcLinear T hT hs (_ * _) = intervalCalcLinear T hT hs _ * _
        rw [← map_mul (Polynomial.toContinuousMapOnAlgHom unitInterval), intervalCalcLinear_polynomial,
          intervalCalcLinear_polynomial, intervalCalcLinear_polynomial, map_mul]
    commutes' := fun r => by
      rw [← (Polynomial.toContinuousMapOnAlgHom unitInterval).commutes, intervalCalcLinear_polynomial,
        AlgHom.commutes]
    map_star' := fun f => by
      have hf : star f = f := by ext x; rfl
      rw [hf]
      exact (intervalCalcLinear_selfAdjoint T hT hs f).star_eq.symm }

theorem intervalCalc_id (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval) :
    intervalCalc T hT hs ((ContinuousMap.id ℝ).restrict unitInterval) = T := by
  rw [← Polynomial.toContinuousMapOn_X_eq_restrict_id]
  exact (intervalCalcLinear_polynomial T hT hs X).trans (aeval_X T)

theorem intervalCalc_selfAdjoint (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval)
    (g : C(unitInterval, ℝ)) : IsSelfAdjoint (intervalCalc T hT hs g) :=
  intervalCalcLinear_selfAdjoint T hT hs g

theorem intervalCalc_positive (T : (H →L[ℝ] H)) (hT : IsSelfAdjoint T) (hs : spectrum ℝ T ⊆ unitInterval)
    {g : C(unitInterval, ℝ)} (hg : 0 ≤ g) : (intervalCalc T hT hs g).IsPositive := by
  let f : C(unitInterval, ℝ) := ⟨fun x => Real.sqrt (g x), Real.continuous_sqrt.comp g.continuous⟩
  have hg' : f * f = g := by
    ext x
    exact Real.mul_self_sqrt (hg x)
  have he : intervalCalc T hT hs g = star (intervalCalc T hT hs f) * intervalCalc T hT hs f := by
    rw [← hg', map_mul, (intervalCalc_selfAdjoint T hT hs f).star_eq]
  rw [he]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

end Phi44Eps.Proofs.Spectral
