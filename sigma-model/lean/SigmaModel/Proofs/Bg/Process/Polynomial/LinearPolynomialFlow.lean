module

public import SigmaModel.Proofs.Bg.Process.Polynomial.LinearHeatDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# LinearPolynomialFlow

The finite-degree flow and the maximum principle for the free generator at L224–L226.
-/

public section

open Finset MvPolynomial NormedSpace Set

namespace SigmaModel.Bg

noncomputable section

namespace PolynomialHeat

variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
variable {K : Set (κ → ℝ)} [CompactSpace K]

private theorem field_smul (A : (κ → ℝ) →L[ℝ] (κ → ℝ)) (c : ℝ)
    (p : MvPolynomial κ ℝ) : linearHeatDeriv A (c • p) = c • linearHeatDeriv A p := by
  simp only [linearHeatDeriv, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

/-- The sum of squares of the linear fields, acting on ambient polynomials. -/
@[expose] def generator (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) :
    MvPolynomial κ ℝ →ₗ[ℝ] MvPolynomial κ ℝ where
  toFun p := ∑ i, linearHeatDeriv (A i) (linearHeatDeriv (A i) p)
  map_add' p q := by simp [linearHeatDeriv, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [field_smul, RingHom.id_apply, Finset.smul_sum]

theorem generator_apply (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) (p : MvPolynomial κ ℝ) :
    generator A p = ∑ i, linearHeatDeriv (A i) (linearHeatDeriv (A i) p) := rfl

theorem generator_degree (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) (p : MvPolynomial κ ℝ) :
    (generator A p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  exact ((LinearHeatDeriv.proof (A i) _).1).trans ((LinearHeatDeriv.proof (A i) p).1)

/-- Restriction to K as an algebra homomorphism. -/
def evalAlg (K : Set (κ → ℝ)) : MvPolynomial κ ℝ →ₐ[ℝ] C(K, ℝ) :=
  aeval fun i => ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩

omit [Fintype κ] [DecidableEq κ] [CompactSpace K] in
@[simp] theorem evalAlg_apply (p : MvPolynomial κ ℝ) : evalAlg K p = linearHeatEval p := by
  ext x
  change ContinuousMap.evalAlgHom ℝ ℝ x (evalAlg K p) = p.eval x.1
  rw [evalAlg, comp_aeval_apply]
  exact congrFun (MvPolynomial.aeval_eq_eval x.1) p

private theorem eval_along_field (B : (κ → ℝ) →L[ℝ] (κ → ℝ))
    (p : MvPolynomial κ ℝ) (v : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.eval (exp (s • B) v))
      ((linearHeatDeriv B p).eval (exp (t • B) v)) t := by
  have hpath : HasDerivAt (fun s : ℝ => exp (s • B) v) (B (exp (t • B) v)) t := by
    simpa using (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t v)
  rw [eval_linearHeatDeriv]
  exact (hasFDerivAt_eval p _).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpath

omit [Fintype κ] [DecidableEq κ] [Fintype τ] in
private theorem second_deriv_nonpos_at_max {f : ℝ → ℝ} {t : ℝ}
    (hmax : IsLocalMax f t) (hf : ContinuousAt f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hf
  have heq : f =ᶠ[nhds t] fun _ => f t := by
    filter_upwards [hmax, hmin] with s h₁ h₂
    exact le_antisymm h₁ h₂
  have hd : deriv f =ᶠ[nhds t] fun _ => 0 := by
    filter_upwards [heq.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const]
  rw [hd.deriv_eq, deriv_const] at hpos
  exact (lt_irrefl 0) hpos

variable {A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)}
variable (hK : ∀ i (t : ℝ) x, x ∈ K → exp (t • A i) x ∈ K)

include hK in
omit [CompactSpace K] in
private theorem generator_nonpos (p : MvPolynomial κ ℝ) (x : K)
    (hx : ∀ y : K, p.eval y.1 ≤ p.eval x.1) :
    (generator A p).eval x.1 ≤ 0 := by
  change (∑ i, linearHeatDeriv (A i) (linearHeatDeriv (A i) p)).eval x.1 ≤ 0
  rw [map_sum]
  apply Finset.sum_nonpos
  intro i _
  let f := fun t : ℝ => p.eval (exp (t • A i) x.1)
  have hmax : IsLocalMax f 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa [f] using hx ⟨exp (t • A i) x.1, hK i t _ x.2⟩
  have hd : deriv f = fun t : ℝ => (linearHeatDeriv (A i) p).eval (exp (t • A i) x.1) :=
    funext fun t => (eval_along_field (A i) p x.1 t).deriv
  have h := second_deriv_nonpos_at_max hmax (eval_along_field (A i) p x.1 0).continuousAt
  rw [hd, (eval_along_field (A i) (linearHeatDeriv (A i) p) x.1 0).deriv] at h
  simpa using h

include hK in
omit [CompactSpace K] in
private theorem generator_vanishes (p : MvPolynomial κ ℝ) (hp : evalAlg K p = 0) :
    evalAlg K (generator A p) = 0 := by
  have hz (x : K) : p.eval x.1 = 0 := by
    simpa [linearHeatEval] using DFunLike.congr_fun hp x
  ext x
  have hu := generator_nonpos hK p x fun y => by rw [hz y, hz x]
  have hl := generator_nonpos hK (-p) x fun y => by simp [hz y, hz x]
  simp only [map_neg, neg_nonpos] at hl
  simpa [linearHeatEval] using le_antisymm hu hl

include hK in
omit [CompactSpace K] in
theorem generator_eq_of_eval_eq (p q : MvPolynomial κ ℝ)
    (h : evalAlg K p = evalAlg K q) : evalAlg K (generator A p) = evalAlg K (generator A q) := by
  have hz : evalAlg K (p - q) = 0 := by rw [map_sub, h, sub_self]
  simpa only [map_sub, sub_eq_zero] using generator_vanishes hK (p - q) hz

private def degreeEval (K : Set (κ → ℝ)) (D : ℕ) :
    restrictTotalDegree κ ℝ D →ₗ[ℝ] C(K, ℝ) :=
  (evalAlg K).toLinearMap.comp (restrictTotalDegree κ ℝ D).subtype

private def degreeGenerator (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) (D : ℕ) :
    restrictTotalDegree κ ℝ D →ₗ[ℝ] restrictTotalDegree κ ℝ D :=
  (generator A).restrict fun p hp => (mem_restrictTotalDegree κ D _).2
    ((generator_degree A p).trans ((mem_restrictTotalDegree κ D _).1 hp))

private def restrictedGenerator (D : ℕ) :
    (degreeEval K D).range →L[ℝ] (degreeEval K D).range :=
  let e := degreeEval K D
  let g := e.rangeRestrict.comp (degreeGenerator A D)
  LinearMap.toContinuousLinearMap
    (((LinearMap.ker e).liftQ g
      (by
        intro p hp
        apply Subtype.ext
        exact generator_vanishes hK p (LinearMap.mem_ker.mp hp))).comp
      e.quotKerEquivRange.symm.toLinearMap)

omit [CompactSpace K] in
private theorem restrictedGenerator_apply (D : ℕ) (p : restrictTotalDegree κ ℝ D) :
    ((restrictedGenerator hK D ((degreeEval K D).rangeRestrict p)) : C(K, ℝ)) =
      evalAlg K (generator A p) := by
  have hinv : (degreeEval K D).quotKerEquivRange.symm ((degreeEval K D).rangeRestrict p) =
      (LinearMap.ker (degreeEval K D)).mkQ p :=
    LinearMap.quotKerEquivRange_symm_apply_image _ _ _
  simp only [restrictedGenerator, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_coe, hinv, Submodule.mkQ_apply]
  rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [CompactSpace K] in
private theorem exp_orbit_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (u : ℝ → E)
    (hu : ∀ t, HasDerivAt u (B (u t)) t) (t : ℝ) :
    u t = exp (t • B) (u 0) := by
  have hcancel (s : ℝ) : HasDerivAt (fun t : ℝ => exp (t • (-B)) (u t)) 0 s := by
    convert (hasDerivAt_exp_smul_const (-B) s).clm_apply (hu s) using 1
    simp
  have hconst := is_const_of_deriv_eq_zero (fun s => (hcancel s).differentiableAt)
    (fun s => (hcancel s).deriv) t 0
  let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hinv : exp (t • B) * exp (t • (-B)) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • B)).neg_right,
      add_neg_cancel, exp_zero]
  have h := congrArg (fun x => exp (t • B) x) hconst
  simpa only [zero_smul, exp_zero, one_apply_eq_self,
    ← mul_apply_eq_comp, hinv] using h

/-- Every time section has a representative of degree at most D that gives its derivative. -/
@[expose] def IsDegreeOrbit (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) (D : ℕ)
    (u : ℝ → C(K, ℝ)) : Prop :=
  ∀ t, ∃ q : MvPolynomial κ ℝ, q.totalDegree ≤ D ∧
    u t = evalAlg K q ∧ HasDerivAt u (evalAlg K (generator A q)) t

omit [CompactSpace K] in
theorem IsDegreeOrbit.mono {D D' : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) (h : D ≤ D') : IsDegreeOrbit A D' u := by
  intro t
  obtain ⟨q, hq, he, hd⟩ := hu t
  exact ⟨q, hq.trans h, he, hd⟩

theorem IsDegreeOrbit.continuous {D : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (hu t).choose_spec.2.2.continuousAt

theorem IsDegreeOrbit.shift {D : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) (s : ℝ) : IsDegreeOrbit A D (fun t => u (t + s)) := by
  intro t
  obtain ⟨q, hq, he, hd⟩ := hu (t + s)
  exact ⟨q, hq, he, HasDerivAt.comp_add_const t s hd⟩

theorem IsDegreeOrbit.add {D : ℕ} {u v : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) (hv : IsDegreeOrbit A D v) :
    IsDegreeOrbit A D (fun t => u t + v t) := by
  intro t
  obtain ⟨p, hp, he, hd⟩ := hu t
  obtain ⟨q, hq, he', hd'⟩ := hv t
  refine ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), ?_, ?_⟩
  · simpa only [map_add] using congrArg₂ (· + ·) he he'
  · simp only [map_add]
    exact hd.add hd'

theorem IsDegreeOrbit.smul {D : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) (c : ℝ) : IsDegreeOrbit A D (fun t => c • u t) := by
  intro t
  obtain ⟨q, hq, he, hd⟩ := hu t
  refine ⟨c • q, (totalDegree_smul_le c q).trans hq, ?_, ?_⟩
  · simpa only [map_smul] using congrArg (c • ·) he
  · simp only [map_smul]
    exact hd.const_smul c

theorem generator_one (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) :
    generator A 1 = 0 := by
  simp [generator, linearHeatDeriv]

theorem one_isDegreeOrbit (A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)) :
    IsDegreeOrbit (K := K) A 0 (fun _ => 1) := by
  intro t
  refine ⟨1, totalDegree_one.le, (map_one (evalAlg K)).symm, ?_⟩
  rw [generator_one, map_zero]
  exact hasDerivAt_const t (1 : C(K, ℝ))

private theorem exists_exponentialOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (w : E) :
    ∃ v : ℝ → E, v 0 = w ∧ ∀ t, HasDerivAt v (B (v t)) t := by
  refine ⟨fun t => exp (t • B) w, by simp, fun t => ?_⟩
  simpa using (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t w)

include hK in
private theorem exists_degreeOrbit (D : ℕ) (p : MvPolynomial κ ℝ) (hp : p.totalDegree ≤ D) :
    ∃ u : ℝ → C(K, ℝ), u 0 = evalAlg K p ∧ IsDegreeOrbit A D u := by
  let e := degreeEval K D
  let := FiniteDimensional.complete ℝ e.range
  let B : e.range →L[ℝ] e.range := restrictedGenerator hK D
  let w := e.rangeRestrict ⟨p, (mem_restrictTotalDegree κ D p).2 hp⟩
  obtain ⟨v, hv0, hd⟩ := exists_exponentialOrbit B w
  let u := fun t : ℝ => (v t : C(K, ℝ))
  refine ⟨u, ?_, ?_⟩
  · change (v 0 : C(K, ℝ)) = evalAlg K p
    rw [hv0]
    rfl
  intro t
  obtain ⟨q, hq⟩ := (v t).2
  have he : e.rangeRestrict q = v t := Subtype.ext hq
  refine ⟨q, (mem_restrictTotalDegree κ D q.1).1 q.2, hq.symm, ?_⟩
  have hval := e.range.subtypeL.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hderiv : e.range.subtypeL (B (v t)) = evalAlg K (generator A q) :=
    (congrArg (fun z : e.range => (B z : C(K, ℝ))) he.symm).trans
      (restrictedGenerator_apply hK D q)
  exact hderiv ▸ hval

private theorem map_orbit_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {t : ℝ} {z : ℝ → E} {d : E}
    (h : HasDerivAt z d t) : HasDerivAt (fun s => L (z s)) (L d) t :=
  L.hasFDerivAt.comp_hasDerivAt t h

private theorem linearODE_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (u v : ℝ → E)
    (hu : ∀ t, HasDerivAt u (B (u t)) t) (hv : ∀ t, HasDerivAt v (B (v t)) t)
    (h0 : u 0 = v 0) (t : ℝ) : u t = v t := by
  rw [exp_orbit_unique B u hu t, exp_orbit_unique B v hv t, h0]

include hK in
theorem degreeOrbit_unique {D : ℕ} {u v : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) (hv : IsDegreeOrbit A D v) (h0 : u 0 = v 0) : u = v := by
  let e := degreeEval K D
  let := FiniteDimensional.complete ℝ e.range
  let B : e.range →L[ℝ] e.range := restrictedGenerator hK D
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional e.range
  have hsolver (z : ℝ → C(K, ℝ)) (hz : IsDegreeOrbit A D z) (t : ℝ) :
      HasDerivAt (fun s => π (z s)) (B (π (z t))) t := by
    obtain ⟨q, hq, he, hd⟩ := hz t
    let q' : restrictTotalDegree κ ℝ D := ⟨q, (mem_restrictTotalDegree κ D q).2 hq⟩
    have hqt : π (z t) = e.rangeRestrict q' := by rw [he]; exact hπ (e.rangeRestrict q')
    have h := map_orbit_derivative (E := C(K, ℝ)) (F := e.range) (by exact π)
      (t := t) (z := z) (d := evalAlg K (generator A q)) (by exact hd)
    have hderiv : π (evalAlg K (generator A q)) = B (π (z t)) :=
      (congrArg π (restrictedGenerator_apply hK D q').symm).trans
        ((hπ (B (e.rangeRestrict q'))).trans (congrArg B hqt.symm))
    exact hderiv ▸ h
  have hrecover (z : ℝ → C(K, ℝ)) (hz : IsDegreeOrbit A D z) (t : ℝ) :
      (π (z t) : C(K, ℝ)) = z t := by
    obtain ⟨q, hq, he, _⟩ := hz t
    rw [he]
    exact congrArg Subtype.val (hπ (e.rangeRestrict ⟨q, (mem_restrictTotalDegree κ D q).2 hq⟩))
  funext t
  have heq : π (u t) = π (v t) := by
    exact linearODE_unique B (fun s => π (u s)) (fun s => π (v s))
      (by exact hsolver u hu) (by exact hsolver v hv) (congrArg π h0) t
  rw [← hrecover u hu t, ← hrecover v hv t, heq]

include hK in
private theorem orbit_upper_bound {D : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) {c : ℝ} (h0 : ∀ x, u 0 x ≤ c)
    (T : ℝ) (hT : 0 ≤ T) (x : K) : u T x ≤ c := by
  by_contra! hbad
  let ε := (u T x - c) / (T + 1)
  have hden : 0 < T + 1 := add_pos_of_nonneg_of_pos hT zero_lt_one
  have hε : 0 < ε := div_pos (sub_pos.2 hbad) hden
  have hεT : ε * T < u T x - c := by
    calc
      ε * T < ε * (T + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hε
      _ = u T x - c := div_mul_cancel₀ _ hden.ne'
  let f := fun z : ℝ × K => u z.1 z.2 - ε * z.1
  have hcont : Continuous f :=
    (continuous_eval.comp ((hu.continuous.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_const.mul continuous_fst)
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set K)
  have hxS : (T, x) ∈ S := ⟨⟨hT, le_rfl⟩, mem_univ _⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact S).exists_isMaxOn
    ⟨(T, x), hxS⟩ hcont.continuousOn
  have hc : c < f z := (lt_sub_comm.1 hεT).trans_le (hmax hxS)
  have hzt : 0 < z.1 := by
    refine (show 0 ≤ z.1 from hz.1.1).lt_of_ne ?_
    intro he
    have : f z ≤ c := by simpa [f, ← he] using h0 z.2
    exact (not_lt_of_ge this) hc
  obtain ⟨q, _, he, hd⟩ := hu z.1
  have hspace (y : K) : q.eval y.1 ≤ q.eval z.2.1 := by
    have h := hmax (show (z.1, y) ∈ S from ⟨hz.1, mem_univ _⟩)
    change u z.1 y - ε * z.1 ≤ u z.1 z.2 - ε * z.1 at h
    simpa [he, linearHeatEval] using (sub_le_sub_iff_right _).1 h
  have hneg : (evalAlg K (generator A q)) z.2 - ε < 0 := by
    simpa [evalAlg_apply, linearHeatEval] using
      (sub_neg.2 ((generator_nonpos hK q z.2 hspace).trans_lt hε))
  have htime : IsMaxOn (fun t : ℝ => u t z.2 - ε * t) (Icc 0 T) z.1 :=
    fun _ ht => hmax (show (_, z.2) ∈ S from ⟨ht, mem_univ _⟩)
  have hd_eval := (ContinuousMap.evalCLM ℝ (M := ℝ) z.2).hasFDerivAt.comp_hasDerivAt z.1 hd
  have hd_time := hd_eval.sub ((hasDerivAt_id z.1).const_mul ε)
  have hcone := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (0 : ℝ) T).segment_subset hz.1 (show 0 ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT⟩))
  have hn := htime.isLocalMaxOn.hasFDerivWithinAt_nonpos hd_time.hasFDerivAt.hasFDerivWithinAt hcone
  have hn' : (0 - z.1) * ((evalAlg K (generator A q)) z.2 - ε) ≤ 0 := by
    simpa [ContinuousMap.evalCLM, smul_eq_mul] using hn
  exact (not_lt_of_ge hn') (mul_pos_of_neg_of_neg (sub_neg.2 hzt) hneg)

include hK in
private theorem orbit_neg_upper_bound {D : ℕ} {u : ℝ → C(K, ℝ)}
    (hu : IsDegreeOrbit A D u) {c : ℝ} (h0 : ∀ x, -(u 0 x) ≤ c)
    (T : ℝ) (hT : 0 ≤ T) (x : K) : -(u T x) ≤ c := by
  have h := orbit_upper_bound hK (hu.smul (-1)) (c := c) (by simpa using h0) T hT x
  simpa using h

include hK in
private theorem orbit_norm_le {D : ℕ} {u : ℝ → C(K, ℝ)} (hu : IsDegreeOrbit A D u)
    (T : ℝ) (hT : 0 ≤ T) : ‖u T‖ ≤ ‖u 0‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro x
  simp only [Real.norm_eq_abs, abs_le]
  refine ⟨?_, orbit_upper_bound hK hu (fun y => ?_) T hT x⟩
  · have h := orbit_neg_upper_bound hK hu (c := ‖u 0‖)
      (fun y => (neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm (u 0) y)) T hT x
    simpa only [neg_neg] using neg_le_neg h
  · exact (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (u 0) y)

include hK in
theorem exists_contractive_degreeOrbit (D : ℕ) (p : MvPolynomial κ ℝ)
    (hp : p.totalDegree ≤ D) :
    ∃ u : ℝ → C(K, ℝ), u 0 = evalAlg K p ∧ IsDegreeOrbit A D u ∧
      (∀ t, 0 ≤ t → ‖u t‖ ≤ ‖evalAlg K p‖) ∧
      ((∀ x : K, 0 ≤ p.eval x.1) → ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x) := by
  obtain ⟨u, h0, hu⟩ := exists_degreeOrbit hK D p hp
  refine ⟨u, h0, hu, fun t ht => h0 ▸ orbit_norm_le hK hu t ht, ?_⟩
  intro hp' t ht x
  have h := orbit_neg_upper_bound hK hu (c := 0) (by simpa [h0, linearHeatEval] using hp') t ht x
  exact neg_nonpos.1 h

end PolynomialHeat

theorem LinearPolynomialFlow.proof : LinearPolynomialFlow.Stmt := by
  intro κ τ _ _ _ K A hcompact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  intro hK D p hp
  obtain ⟨u, h0, hu, hn, hpos⟩ := PolynomialHeat.exists_contractive_degreeOrbit hK D p hp
  refine ⟨u, ⟨by simpa using h0, ?_, by simpa using hn, hpos⟩, ?_⟩
  · intro t
    obtain ⟨q, hq, hval, hd⟩ := hu t
    refine ⟨q, hq, by simpa using hval, ?_⟩
    simpa only [PolynomialHeat.evalAlg_apply, PolynomialHeat.generator_apply] using hd
  · intro v hv
    apply PolynomialHeat.degreeOrbit_unique hK (D := D) (u := v) (v := u)
    · intro t
      obtain ⟨q, hq, hval, hd⟩ := hv.2.1 t
      refine ⟨q, hq, by simpa using hval, ?_⟩
      simpa only [PolynomialHeat.evalAlg_apply, PolynomialHeat.generator_apply] using hd
    · exact hu
    · simpa using hv.1.trans (by simpa using h0.symm)

end

end SigmaModel.Bg

