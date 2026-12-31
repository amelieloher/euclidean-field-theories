module

public import SigmaModel.Proofs.Bg.Oper.Wave.Graph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A bounded commutator estimate for first-order waves (L7429–L7435)

The weak commutator identity on the generator graph suffices for Duhamel's formula.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Interval Topology

namespace SigmaModel.WaveMoved

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "pair" => WithLp.toLp 2

/-- Strongly continuous isometric operators also act continuously on a varying vector. -/
theorem continuous_orbit_apply {U : ℝ → V →L[ℂ] V}
    (hi : ∀ t, Isometry (U t)) (hc : ∀ v, Continuous fun t => U t v)
    {a : ℝ → ℝ} (ha : Continuous a) {b : ℝ → V} (hb : Continuous b) :
    Continuous fun s => U (a s) (b s) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h₁⟩ := Metric.continuousAt_iff.mp hb.continuousAt (ε / 2) (by positivity)
  obtain ⟨δ', hδ', h₂⟩ := Metric.continuousAt_iff.mp
    ((hc (b s)).comp ha).continuousAt (ε / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun r hr => ?_⟩
  refine (dist_triangle _ (U (a r) (b s)) _).trans_lt ?_
  rw [(hi (a r)).dist_eq]
  have hb' := h₁ (lt_of_lt_of_le hr (min_le_left _ _))
  have hu' := h₂ (lt_of_lt_of_le hr (min_le_right _ _))
  exact (add_lt_add hb' hu').trans_le (by ring_nf; rfl)

/-- A strongly continuous unitary group with the graph derivative preserves the graph. -/
theorem preserves_graph
    {K : Submodule ℂ (WithLp 2 (V × V))}
    (hself : ∀ x y, pair (x, y) ∈ K ↔ Bg.GraphAdjoint K x y)
    {U : ℝ → V →L[ℂ] V} (hzero : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hiso : ∀ t, Isometry (U t))
    (hd : ∀ x y, pair (x, y) ∈ K → ∀ t,
      HasDerivAt (fun s => U s x) (Complex.I • U t y) t)
    {x y : V} (hxy : pair (x, y) ∈ K) (t : ℝ) :
    pair (U t x, U t y) ∈ K := by
  apply (hself _ _).mpr
  intro p hp
  have hpair : (fun s : ℝ => ⟪U (s + t) x, U s p.fst⟫_ℂ) =
      fun _ => ⟪U t x, p.fst⟫_ℂ := by
    funext s
    rw [hadd s t, mul_apply_eq_comp]
    let L : V →ₗᵢ[ℂ] V := ⟨(U s).toLinearMap,
      (hiso s).norm_map_of_map_zero (map_zero _)⟩
    exact L.inner_map_map _ _
  have hshift := HasDerivAt.comp_add_const 0 t (hd x y hxy (0 + t))
  have h := hshift.inner ℂ (hd p.fst p.snd hp 0)
  rw [hpair] at h
  have he := h.unique (hasDerivAt_const 0 ⟪U t x, p.fst⟫_ℂ)
  simp only [zero_add, hzero, one_apply_eq_self, inner_smul_right, inner_smul_left,
    Complex.conj_I, neg_mul, ← sub_eq_add_neg, ← mul_sub] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm

private theorem inner_shift {U : ℝ → V →L[ℂ] V} (hz : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hi : ∀ t, Isometry (U t))
    (s t : ℝ) (v w : V) : ⟪U (s - t) v, w⟫_ℂ = ⟪v, U (t - s) w⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(U (t - s)).toLinearMap,
    (hi (t - s)).norm_map_of_map_zero (map_zero _)⟩
  have he := L.inner_map_map (U (s - t) v) w
  change ⟪U (t - s) (U (s - t) v), U (t - s) w⟫_ℂ = _ at he
  have h : U (t - s) (U (s - t) v) = U 0 v := by
    change (U (t - s) * U (s - t)) v = U 0 v
    rw [← hadd, show t - s + (s - t) = 0 by ring]
  rw [h] at he
  simpa [hz] using he.symm

variable [CompleteSpace V]

private theorem duhamel_core
    {K : Submodule ℂ (WithLp 2 (V × V))}
    (hK : Dense {x : V | ∃ y, pair (x, y) ∈ K})
    (hself : ∀ x y, pair (x, y) ∈ K ↔ Bg.GraphAdjoint K x y)
    {U : ℝ → V →L[ℂ] V} (hzero : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hi : ∀ t, Isometry (U t))
    (hc : ∀ v, Continuous fun t => U t v)
    (hd : ∀ x y, pair (x, y) ∈ K → ∀ t,
      HasDerivAt (fun s => U s x) (Complex.I • U t y) t)
    (P B : V →L[ℂ] V)
    (hcomm : ∀ x y v w, pair (x, y) ∈ K → pair (v, w) ∈ K →
      ⟪v, P y⟫_ℂ - ⟪w, P x⟫_ℂ = ⟪v, B x⟫_ℂ)
    {x y : V} (hxy : pair (x, y) ∈ K) (t : ℝ) :
    P (U t x) - U t (P x) = Complex.I • ∫ s in 0..t, U (t - s) (B (U s x)) := by
  let g (s : ℝ) := U (t - s) (B (U s x))
  have hg : Continuous g := continuous_orbit_apply hi hc
    (continuous_const.sub continuous_id) (B.continuous.comp (hc x))
  apply sub_eq_zero.mp
  apply hK.eq_zero_of_inner_left ℂ
  rintro v ⟨w, hvw⟩
  have he (s : ℝ) : HasDerivAt (fun r => ⟪U (r - t) v, P (U r x)⟫_ℂ)
      (Complex.I * ⟪v, g s⟫_ℂ) s := by
    have h₁ := HasDerivAt.comp_add_const s (-t) (hd v w hvw (s - t))
    have h₂ := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd x y hxy s)
    have h := h₁.inner ℂ h₂
    have h' := hcomm _ _ _ _
      (preserves_graph hself hzero hadd hi hd hxy s)
      (preserves_graph hself hzero hadd hi hd hvw (s - t))
    simp only [sub_eq_add_neg] at h ⊢
    change HasDerivAt (fun r => ⟪U (r + -t) v, P (U r x)⟫_ℂ)
      (⟪U (s + -t) v, P (Complex.I • U s y)⟫_ℂ +
        ⟪Complex.I • U (s + -t) w, P (U s x)⟫_ℂ) s at h
    simp only [map_smul, inner_smul_right, inner_smul_left, Complex.conj_I,
      neg_mul, ← sub_eq_add_neg, ← mul_sub] at h
    rw [h'] at h
    change HasDerivAt _ (Complex.I * ⟪v, U (t - s) (B (U s x))⟫_ℂ) s
    rw [← inner_shift hzero hadd hi]
    exact h
  have hcont : Continuous (fun s => Complex.I * ⟪v, g s⟫_ℂ) :=
    continuous_const.mul ((innerSL ℂ v).continuous.comp hg)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => he s) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  change Complex.I * (∫ s in 0..t, (innerSL ℂ v) (g s)) = _ at hint
  rw [(innerSL ℂ v).intervalIntegral_comp_comm (hg.intervalIntegrable _ _)] at hint
  simp only [sub_self, hzero, one_apply_eq_self] at hint
  have hshift := inner_shift hzero hadd hi 0 t v (P x)
  simp only [sub_zero] at hshift
  rw [hshift] at hint
  have hzero' : ⟪v, P (U t x) - U t (P x) -
      Complex.I • ∫ s in 0..t, g s⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, ← hint]
    simp
  rw [← inner_conj_symm, hzero', map_zero]

/-- Duhamel's identity for the commutator of an isometric wave and a bounded operator.
The commutator hypothesis need only be tested against pairs in the generator graph. -/
theorem weak_duhamel
    {K : Submodule ℂ (WithLp 2 (V × V))}
    (hK : Dense {x : V | ∃ y, pair (x, y) ∈ K})
    (hself : ∀ x y, pair (x, y) ∈ K ↔ Bg.GraphAdjoint K x y)
    {U : ℝ → V →L[ℂ] V} (hzero : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hi : ∀ t, Isometry (U t))
    (hc : ∀ v, Continuous fun t => U t v)
    (hd : ∀ x y, pair (x, y) ∈ K → ∀ t,
      HasDerivAt (fun s => U s x) (Complex.I • U t y) t)
    (P B : V →L[ℂ] V)
    (hcomm : ∀ x y v w, pair (x, y) ∈ K → pair (v, w) ∈ K →
      ⟪v, P y⟫_ℂ - ⟪w, P x⟫_ℂ = ⟪v, B x⟫_ℂ)
    (x : V) (t : ℝ) :
    P (U t x) - U t (P x) = Complex.I • ∫ s in 0..t, U (t - s) (B (U s x)) := by
  let g (x : V) (s : ℝ) := U (t - s) (B (U s x))
  have hg (x : V) : Continuous (g x) := continuous_orbit_apply hi hc
    (continuous_const.sub continuous_id) (B.continuous.comp (hc x))
  let L : V →ₗ[ℂ] V :=
    { toFun := fun x => ∫ s in 0..t, g x s
      map_add' := fun a b => by
        simp only [g, map_add, intervalIntegral.integral_add
          ((hg a).intervalIntegrable _ _) ((hg b).intervalIntegrable _ _)]
      map_smul' := fun c a => by
        simp only [g, map_smul, intervalIntegral.integral_smul, RingHom.id_apply] }
  have hL (a : V) : ‖L a‖ ≤ (‖B‖ * |t|) * ‖a‖ := by
    change ‖∫ s in 0..t, g a s‖ ≤ _
    calc
      _ ≤ (‖B‖ * ‖a‖) * |t - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s _
        dsimp [g]
        rw [(hi _).norm_map_of_map_zero (map_zero _)]
        exact (B.le_opNorm _).trans_eq
          (congrArg (fun v : ℝ => ‖B‖ * v) ((hi _).norm_map_of_map_zero (map_zero _) _))
      _ = _ := by rw [sub_zero]; ring
  let T := L.mkContinuous _ hL
  have he : (fun x => P (U t x) - U t (P x)) = fun x => Complex.I • T x := by
    apply Continuous.ext_on hK
      ((P.continuous.comp (U t).continuous).sub ((U t).continuous.comp P.continuous))
      (continuous_const.smul T.continuous)
    rintro a ⟨b, hab⟩
    exact duhamel_core hK hself hzero hadd hi hc hd P B hcomm hab t
  exact congrFun he x

end SigmaModel.WaveMoved
