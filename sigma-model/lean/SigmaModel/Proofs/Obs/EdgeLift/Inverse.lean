module

public import SigmaModel.Proofs.Obs.EdgeLift.Geometry
public import SigmaModel.Proofs.Bg.Kernels.Resolvent.CombesThomas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential inverse of the preliminary lift (EdgeLift, L871)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Bg.Resolvent
open scoped Matrix

private theorem exp_lattice_summable (t : ℝ) (ht : 0 < t) :
    Summable fun x : Lattice => Real.exp (-t * euclNorm x) := by
  let f (n : ℤ) := Real.exp (-(t / 2) * |(n : ℝ)|)
  have hg : Summable (fun n : ℕ => Real.exp (-(t / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [f, ← Real.exp_nat_mul, mul_comm (-(t / 2))] using hg
  have hp := hf.mul_of_nonneg hf (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have he := ((finTwoArrowEquiv ℤ).summable_iff
    (f := fun p : ℤ × ℤ => f p.1 * f p.2)).mpr hp
  have hh : Summable fun x : Lattice => Real.exp (-(t / 2) * latticeSize x) := by
    simpa [Function.comp_def, f, finTwoArrowEquiv, latticeSize, Fin.sum_univ_two,
      mul_add, Real.exp_add] using he
  exact hh.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun x =>
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (size_le_two_euclNorm x) ht.le])

private def edgeTranslate (x : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  (Equiv.addLeft x).prodCongr (Equiv.refl _)

private theorem translate_edgeKer (β : EdgeCoef) (x : Lattice) (e f : EdgeOf Lattice) :
    edgeKer β (edgeTranslate x e) (edgeTranslate x f) = edgeKer β e f := by
  simp [edgeKer, edgeTranslate]

private theorem exp_edge_summable (t : ℝ) (ht : 0 < t) (e : EdgeOf Lattice) :
    Summable fun f : EdgeOf Lattice => Real.exp (-t * euclNorm (e.1 - f.1)) := by
  have h := exp_lattice_summable t ht
  have hp := h.mul_of_nonneg (hasSum_fintype (fun _ : Fin 2 => (1 : ℝ))).summable
    (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
  have he := (edgeTranslate (-e.1)).summable_iff.mpr hp
  have hEq (f : EdgeOf Lattice) : euclNorm ((edgeTranslate (-e.1) f).1) =
      euclNorm (e.1 - f.1) := by
    have hsub : (edgeTranslate (-e.1) f).1 = -(e.1 - f.1) := by
      simp [edgeTranslate, sub_eq_add_neg, add_comm]
    rw [hsub, euclNorm_neg]
  simpa only [Function.comp_def, mul_one, hEq] using he

private theorem complex_coercive {β : EdgeCoef} {c : ℝ} (hβ : EdgeLower β c)
    (S : Finset (EdgeOf Lattice)) :
    IsKernelCoercive (Matrix.of fun e f : S => (edgeKer β e f : ℂ)) c := by
  intro v
  classical
  let u (e : EdgeOf Lattice) := if he : e ∈ S then (v ⟨e, he⟩).re else 0
  let w (e : EdgeOf Lattice) := if he : e ∈ S then (v ⟨e, he⟩).im else 0
  have hu (e : S) : u e = (v e).re := by simp [u, e.property]
  have hw (e : S) : w e = (v e).im := by simp [w, e.property]
  have h₁ := hβ S u
  have h₂ := hβ S w
  simp only [← Finset.sum_coe_sort S] at h₁ h₂
  simp only [hu] at h₁
  simp only [hw] at h₂
  have he (e f : S) : (star (v e) * ((edgeKer β e f : ℂ) * v f)).re =
      (v e).re * edgeKer β e f * (v f).re + (v e).im * edgeKer β e f * (v f).im := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, he,
    Finset.sum_add_distrib, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two]
  linarith

theorem exists_edge_inverse (a M γ : ℝ) (ha : 0 < a) (hM : 0 < M) (hγ : 0 < γ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ β : EdgeCoef, β.DistLe 0 a M → EdgeLower β γ →
        ∃ β' : EdgeCoef, β'.DistLe 0 c B ∧ kerMul (edgeKer β) (edgeKer β') = kerOne := by
  classical
  let _ : PseudoMetricSpace (EdgeOf Lattice) :=
    PseudoMetricSpace.induced (fun e => latticePoint e.1) inferInstance
  have hdist (e f : EdgeOf Lattice) : dist e f = euclNorm (e.1 - f.1) :=
    (dist_eq_norm _ _).trans (norm_latticePoint e.1 f.1)
  let κ := ∑' f : EdgeOf Lattice, Real.exp (-(a / 4) * euclNorm f.1)
  have hκ : 0 ≤ κ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hball (e : EdgeOf Lattice) :
      Summable (fun f => Real.exp (-(a / 4) * dist e f)) ∧
      (∑' f, Real.exp (-(a / 4) * dist e f)) ≤ κ := by
    constructor
    · simp_rw [hdist]
      exact exp_edge_summable (a / 4) (by positivity) e
    · rw [← (edgeTranslate e.1).tsum_eq]
      apply le_of_eq
      refine tsum_congr fun f => ?_
      rw [hdist]
      have hx : e.1 - (edgeTranslate e.1 f).1 = -f.1 := by
        change e.1 - (e.1 + f.1) = -f.1
        abel
      rw [hx, euclNorm_neg]
  have hCT := LatticeCombesThomas.proof M a γ κ hM.le ha hγ hκ
  have hrate := (CombesThomas.proof M a γ κ hM.le ha hγ hκ).1
  let r := combesThomasRate M a γ κ
  let c := r / 2
  have hc : 0 < c := half_pos hrate
  let B := 1 + 4 * (2 * γ⁻¹) * ∑' x : Lattice, Real.exp (-c * euclNorm x)
  have hB : 0 < B := by
    have h : 0 ≤ ∑' x : Lattice, Real.exp (-c * euclNorm x) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    unfold B
    positivity
  refine ⟨c, B, hc, hB, ?_⟩
  intro β hb hlow
  let A (e f : EdgeOf Lattice) : ℂ := (edgeKer β e f : ℂ)
  have hAt (e f : EdgeOf Lattice) :
      ‖A e f‖ ≤ M * Real.exp (-a * dist e f) := by
    have he := hb {f.1 - e.1}
    simp only [Finset.sum_singleton, Pi.zero_apply, sub_zero] at he
    have hcol : |β (f.1 - e.1) e.2 f.2| ≤ ∑ j, |β (f.1 - e.1) e.2 j| :=
      Finset.single_le_sum (f := fun j => |β (f.1 - e.1) e.2 j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ f.2)
    have hterm : |β (f.1 - e.1) e.2 f.2| ≤ ∑ i, ∑ j, |β (f.1 - e.1) i j| :=
      hcol.trans (Finset.single_le_sum (f := fun i => ∑ j, |β (f.1 - e.1) i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e.2))
    simp only [A, edgeKer, Complex.norm_real, Real.norm_eq_abs, hdist]
    rw [show e.1 - f.1 = -(f.1 - e.1) by abel, euclNorm_neg, neg_mul, Real.exp_neg,
      ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr
      ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le).trans he))
  obtain ⟨G, hG, hAG, _, hunique⟩ := hCT (EdgeOf Lattice) A hAt hball
    (complex_coercive hlow) 0 le_rfl
  simp only [add_zero, Complex.ofReal_zero, zero_mul] at hG hAG hunique
  have hs (ε : ℝ) (hε : 0 < ε) (e : EdgeOf Lattice) :
      Summable fun f => Real.exp (-ε * dist e f) := by
    simp_rw [hdist]
    exact exp_edge_summable ε hε e
  have hbound (e f) : ‖G e f‖ ≤ 2 * γ⁻¹ := (hG e f).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) dist_nonneg)))
  have hshift (x : Lattice) :
      (fun e f => G (edgeTranslate x e) (edgeTranslate x f)) = G := by
    refine hunique hs _ (2 * γ⁻¹) (fun e f => hbound _ _) (fun e f => ?_)
    have h := (hAG (edgeTranslate x e) (edgeTranslate x f)).2
    rw [← (edgeTranslate x).tsum_eq] at h
    simpa only [Function.comp_def, A, translate_edgeKer, Equiv.apply_eq_iff_eq] using h
  let β' : EdgeCoef := fun z i j => (G (0, i) (z, j)).re
  refine ⟨β', ?_, ?_⟩
  · have hpt (z : Lattice) (i j : Fin 2) :
        |β' z i j| ≤ 2 * γ⁻¹ * Real.exp (-r * euclNorm z) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      simpa [hdist, zero_sub, euclNorm_neg] using hG (0, i) (z, j)
    intro S
    simp only [Pi.zero_apply, sub_zero]
    have hterm (z : Lattice) : Real.exp (c * euclNorm z) * (∑ i, ∑ j, |β' z i j|) ≤
        (4 * (2 * γ⁻¹)) * Real.exp (-c * euclNorm z) := by
      have he := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
        Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => hpt z i j
      calc
        _ ≤ Real.exp (c * euclNorm z) * (4 * (2 * γ⁻¹ * Real.exp (-r * euclNorm z))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          norm_num [Fin.sum_univ_two, ← mul_assoc] at he ⊢
          exact he
        _ = (4 * (2 * γ⁻¹)) * Real.exp (-c * euclNorm z) := by
          rw [show Real.exp (c * euclNorm z) * (4 * (2 * γ⁻¹ * Real.exp (-r * euclNorm z))) =
            (4 * (2 * γ⁻¹)) * (Real.exp (c * euclNorm z) * Real.exp (-r * euclNorm z)) by ring,
            ← Real.exp_add]
          congr 2
          dsimp [c]
          ring
    refine (Finset.sum_le_sum (fun z _ => hterm z)).trans ?_
    have hsum := ((exp_lattice_summable c hc).mul_left (4 * (2 * γ⁻¹))).sum_le_tsum S
      fun _ _ => by positivity
    rw [tsum_mul_left] at hsum
    exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  · ext e f
    have hβ' (g h : EdgeOf Lattice) : edgeKer β' g h = (G g h).re := by
      have hT := congrFun (congrFun (hshift g.1) (0, g.2)) (h.1 - g.1, h.2)
      simpa [edgeTranslate, β', edgeKer, add_sub_cancel] using congrArg Complex.re hT.symm
    unfold kerMul kerOne
    simp_rw [hβ']
    have habs := Summable.of_norm (hAG e f).1
    have h := congrArg Complex.re (hAG e f).2
    change Complex.reCLM (∑' y, A e y * G y f) = _ at h
    -- Rewrite the real part of the complex convolution.
    rw [Complex.reCLM.map_tsum habs] at h
    by_cases hef : e = f <;> simpa [A, Complex.re_ofReal_mul, hef] using h

end SigmaModel.ObsEdgeLift
