module

public import SigmaModel.Proofs.Step.Orbit.Taylor
public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Even Taylor expansion at alignment, including the differentiated remainder (L1859–L1863). -/

public section

namespace SigmaModel.Orbit

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every odd derivative of an even germ vanishes at its center. -/
theorem even_odd_jet_zero {f : E → F} {j : ℕ}
    (hf : ContDiffAt ℝ j f 0) (he : (fun x => f (-x)) =ᶠ[𝓝 0] f) (hj : Odd j) :
    iteratedFDeriv ℝ j f 0 = 0 := by
  ext v
  change iteratedFDeriv ℝ j f 0 v = 0
  have he' : (fun x => f ((-1 : ℝ) • x)) =ᶠ[𝓝 0] f := by simpa using he
  have h := ObsJets.iterated_smul_precomp (-1) hf v
  rw [(he'.iteratedFDeriv ℝ j).eq_of_nhds, hj.neg_one_pow, neg_one_smul] at h
  have hzero : (2 : ℝ) • iteratedFDeriv ℝ j f 0 v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    simp
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem quadratic_second (B : E [×2]→L[ℝ] F)
    (hB : ∀ (v : Fin 2 → E) (σ : Equiv.Perm (Fin 2)), B (v ∘ σ) = B v) :
    ∀ x, iteratedFDeriv ℝ 2 (fun z => (1 / 2 : ℝ) • B (fun _ => z)) x = B := by
  intro x
  have hs : ContDiff ℝ 2 (fun z => B (fun _ => z)) :=
    B.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  ext v
  change iteratedFDeriv ℝ 2 ((1 / 2 : ℝ) • fun z => B (fun _ => z)) x v = B v
  rw [iteratedFDeriv_const_smul_apply hs.contDiffAt, _root_.smul_apply,
    ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have he (σ : Equiv.Perm (Fin 2)) : B (fun i => v (σ i)) = B v := hB v σ
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [show Nat.factorial 2 = 2 by decide, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The quadratic Taylor remainder of an even germ has the expected fourth-order jet
bound along each segment in its domain. -/
theorem even_quadratic_remainder {f : E → F} {S : Set E} {B : ℝ}
    (hS : ∀ z ∈ S, segment ℝ 0 z ⊆ S) (h0S : (0 : E) ∈ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ 4 f z) (hB : 0 ≤ B)
    (hb : ∀ z ∈ S, ‖iteratedFDeriv ℝ 4 f z‖ ≤ B)
    (h0 : f 0 = 0) (he : (fun x => f (-x)) =ᶠ[𝓝 0] f)
    (hsym : ∀ (v : Fin 2 → E) (σ : Equiv.Perm (Fin 2)),
      iteratedFDeriv ℝ 2 f 0 (v ∘ σ) = iteratedFDeriv ℝ 2 f 0 v) :
    let R := fun z => f z - (1 / 2 : ℝ) • iteratedFDeriv ℝ 2 f 0 (fun _ => z)
    ∀ j ≤ 4, ∀ z ∈ S, ‖iteratedFDeriv ℝ j R z‖ ≤ B * ‖z‖ ^ (4 - j) := by
  let H := iteratedFDeriv ℝ 2 f 0
  let Q := fun z => (1 / 2 : ℝ) • H (fun _ => z)
  have hQ : ContDiff ℝ 4 Q :=
    (H.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)).const_smul _
  have h2 : iteratedFDeriv ℝ 2 Q = fun _ => H := funext (quadratic_second H hsym)
  have h3 : iteratedFDeriv ℝ 3 Q = 0 := by
    funext z
    apply norm_eq_zero.mp
    rw [← norm_fderiv_iteratedFDeriv, h2, fderiv_const_apply]
    exact ContinuousLinearMap.opNorm_zero
  have h4 (z : E) : iteratedFDeriv ℝ 4 Q z = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_fderiv_iteratedFDeriv, h3, fderiv_zero, Pi.zero_apply]
    exact ContinuousLinearMap.opNorm_zero
  have hQeven (z : E) : Q (-z) = Q z := by
    have hz : (fun _ : Fin 2 => -z) = fun _ : Fin 2 => (-1 : ℝ) • z := by simp
    simp [Q, hz, H.map_smul_univ]
  let R := f - Q
  have hR (z : E) (hz : z ∈ S) : ContDiffAt ℝ 4 R z := (hf z hz).sub hQ.contDiffAt
  have hReven : (fun z => R (-z)) =ᶠ[𝓝 0] R := by
    filter_upwards [he] with z hz
    simp only [R, Pi.sub_apply, hz, hQeven]
  have hRzero (j : ℕ) (hj : j < 4) : iteratedFDeriv ℝ j R 0 = 0 := by
    have hrj := (hR 0 h0S).of_le (show (j : WithTop ℕ∞) ≤ 4 by exact_mod_cast hj.le)
    interval_cases j
    · ext v
      have hzH : H (fun _ : Fin 2 => (0 : E)) = 0 :=
        H.map_coord_zero (m := fun _ => 0) (0 : Fin 2) rfl
      simp [R, Q, h0, iteratedFDeriv_zero_apply, hzH]
    · exact even_odd_jet_zero hrj hReven (by decide)
    · rw [iteratedFDeriv_sub_apply ((hf 0 h0S).of_le (by norm_num))
        (hQ.contDiffAt.of_le (by norm_num)), h2]
      simp [H]
    · exact even_odd_jet_zero hrj hReven (by decide)
  have hRb (z : E) (hz : z ∈ S) : ‖iteratedFDeriv ℝ 4 R z‖ ≤ B := by
    rw [iteratedFDeriv_sub_apply (hf z hz) hQ.contDiffAt, h4, sub_zero]
    exact hb z hz
  exact vanishing_jet_bound hS hR hB hRb hRzero

end SigmaModel.Orbit
