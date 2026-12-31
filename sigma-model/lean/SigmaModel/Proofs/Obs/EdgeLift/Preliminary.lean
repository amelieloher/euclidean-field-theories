module

public import SigmaModel.Proofs.Obs.EdgeLift.AtZero
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Preliminary analytic matrix for EdgeLift (L869, L6793–L6797)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg
open scoped Matrix

abbrev EdgeMatrix := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def phase (p : Momentum) (i : Fin 2) : ℂ :=
  Complex.exp (Complex.I * p i)

noncomputable def backward (p : Momentum) (i : Fin 2) : ℂ := phase (-p) i - 1

noncomputable def compression (A : EdgeMatrix) (p : Momentum) : ℂ :=
  ∑ i, ∑ j, backward p i * A i j * forward p j

theorem strip_mul {a B C : ℝ} {f g : Momentum → ℂ}
    (hf : StripSymbol a B f) (hg : StripSymbol a C g) :
    StripSymbol a (B * C) (fun p => f p * g p) :=
  ⟨fun i p => by dsimp only; rw [hf.1 i p, hg.1 i p], hf.2.1.mul hg.2.1,
    fun p hp => by
      change ‖f p * g p‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hf.2.2 p hp) (hg.2.2 p hp)
        (norm_nonneg _) ((norm_nonneg _).trans (hf.2.2 p hp))⟩

theorem strip_constant (a : ℝ) (z : ℂ) : StripSymbol a ‖z‖ (fun _ => z) :=
  ⟨fun _ _ => rfl, differentiableOn_const _, fun _ _ => le_rfl⟩

theorem strip_neg {a B : ℝ} {f : Momentum → ℂ} (h : StripSymbol a B f) :
    StripSymbol a B (fun p => -f p) :=
  ⟨fun i p => congrArg Neg.neg (h.1 i p), h.2.1.neg,
    fun p hp => by simpa only [norm_neg] using h.2.2 p hp⟩

theorem strip_phase (a : ℝ) (i : Fin 2) :
    StripSymbol a (Real.exp a) (fun p => phase p i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j p
    by_cases h : i = j
    · subst j
      simp only [phase, Function.update_self, mul_add]
      rw [mul_comm Complex.I (↑(2 * Real.pi) : ℂ)]
      push_cast
      rw [Complex.exp_periodic]
    · simp [phase, Function.update_of_ne h]
  · apply Differentiable.differentiableOn
    unfold phase
    fun_prop
  · intro p hp
    change ‖Complex.exp (Complex.I * p i)‖ ≤ _
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]
    exact (neg_le_abs _).trans (hp i).le

theorem backward_phase (p : Momentum) (i : Fin 2) :
    backward p i * (-phase p i) = forward p i := by
  unfold backward phase forward
  simp only [Pi.neg_apply, mul_neg]
  have h := Complex.exp_add (-(Complex.I * p i)) (Complex.I * p i)
  rw [neg_add_cancel, Complex.exp_zero] at h
  linear_combination h

private noncomputable def symEntry (g : Fin 2 → Fin 2 → Momentum → ℂ) (p : Momentum)
    (i j : Fin 2) : ℂ := (1 / 2 : ℂ) * (g i j p + g j i p)

private theorem symEntry_bound {a B : ℝ} {g : Fin 2 → Fin 2 → Momentum → ℂ}
    (hg : ∀ i j, StripSymbol a B (g i j)) (i j : Fin 2) :
    StripSymbol a B (fun p => symEntry g p i j) := by
  have h := strip_mul (strip_constant a (1 / 2 : ℂ)) (strip_add (hg i j) (hg j i))
  have he : ‖(1 / 2 : ℂ)‖ * (B + B) = B := by
    norm_num [norm_div]
    ring
  simpa only [symEntry, he] using h

private theorem symEntry_difference {a B : ℝ}
    {g h : Fin 2 → Fin 2 → Momentum → ℂ}
    (hh : ∀ i j, StripSymbol a B (fun p => g i j p - h i j p)) (i j : Fin 2) :
    StripSymbol a B (fun p => symEntry g p i j - symEntry h p i j) := by
  convert symEntry_bound hh i j using 1
  ext p
  unfold symEntry
  ring

private theorem symEntry_compress (g : Fin 2 → Fin 2 → Momentum → ℂ) (p : Momentum) :
    (∑ i, ∑ j, forward p i * forward p j * symEntry g p i j) =
      ∑ i, ∑ j, forward p i * forward p j * g i j p := by
  simp only [Fin.sum_univ_two, symEntry]
  ring

private noncomputable def toEdge (g : Fin 2 → Fin 2 → Momentum → ℂ) (p : Momentum) : EdgeMatrix :=
  Matrix.of fun i j => -phase p i * symEntry g p i j

private theorem compress_toEdge (g : Fin 2 → Fin 2 → Momentum → ℂ) (p : Momentum) :
    compression (toEdge g p) p = ∑ i, ∑ j, forward p i * forward p j * g i j p := by
  rw [← symEntry_compress g p]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change backward p i * (-phase p i * symEntry g p i j) * forward p j = _
  rw [← mul_assoc (backward p i), backward_phase]
  ring

theorem exists_preliminary (a : ℝ) (ha : 0 < a) :
    ∃ (A : (Momentum → ℂ) → Momentum → EdgeMatrix) (b C : ℝ), 0 < b ∧ b < a ∧ 0 < C ∧
      (∀ B Q f, 0 ≤ B → StripSymbol a B f → QuarticAtZero f Q →
        (∀ i j, StripSymbol b (C * B) (fun p => A f p i j)) ∧
        A f 0 = 0 ∧ ∀ p ∈ momentumStrip b, compression (A f p) p = f p) ∧
      ∀ M N t f g, 0 ≤ M → 0 ≤ N → 0 ≤ t →
        StripSymbol a M f → StripSymbol a N g → StripSymbol a t (fun p => f p - g p) →
        ∀ i j, StripSymbol b (C * t) (fun p => A f p i j - A g p i j) := by
  let d := a / 2
  let b := d / 2
  have hd : 0 < d := half_pos ha
  have hb : 0 < b := half_pos hd
  have hda : d < a := by dsimp [d]; linarith
  have hbd : b < d := by dsimp [b]; linarith
  obtain ⟨D, C, hC, hD, hdiffD⟩ := exists_divisionPair a d hd hda
  obtain ⟨E, K, hK, hE, hdiffE⟩ := exists_divisionPair d b hb hbd
  let G (f : Momentum → ℂ) (i j : Fin 2) := E (D f i) j
  refine ⟨fun f => toEdge (G f), b, Real.exp b * (K * C),
    hb, hbd.trans hda, by positivity, ?_, ?_⟩
  · intro B Q f hB hf hzero
    obtain ⟨hDb, hDe⟩ := hD B f hB hf
    have hDz : ∀ i, D f i 0 = 0 := firstDivision_zero hd hzero
      (fun i => (hDb i).2.1.continuousOn) (fun p hp => by rw [hDe p hp, hzero.zero, sub_zero])
    have hEg (i : Fin 2) := hE (C * B) (D f i) (by positivity) (hDb i)
    have hGb (i j : Fin 2) : StripSymbol b (K * (C * B)) (G f i j) := (hEg i).1 j
    have hGe (p : Momentum) (hp : p ∈ momentumStrip b) :
        (∑ i, ∑ j, forward p i * forward p j * G f i j p) = f p := by
      have hpd : p ∈ momentumStrip d := fun i => (hp i).trans hbd
      have hdEq := hDe p hpd
      rw [hzero.zero, sub_zero] at hdEq
      rw [← hdEq]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, show (∑ j, forward p j * G f i j p) = D f i p - D f i 0 from
        (hEg i).2 p hp, hDz i, sub_zero]
    have hGz := secondDivision_zero hb hzero (fun i j => (hGb i j).2.1.continuousOn) hGe
    refine ⟨fun i j => ?_, ?_, fun p hp => (compress_toEdge (G f) p).trans (hGe p hp)⟩
    · have h := strip_mul (strip_neg (strip_phase b i)) (symEntry_bound hGb i j)
      simpa only [toEdge, Matrix.of_apply, mul_assoc] using h
    · ext i j
      simp [toEdge, symEntry, hGz i j]
  · intro M N t f g hM hN ht hf hg hfg
    have hDM := (hD M f hM hf).1
    have hDN := (hD N g hN hg).1
    have hdif := hdiffD t f g ⟨_, hM, hf⟩ ⟨_, hN, hg⟩ ht hfg
    have hdif' : ∀ i j, StripSymbol b (K * (C * t)) (fun p => G f i j p - G g i j p) :=
      fun i => hdiffE (C * t) (D f i) (D g i)
        ⟨_, by positivity, hDM i⟩ ⟨_, by positivity, hDN i⟩ (by positivity) (hdif i)
    intro i j
    have h := strip_mul (strip_neg (strip_phase b i)) (symEntry_difference hdif' i j)
    simpa only [toEdge, Matrix.of_apply, mul_assoc, mul_sub] using h

end SigmaModel.ObsEdgeLift
