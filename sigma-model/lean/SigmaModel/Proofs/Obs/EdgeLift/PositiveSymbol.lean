module

public import SigmaModel.Proofs.Obs.EdgeLift.Forms
public import SigmaModel.Proofs.Obs.EdgeLift.Preliminary
public import SigmaModel.Proofs.Obs.EdgeLift.Coercivity
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform positive strip lifts for EdgeLift (L869–L871, L6793–L6797)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Bg.Resolvent
open scoped Matrix

noncomputable def weightedDistance (a : ℝ) (κ κ' : Lattice → ℝ) : ℝ :=
  ∑' x, Real.exp (a * euclNorm x) * |κ x - κ' x|

private theorem distance_nonneg (a : ℝ) (κ κ' : Lattice → ℝ) :
    0 ≤ weightedDistance a κ κ' := tsum_nonneg fun _ => by positivity

private theorem summable_distance {a t : ℝ} {κ κ' : Lattice → ℝ}
    (h : FormDistLe κ κ' a t) :
    Summable fun x => Real.exp (a * euclNorm x) * |κ x - κ' x| :=
  summable_of_sum_le (fun _ => by positivity) h

private theorem distance_le {a t : ℝ} {κ κ' : Lattice → ℝ} (h : FormDistLe κ κ' a t) :
    weightedDistance a κ κ' ≤ t := Real.tsum_le_of_sum_le (fun _ => by positivity) h

private theorem distance_spec {a t : ℝ} {κ κ' : Lattice → ℝ} (h : FormDistLe κ κ' a t) :
    FormDistLe κ κ' a (weightedDistance a κ κ') :=
  fun S => (summable_distance h).sum_le_tsum S (fun _ _ => by positivity)

private theorem form_dist_zero {a t : ℝ} {κ κ' : Lattice → ℝ} :
    FormDistLe (fun x => κ x - κ' x) 0 a t ↔ FormDistLe κ κ' a t := by
  simp [FormDistLe]

private theorem form_dist_triangle {a M N : ℝ} {κ ψ ξ : Lattice → ℝ}
    (h₁ : FormDistLe κ ψ a M) (h₂ : FormDistLe ψ ξ a N) : FormDistLe κ ξ a (M + N) := by
  intro S
  apply le_trans _ (add_le_add (h₁ S) (h₂ S))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show κ x - ξ x = (κ x - ψ x) + (ψ x - ξ x) by ring]
  exact abs_add_le _ _

private theorem distance_difference {a t M N : ℝ} {κ κ' ξ : Lattice → ℝ}
    (h : FormDistLe κ κ' a t) (h₁ : FormDistLe κ ξ a M) (h₂ : FormDistLe κ' ξ a N) :
    |weightedDistance a κ ξ - weightedDistance a κ' ξ| ≤ t := by
  have hswap : FormDistLe κ' κ a t := by simpa only [FormDistLe, abs_sub_comm] using h
  have hplus := distance_le (form_dist_triangle h (distance_spec h₂))
  have hminus := distance_le (form_dist_triangle hswap (distance_spec h₁))
  rw [abs_le]
  constructor <;> linarith

private theorem wave_sub {κ κ' : Lattice → ℝ} {p : Momentum}
    (hκ : Summable fun x => ‖(κ x : ℂ) * latticeWave p x‖)
    (hκ' : Summable fun x => ‖(κ' x : ℂ) * latticeWave p x‖) :
    waveSymbol (fun x => κ x - κ' x) p = waveSymbol κ p - waveSymbol κ' p := by
  simp only [waveSymbol, Complex.ofReal_sub, sub_mul]
  exact hκ.of_norm.tsum_sub hκ'.of_norm

private theorem phase_conj (p : Fin 2 → ℝ) (i : Fin 2) :
    star (phase (realMomentum p) i) = phase (-realMomentum p) i := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, realMomentum, Pi.neg_apply, neg_mul, mul_neg]

private theorem backward_is_star (p : Fin 2 → ℝ) (i : Fin 2) :
    backward (realMomentum p) i = star (forward (realMomentum p) i) := by
  simp only [backward, show ∀ q : Momentum, forward q i = phase q i - 1 from fun _ => rfl,
    star_sub, phase_conj, star_one]

private theorem norm_forward_sq (p : Fin 2 → ℝ) (i : Fin 2) :
    ‖forward (realMomentum p) i‖ ^ 2 = 2 - 2 * Real.cos (p i) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, forward, realMomentum, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq (p i)]

private theorem norm_forward (p : Fin 2 → ℝ) :
    Resolvent.sqNorm (forward (realMomentum p)) = latticeSymbol p := by
  simp [Resolvent.sqNorm, latticeSymbol, norm_forward_sq]

private theorem omega_wave (p : Fin 2 → ℝ) :
    waveSymbol laplaceForm (realMomentum p) = (latticeSymbol p : ℂ) := by
  rw [laplace_wave]
  simp only [latticeSymbol, Fin.sum_univ_two, realMomentum]
  have he (y : ℝ) :
      Complex.exp (Complex.I * (y : ℂ)) + Complex.exp (Complex.I * (-(y : ℂ))) =
        2 * (Real.cos y : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm (y : ℂ) Complex.I,
      mul_comm (-(y : ℂ)) Complex.I]
    ring
  push_cast
  rw [show (4 : ℂ) - Complex.exp (Complex.I * (p 0 : ℂ)) -
    Complex.exp (Complex.I * -(p 0 : ℂ)) - Complex.exp (Complex.I * (p 1 : ℂ)) -
    Complex.exp (Complex.I * -(p 1 : ℂ)) =
      4 - (Complex.exp (Complex.I * (p 0 : ℂ)) + Complex.exp (Complex.I * -(p 0 : ℂ))) -
      (Complex.exp (Complex.I * (p 1 : ℂ)) + Complex.exp (Complex.I * -(p 1 : ℂ))) by ring,
    he, he, Complex.ofReal_cos, Complex.ofReal_cos]
  ring

noncomputable def analyticCurl (p : Momentum) : EdgeMatrix :=
  Matrix.of fun i j => (![-backward p 1, backward p 0] : Momentum) i *
    (![-forward p 1, forward p 0] : Momentum) j

private theorem analyticCurl_real (p : Fin 2 → ℝ) :
    analyticCurl (realMomentum p) = curlMatrix (forward (realMomentum p)) := by
  ext i j
  simp only [analyticCurl, curlMatrix, Matrix.of_apply, transverse, backward_is_star]
  congr 1
  revert j
  rw [Fin.forall_fin_two]
  constructor <;> simp

private theorem compression_curl (p : Momentum) : compression (analyticCurl p) p = 0 := by
  simp only [compression, analyticCurl, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem compression_one (p : Fin 2 → ℝ) :
    compression 1 (realMomentum p) = (latticeSymbol p : ℂ) := by
  simp only [compression, Matrix.one_apply, backward_is_star]
  have h (i : Fin 2) : (∑ j, star (forward (realMomentum p) i) *
      (if i = j then 1 else 0) * forward (realMomentum p) j) =
        ((‖forward (realMomentum p) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  simp_rw [h, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (norm_forward p)

private theorem compression_reQuad (A : EdgeMatrix) (p : Fin 2 → ℝ) :
    (compression A (realMomentum p)).re = reQuad A (forward (realMomentum p)) := by
  simp only [compression, reQuad, backward_is_star, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]

private theorem strip_phase_neg (b : ℝ) (i : Fin 2) :
    StripSymbol b (Real.exp b) (fun p => phase (-p) i) := by
  have hp := strip_phase b i
  have hd : DifferentiableOn ℂ (fun p : Momentum => -p) (momentumStrip b) := by fun_prop
  refine ⟨?_, hp.2.1.comp hd ?_, fun p h => hp.2.2 _ ?_⟩
  · intro j p
    dsimp only
    have he (q : Momentum) : phase (Function.update q j (q j - (2 * Real.pi : ℝ))) i =
        phase q i := by
      have h := hp.1 j (Function.update q j (q j - (2 * Real.pi : ℝ)))
      simpa [sub_add_cancel] using h.symm
    rw [show -(Function.update p j (p j + (2 * Real.pi : ℝ))) =
        Function.update (-p) j ((-p) j - (2 * Real.pi : ℝ)) by
      ext k
      by_cases hk : k = j
      · subst k
        simp [sub_eq_add_neg, add_comm]
      · simp [Function.update_of_ne hk]]
    exact he (-p)
  · intro p hp k
    simpa using hp k
  · intro k
    simpa using h k

private theorem strip_curl (b : ℝ) (i j : Fin 2) :
    StripSymbol b ((Real.exp b + 1) ^ 2) (fun p => analyticCurl p i j) := by
  have hd (i : Fin 2) : StripSymbol b (Real.exp b + 1) (fun p => forward p i) := by
    simpa only [phase, forward, norm_one] using strip_sub (strip_phase b i) (strip_constant b 1)
  have hb (i : Fin 2) : StripSymbol b (Real.exp b + 1) (fun p => backward p i) := by
    simpa [backward] using strip_sub (strip_phase_neg b i) (strip_constant b 1)
  have he (i : Fin 2) : StripSymbol b (Real.exp b + 1)
      (fun p => (![-backward p 1, backward p 0] : Momentum) i) := by
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨strip_neg (hb 1), hb 0⟩
  have hf (j : Fin 2) : StripSymbol b (Real.exp b + 1)
      (fun p => (![-forward p 1, forward p 0] : Momentum) j) := by
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨strip_neg (hd 1), hd 0⟩
  simpa only [analyticCurl, Matrix.of_apply, pow_two] using strip_mul (he i) (hf j)

private theorem reQuad_of_close {A : EdgeMatrix} (hA : ∀ i j, ‖(A - 1) i j‖ ≤ 1 / 4) :
    IsKernelCoercive A (1 / 2) := by
  intro v
  have hrow (x : Fin 2) : ∑ _y : Fin 2, (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num [Fin.sum_univ_two]
  have hz := reQuad_ge_of_entry_bound (A - 1) (fun _ _ => 1 / 4) hA hrow hrow v
  have h := reQuad_add (A - 1) 1 v
  have hI : reQuad (1 : EdgeMatrix) v = Resolvent.sqNorm v := by
    simpa using reQuad_smul_one (ι := Fin 2) 1 v
  rw [sub_add_cancel, hI] at h
  change (1 / 2) * Resolvent.sqNorm v ≤ reQuad A v
  linarith

private theorem near_zero_entry {b M : ℝ} (hb : 0 < b) (hM : 0 < M)
    {f : Momentum → ℂ} (hf : StripSymbol b M f) (hz : f 0 = 0) (p : Momentum)
    (hp : ‖p‖ ≤ min (b / 4) (b / (16 * M))) : ‖f p‖ ≤ 1 / 4 := by
  have h₁ := hp.trans (min_le_left _ _)
  have h₂ := hp.trans (min_le_right _ _)
  have hwidth : b / 2 < b := by linarith
  obtain ⟨_, h⟩ := StripCauchy.proof b (b / 2) M hwidth hM.le f hf.2.1 hf.2.2
    0 (zero_mem_strip (half_pos hb)) p
  have ht := h (by linarith) 1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, iteratedDeriv_zero, one_mul, zero_smul, hz, sub_zero, pow_one] at ht
  have he : 2 * M * (‖p‖ / (b - b / 2)) ≤ 1 / 4 := by
    rw [show b - b / 2 = b / 2 by ring, ← mul_div_assoc]
    apply (div_le_iff₀ (half_pos hb)).mpr
    have hs := (le_div_iff₀ (show 0 < 16 * M by positivity)).mp h₂
    nlinarith
  exact ht.trans he

private theorem omega_away {r : ℝ} (hr : 0 < r) (p : Fin 2 → ℝ)
    (hcube : ∀ i, |p i| ≤ Real.pi) (hp : r < ‖realMomentum p‖) :
    (2 * r / Real.pi) ^ 2 ≤ Resolvent.sqNorm (forward (realMomentum p)) := by
  have hex : ∃ i, r < |p i| := by
    by_contra! h
    exact hp.not_ge ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := hex
  have hs : |p i| / Real.pi ≤ Real.sin (|p i| / 2) := by
    have h := Real.mul_le_sin (x := |p i| / 2) (by positivity) (by linarith [hcube i])
    simpa only [show 2 / Real.pi * (|p i| / 2) = |p i| / Real.pi by ring] using h
  have hsin : (2 * r / Real.pi) ^ 2 ≤ 4 * Real.sin (|p i| / 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right Real.pi_pos).mpr hi.le |>.trans hs) (by norm_num : 0 ≤ (2 : ℝ))
    have h' : 0 ≤ 2 * r / Real.pi := by positivity
    have h'' : (2 * r / Real.pi) ^ 2 ≤ (2 * Real.sin (|p i| / 2)) ^ 2 :=
      (sq_le_sq₀ h' (h'.trans (by simpa only [mul_div_assoc] using h))).mpr
        (by simpa only [mul_div_assoc] using h)
    nlinarith
  have htrig : 4 * Real.sin (|p i| / 2) ^ 2 = 2 - 2 * Real.cos (p i) := by
    have h := Real.cos_two_mul (|p i| / 2)
    rw [show 2 * (|p i| / 2) = |p i| by ring, Real.cos_abs] at h
    nlinarith [Real.sin_sq_add_cos_sq (|p i| / 2)]
  rw [htrig, ← norm_forward_sq] at hsin
  refine hsin.trans ?_
  change ‖forward (realMomentum p) i‖ ^ 2 ≤ ∑ j, ‖forward (realMomentum p) j‖ ^ 2
  exact Finset.single_le_sum (f := fun j => ‖forward (realMomentum p) j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem positive_corrected {b M γ : ℝ} (hb : 0 < b) (hM : 0 < M) (hγ : 0 < γ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (A : Momentum → EdgeMatrix) (s : ℝ), 0 ≤ s →
        (∀ i j, StripSymbol b M (fun p => A p i j - (1 : EdgeMatrix) i j)) →
        A 0 = 1 →
        (∀ p : Fin 2 → ℝ, ∀ i j, ‖(A (realMomentum p) - 1) i j‖ ≤ s) →
        (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
          γ * Resolvent.sqNorm (forward (realMomentum p)) ≤ reQuad
            (A (realMomentum p)) (forward (realMomentum p))) →
        ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
          IsKernelCoercive (A (realMomentum p) + ((L * s : ℝ) : ℂ) •
            analyticCurl (realMomentum p)) (min (1 / 2) (γ / 2)) := by
  let r := min (b / 4) (b / (16 * M))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let δ := (2 * r / Real.pi) ^ 2
  have hδ : 0 < δ := by positivity
  let L := 4 * (2 * (M + 1) + 8 * (M + 1) ^ 2 / γ + γ / 2) / δ
  have hL : 0 < L := by positivity
  refine ⟨L, hL, fun A s hs hA hA0 hsmall hlong p hp => ?_⟩
  have hls : 0 ≤ L * s := by positivity
  rw [analyticCurl_real]
  by_cases hnear : ‖realMomentum p‖ ≤ r ∨ s ≤ 1 / 4
  · have he : ∀ i j, ‖(A (realMomentum p) - 1) i j‖ ≤ 1 / 4 := by
      intro i j
      rcases hnear with h | h
      · exact near_zero_entry hb hM (hA i j) (by simp [hA0]) _ h
      · exact (hsmall p i j).trans h
    intro v
    have hv := reQuad_of_close he v
    have hc := mul_nonneg hls (curl_nonneg (forward (realMomentum p)) v)
    change _ ≤ reQuad _ v
    rw [reQuad_add, reQuad_real_smul]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqNorm_nonneg v)).trans
      (hv.trans (le_add_of_nonneg_right hc))
  · push Not at hnear
    have hω := omega_away hr p hp hnear.1
    have hentry (i j : Fin 2) : ‖A (realMomentum p) i j‖ ≤ M + 1 := by
      have huh := (hA i j).2.2 _ (real_mem_strip hb p)
      have hI : ‖(1 : EdgeMatrix) i j‖ ≤ 1 := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
      calc
        _ = ‖(A (realMomentum p) i j - (1 : EdgeMatrix) i j) + (1 : EdgeMatrix) i j‖ := by
          rw [sub_add_cancel]
        _ ≤ M + 1 := (norm_add_le _ _).trans (add_le_add huh hI)
    have hlarge : 2 * (M + 1) + 8 * (M + 1) ^ 2 / γ + γ / 2 ≤ (L * s) * δ := by
      calc
        _ = (L * (1 / 4 : ℝ)) * δ := by
          dsimp only [L]
          field_simp
        _ ≤ _ := by gcongr; exact hnear.2.le
    have h := coercive_add_curl (show 0 ≤ M + 1 by positivity) hγ hδ hω hentry
      (hlong p hp) hls hlarge
    exact fun v => (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqNorm_nonneg v)).trans (h v)

private theorem correction_add_compression (A : EdgeMatrix) (p : Momentum) (t : ℝ) :
    compression (1 + A + (t : ℂ) • analyticCurl p) p = compression 1 p + compression A p := by
  have h := compression_curl p
  simp only [compression, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib] at *
  have he :
      (∑ i, ∑ j, backward p i * ((t : ℂ) * analyticCurl p i j) * forward p j) =
      (t : ℂ) * ∑ i, ∑ j, backward p i * analyticCurl p i j * forward p j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, h, mul_zero, add_zero]

theorem exists_positive_symbols (F : FormClass) :
    ∃ (A : (Lattice → ℝ) → Momentum → EdgeMatrix) (b M γ K : ℝ),
      0 < b ∧ 0 < M ∧ 0 < γ ∧ 0 < K ∧
      (∀ p : Fin 2 → ℝ, A laplaceForm (realMomentum p) = 1) ∧
      (∀ κ, IsForm F κ →
        (∀ i j, StripSymbol b M (fun p => A κ p i j)) ∧ A κ 0 = 1 ∧
        (∀ p : Fin 2 → ℝ, compression (A κ (realMomentum p)) (realMomentum p) =
          waveSymbol κ (realMomentum p)) ∧
        ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → IsKernelCoercive (A κ (realMomentum p)) γ) ∧
      ∀ κ κ' t, IsForm F κ → IsForm F κ' → FormDistLe κ κ' F.rate t →
        ∀ i j, StripSymbol b (K * t) (fun p => A κ p i j - A κ' p i j) := by
  let a := F.rate
  have ha : 0 < a := F.rate_pos
  obtain ⟨P, b, C, hb, hba, hC, hP, hdiff⟩ := exists_preliminary (a / 2) (half_pos ha)
  obtain ⟨N, hN, hLap⟩ := laplace_decay a
  let M := max 1 F.upper + N
  have hM : 0 < M := add_pos (zero_lt_one.trans_le (le_max_left _ _)) hN
  obtain ⟨L, hL, hpos⟩ := positive_corrected hb (mul_pos hC hM) F.lower_pos
  let D (κ : Lattice → ℝ) := weightedDistance a κ laplaceForm
  let f (κ : Lattice → ℝ) := waveSymbol (fun x => κ x - laplaceForm x)
  let A (κ : Lattice → ℝ) (p : Momentum) :=
    1 + P (f κ) p + ((L * (C * D κ) : ℝ) : ℂ) • analyticCurl p
  let T := (Real.exp b + 1) ^ 2
  have hT : 0 < T := by positivity
  have hdec {κ : Lattice → ℝ} (hκ : IsForm F κ) :
      FormDistLe κ laplaceForm a M := by
    have hfl : FormDistLe κ 0 a (max 1 F.upper) := fun S =>
      (by simpa using hκ.decay S : _ ≤ F.upper).trans (le_max_right _ _)
    have hl : FormDistLe 0 laplaceForm a N := by
      simpa only [FormDistLe, abs_sub_comm] using hLap
    exact form_dist_triangle hfl hl
  have hd {κ : Lattice → ℝ} (hκ : IsForm F κ) :
      D κ ≤ M ∧ StripSymbol (a / 2) (D κ) (f κ) :=
    ⟨distance_le (hdec hκ), (waveSymbol_weighted ha
      (form_dist_zero.mpr (distance_spec (hdec hκ)))).1⟩
  have hre {κ : Lattice → ℝ} (hκ : IsForm F κ) (p : Fin 2 → ℝ) :
      f κ (realMomentum p) = waveSymbol κ (realMomentum p) -
        (latticeSymbol p : ℂ) := by
    have hs : FormDistLe κ 0 a F.upper := fun S => by simpa using hκ.decay S
    dsimp only [f]
    rw [wave_sub ((waveSymbol_weighted ha hs).2.1 _ (real_mem_strip (half_pos ha) p))
      ((waveSymbol_weighted ha hLap).2.1 _ (real_mem_strip (half_pos ha) p)), omega_wave]
  have hreal {κ : Lattice → ℝ} (hκ : IsForm F κ) (p : Fin 2 → ℝ) :
      waveSymbol κ (realMomentum p) = (formSymbol κ p : ℂ) :=
    waveSymbol_real (form_even hκ) (weighted_summable ha.le
      (fun S => by simpa using hκ.decay S)) p
  have hq {κ : Lattice → ℝ} (hκ : IsForm F κ) : QuarticAtZero (f κ) F.upper := by
    intro p hp
    rw [hre hκ, hreal hκ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hκ.expand p hp
  have hPD {κ : Lattice → ℝ} (hκ : IsForm F κ) :=
    hP (D κ) F.upper (f κ) (distance_nonneg _ _ _) (hd hκ).2 (hq hκ)
  have hDzero : D laplaceForm = 0 := by simp [D, weightedDistance]
  have hfzero : f laplaceForm = 0 := by
    funext p
    simp [f, waveSymbol]
  have hPzero := hP 0 0 (0 : Momentum → ℂ) le_rfl
    (show StripSymbol (a / 2) 0 (fun _ => 0) by simpa using strip_constant (a / 2) 0)
    (fun _ _ => by simp)
  have hA0 (p : Fin 2 → ℝ) : A laplaceForm (realMomentum p) = 1 := by
    ext i j
    have h := (hPzero.1 i j).2.2 _ (real_mem_strip hb p)
    simp only [mul_zero, norm_le_zero_iff] at h
    simp [A, hfzero, hDzero, h]
  refine ⟨A, b, 1 + C * M + L * (C * M) * T, min (1 / 2) (F.lower / 2),
    C + L * C * T, hb, by positivity, lt_min (by norm_num) (half_pos F.lower_pos),
    by positivity, hA0, ?_, ?_⟩
  · intro κ hκ
    have hs : 0 ≤ D κ := distance_nonneg _ _ _
    have hbound : C * D κ ≤ C * M := mul_le_mul_of_nonneg_left (hd hκ).1 hC.le
    have hc (i j : Fin 2) : StripSymbol b (1 + C * M + L * (C * M) * T) (fun p => A κ p i j) := by
      have hI : ‖(1 : EdgeMatrix) i j‖ ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have huv := strip_add (strip_mono_bound (strip_constant b ((1 : EdgeMatrix) i j)) le_rfl hI)
        (strip_mono_bound ((hPD hκ).1 i j) le_rfl hbound)
      have hv := strip_mul (strip_constant b ((L * (C * D κ) : ℝ) : ℂ)) (strip_curl b i j)
      refine strip_add huv (strip_mono_bound hv le_rfl ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
    have hAκ0 : A κ 0 = 1 := by
      have hcurl : analyticCurl 0 = 0 := by
        ext i j
        revert i j
        simp [Fin.forall_fin_two, analyticCurl, backward, forward, phase]
      simp [A, (hPD hκ).2.1, hcurl]
    have hcomp (p : Fin 2 → ℝ) : compression (A κ (realMomentum p)) (realMomentum p) =
        waveSymbol κ (realMomentum p) := by
      dsimp only [A]
      rw [correction_add_compression, compression_one, (hPD hκ).2.2 _
        (real_mem_strip hb p), hre hκ]
      ring
    refine ⟨hc, hAκ0, hcomp, ?_⟩
    intro p hp
    have h₁ (i j : Fin 2) : StripSymbol b (C * M) (fun q =>
        (1 + P (f κ) q) i j - (1 : EdgeMatrix) i j) := by
      simpa only [Matrix.add_apply, add_sub_cancel_left] using
        strip_mono_bound ((hPD hκ).1 i j) le_rfl hbound
    have h₂ (q : Fin 2 → ℝ) (i j : Fin 2) :
        ‖((1 + P (f κ) (realMomentum q)) - 1) i j‖ ≤ C * D κ := by
      simpa only [Matrix.sub_apply, Matrix.add_apply, add_sub_cancel_left] using
        ((hPD hκ).1 i j).2.2 (realMomentum q) (real_mem_strip hb q)
    have h₃ (q : Fin 2 → ℝ) (hq' : ∀ i, |q i| ≤ Real.pi) :
        F.lower * Resolvent.sqNorm (forward (realMomentum q)) ≤
          reQuad (1 + P (f κ) (realMomentum q)) (forward (realMomentum q)) := by
      have hh := (hκ.elliptic q hq').1
      have he : compression (1 + P (f κ) (realMomentum q)) (realMomentum q) =
          waveSymbol κ (realMomentum q) := by
        have h := hcomp q
        dsimp only [A] at h
        rw [correction_add_compression] at h
        unfold compression at h ⊢
        simpa only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib] using h
      rwa [norm_forward, ← compression_reQuad, he, hreal hκ, Complex.ofReal_re]
    exact hpos (fun q => 1 + P (f κ) q) (C * D κ) (by positivity) h₁
      (by simp [(hPD hκ).2.1]) h₂ h₃ p hp
  · intro κ κ' t hκ hκ' ht i j
    have ht0 : 0 ≤ t := (distance_nonneg _ _ _).trans (distance_le ht)
    have hκ₁ := waveSymbol_weighted ha (show FormDistLe κ 0 a F.upper from
      fun S => by simpa using hκ.decay S)
    have hκ₂ := waveSymbol_weighted ha (show FormDistLe κ' 0 a F.upper from
      fun S => by simpa using hκ'.decay S)
    have hLapS := waveSymbol_weighted ha hLap
    have hfd := waveSymbol_weighted ha (form_dist_zero.mpr ht)
    have he : StripSymbol (a / 2) t (fun q => f κ q - f κ' q) := by
      have hsub := strip_sub (hd hκ).2 (hd hκ').2
      refine ⟨hsub.1, hsub.2.1, fun p hp => ?_⟩
      change ‖f κ p - f κ' p‖ ≤ t
      suffices h : f κ p - f κ' p = waveSymbol (fun x => κ x - κ' x) p by
        rw [h]
        exact hfd.1.2.2 p hp
      dsimp only [f]
      rw [wave_sub (hκ₁.2.1 p hp) (hLapS.2.1 p hp),
        wave_sub (hκ₂.2.1 p hp) (hLapS.2.1 p hp),
        wave_sub (hκ₁.2.1 p hp) (hκ₂.2.1 p hp)]
      ring
    have h₁ := hdiff (D κ) (D κ') t (f κ) (f κ') (distance_nonneg _ _ _)
      (distance_nonneg _ _ _) ht0 (hd hκ).2 (hd hκ').2 he i j
    have h₂ : StripSymbol b ((L * C * t) * T)
        (fun p => ((L * C * (D κ - D κ') : ℝ) : ℂ) * analyticCurl p i j) := by
      refine strip_mono_bound (strip_mul (strip_constant b _) (strip_curl b i j)) le_rfl ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le hC.le)]
      gcongr
      exact distance_difference ht (hdec hκ) (hdec hκ')
    have h := strip_add h₁ h₂
    convert h using 1
    · ring
    · ext p
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring

end SigmaModel.ObsEdgeLift

