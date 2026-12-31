module

public import Phi44.Defs.S1011.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi

/-! Divergence of the critical susceptibility in paper line 2898.
The lower spectral bound is tested against the squared Fourier transform
of a box average. -/

open Filter MeasureTheory Complex Finset Set
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

private noncomputable def phase (p : Fin 4 → ℝ) (x : Site) : ℂ :=
  exp (I * (momentumDot p x : ℂ))

private theorem norm_phase (p : Fin 4 → ℝ) (x : Site) : ‖phase p x‖ = 1 := by
  rw [phase, mul_comm, norm_exp_ofReal_mul_I]

private theorem phase_mul_conj (p : Fin 4 → ℝ) (x y : Site) :
    phase p x * conj (phase p y) = phase p (x - y) := by
  have he : momentumDot p (x - y) = momentumDot p x - momentumDot p y := by
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  rw [phase, phase, ← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add, phase, he, ofReal_sub]
  congr 1
  ring

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem cos_lower (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := Real.sin_sq_le_sq (x := t / 2)
  rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul_eq_one_sub]
  nlinarith only [h]

private theorem symbol_upper (p : Fin 4 → ℝ) : latticeSymbol p ≤ ∑ i, p i ^ 2 := by
  rw [latticeSymbol, mul_sum]
  exact sum_le_sum fun k _ => by linarith only [cos_lower (p k)]

private theorem symbol_positive {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) (h0 : p ≠ 0) :
    0 < latticeSymbol p := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h0
  have h1 : -(2 * Real.pi) < p k := by linarith only [hp.1 k, Real.pi_pos]
  have h2 : p k < 2 * Real.pi := by linarith only [hp.2 k, Real.pi_pos]
  have hcos : 0 < 1 - Real.cos (p k) := sub_pos.mpr <|
    (Real.cos_le_one _).lt_of_ne (fun he => hk ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp he))
  exact mul_pos two_pos (hcos.trans_le (single_le_sum
    (fun i _ => sub_nonneg.mpr (Real.cos_le_one (p i))) (mem_univ k)))

/-- A nonnegative lattice correlation with the lower spectral bound of
Theorem 9.4(v) cannot have finite susceptibility. -/
public theorem critical_susceptibility_diverges {A : Site → ℝ} (hA : ∀ x, 0 ≤ A x)
    {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone)
    {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ p ∂volume.restrict brillouinZone, c / latticeSymbol p ≤ G p)
    (hcoeff : ∀ x : Site, (A x : ℂ) =
      ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ p in brillouinZone, exp (I * (momentumDot p x : ℂ)) * (G p : ℂ)) :
    (∑' x : Site, ENNReal.ofReal (A x)) = ∞ := by
  classical
  by_contra ht
  let S := (∑' x : Site, ENNReal.ofReal (A x)).toReal
  let a := (2 * Real.pi)⁻¹ ^ 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hsum (s : Finset Site) : ∑ x ∈ s, A x ≤ S := by
    have hh := ENNReal.sum_le_tsum (f := fun x => ENNReal.ofReal (A x)) s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hA x)] at hh
    simpa only [ENNReal.toReal_ofReal (sum_nonneg fun x _ => hA x)] using ENNReal.toReal_mono ht hh
  have hf (x : Site) : IntegrableOn (fun p => phase p x * (G p : ℂ)) brillouinZone := by
    apply hG.ofReal.bdd_mul ?_ (c := 1)
    · exact ae_of_all _ fun p => (norm_phase p x).le
    · apply Continuous.aestronglyMeasurable
      unfold phase momentumDot
      fun_prop
  have hg (x : Site) : A x =
      a * ∫ p in brillouinZone, (phase p x).re * G p := by
    have h := congrArg Complex.re (hcoeff x)
    change (A x : ℂ).re = ((a : ℂ) * ∫ p in brillouinZone, phase p x * (G p : ℂ)).re at h
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    have he := integral_re (hf x)
    change (∫ p in brillouinZone, (phase p x * (G p : ℂ)).re) =
      (∫ p in brillouinZone, phase p x * (G p : ℂ)).re at he
    rw [← he] at h
    simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using h
  have hbound (r : ℕ) (hr : 1 ≤ r) : a * c * (r : ℝ) ^ 2 ≤ S := by
    let B := box r
    let V : ℝ := B.card
    let Z (p : Fin 4 → ℝ) := ∑ x ∈ B, phase p x
    let K (p : Fin 4 → ℝ) := V⁻¹ * ‖Z p‖ ^ 2
    have hV : 0 < V := by dsimp only [V, B]; rw [box_card]; positivity
    have hK (p : Fin 4 → ℝ) : K p = V⁻¹ * ∑ y ∈ B, ∑ x ∈ B, (phase p (x - y)).re := by
      have hh : ((‖Z p‖ ^ 2 : ℝ) : ℂ) =
          ∑ y ∈ B, ∑ x ∈ B, phase p (x - y) := by
        rw [ofReal_pow, ← mul_conj' (Z p)]
        simp only [Z, map_sum, sum_mul, mul_sum, phase_mul_conj]
      have h := congrArg Complex.re hh
      simp only [ofReal_re, Complex.re_sum] at h
      exact congrArg (V⁻¹ * ·) h
    have hI (x : Site) : IntegrableOn (fun p => (phase p x).re * G p) brillouinZone := by
      have h := (hf x).re
      change IntegrableOn (fun p => (phase p x * (G p : ℂ)).re) brillouinZone at h
      simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using h
    have hIntegral : a * (∫ p in brillouinZone, K p * G p) =
        V⁻¹ * ∑ y ∈ B, ∑ x ∈ B, A (x - y) := by
      simp_rw [hK, mul_assoc, sum_mul, integral_const_mul,
        integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hI (x - y))),
        integral_finsetSum _ (fun x _ => hI (x - _))]
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => (hg (x - y)).symm
    have hupper : a * (∫ p in brillouinZone, K p * G p) ≤ S := by
      rw [hIntegral]
      calc
        _ ≤ V⁻¹ * ∑ _ ∈ B, S := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
          apply sum_le_sum
          intro y _
          rw [← sum_image (fun x _ x' _ he => sub_left_inj.mp he)]
          exact hsum _
        _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
    let δ : ℝ := 1 / (4 * r)
    let Q : Set (Fin 4 → ℝ) := Icc (fun _ => -δ) (fun _ => δ)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    have hδπ : δ ≤ Real.pi := by
      have h : δ ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith only [hr'])
      exact h.trans (by linarith only [Real.one_le_pi_div_two])
    have hsub : Q ⊆ brillouinZone := fun _ hp =>
      ⟨fun i => (neg_le_neg hδπ).trans (hp.1 i), fun i => (hp.2 i).trans hδπ⟩
    have hkm (p : Fin 4 → ℝ) (hp : p ∈ Q) : V / 4 ≤ K p := by
      have hd (x : Site) (hx : x ∈ B) : |momentumDot p x| ≤ 1 := by
        have hx' k := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k)
        have hprod (i : Fin 4) : |p i * (x i : ℝ)| ≤ δ * r := by
          rw [abs_mul]
          apply mul_le_mul (abs_le.mpr ⟨hp.1 i, hp.2 i⟩) _ (abs_nonneg _) hδ.le
          rw [← Int.cast_abs]
          exact (Int.cast_le (R := ℝ)).mpr (abs_le.mpr (hx' i))
        calc
          _ ≤ ∑ k, |p k * (x k : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin 4, δ * r := sum_le_sum fun i _ => hprod i
          _ = 1 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, δ]
            field_simp
      have hre : V / 2 ≤ (Z p).re := by
        dsimp only [Z]
        rw [Complex.re_sum]
        have hb : ∑ _ ∈ B, (1 / 2 : ℝ) ≤ ∑ x ∈ B, (phase p x).re := by
          apply sum_le_sum
          intro x hx
          have ht : momentumDot p x ^ 2 ≤ 1 := by
            simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hd x hx)
          rw [phase, mul_comm, exp_ofReal_mul_I_re]
          linarith only [cos_lower (momentumDot p x), ht]
        simpa only [sum_const, nsmul_eq_mul, V, div_eq_mul_inv, one_mul] using hb
      have hzn : V / 2 ≤ ‖Z p‖ := hre.trans ((le_abs_self _).trans (abs_re_le_norm _))
      have hs := pow_le_pow_left₀ (show 0 ≤ V / 2 by positivity) hzn 2
      have he : V⁻¹ * (V / 2) ^ 2 = V / 4 := by
        field_simp
        ring
      rw [← he]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have hGnz : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ G p := hlo.mono fun p hp =>
      (div_nonneg hc.le (mul_nonneg two_pos.le (sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one (p k))))).trans hp
    have hiK : IntegrableOn (fun p => K p * G p) brillouinZone := by
      apply Integrable.congr ((integrable_finsetSum B fun y _ =>
        integrable_finsetSum B fun x _ => hI (x - y)).const_mul V⁻¹)
      apply ae_of_all
      intro p
      simp only [hK, mul_assoc, sum_mul]
    have hqbound : ∀ᵐ p ∂volume.restrict Q, V / 4 * (c / (4 * δ ^ 2)) ≤ K p * G p := by
      have hμ : volume.restrict Q ≤ volume.restrict brillouinZone := Measure.restrict_mono hsub le_rfl
      have hm : ∀ᵐ p ∂volume.restrict Q, p ∈ Q := ae_restrict_mem measurableSet_Icc
      have h0 : ∀ᵐ p ∂volume.restrict Q, p ≠ 0 := by
        have h : (volume.restrict Q) {0} = 0 := by simp
        simpa only [ae_iff, mem_ofPred_eq, not_not, ofPred_eq_eq_singleton] using h
      filter_upwards [hm, h0, ae_mono hμ hlo, ae_mono hμ hGnz] with p hp hp0 hGp hnn
      have hsym : latticeSymbol p ≤ 4 * δ ^ 2 := (symbol_upper p).trans (by
        calc
          _ ≤ ∑ _ : Fin 4, δ ^ 2 := sum_le_sum fun i _ => by
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hδ.le).2 (abs_le.mpr ⟨hp.1 i, hp.2 i⟩)
          _ = _ := by simp)
      exact mul_le_mul (hkm p hp)
        ((div_le_div_of_nonneg_left hc.le (symbol_positive (hsub hp) hp0) hsym).trans hGp)
        (by positivity) (show 0 ≤ K p by unfold K; positivity)
    have hvol : volume.real Q = (2 * δ) ^ 4 := by
      rw [Measure.real, show Q = Set.univ.pi (fun _ : Fin 4 => Icc (-δ) δ) by
        ext p; simp only [Q, Set.mem_Icc, Set.mem_pi, Set.mem_univ, forall_const, Pi.le_def, forall_and]]
      rw [volume_pi_pi _]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, prod_const, card_univ, Fintype.card_fin]
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    have hlower : (V / 4 * (c / (4 * δ ^ 2))) * (2 * δ) ^ 4 ≤ ∫ p in brillouinZone, K p * G p := by
      calc
        _ = ∫ _ in Q, V / 4 * (c / (4 * δ ^ 2)) := by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
        _ ≤ ∫ p in Q, K p * G p := integral_mono_ae
          (integrableOn_const (show IsCompact Q from isCompact_Icc).measure_ne_top)
          (hiK.mono_set hsub) hqbound
        _ ≤ _ := setIntegral_mono_set hiK
          (hGnz.mono fun p hp => mul_nonneg (by dsimp only [K]; positivity) hp)
          (ae_of_all _ hsub)
    have hV' : (2 * (r : ℝ)) ^ 4 ≤ V := by
      dsimp only [V, B]
      rw [box_card]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
    have hlower' : c * (r : ℝ) ^ 2 ≤ (V / 4 * (c / (4 * δ ^ 2))) * (2 * δ) ^ 4 := by
      calc
        _ = ((2 * (r : ℝ)) ^ 4 / 4 * (c / (4 * δ ^ 2))) * (2 * δ) ^ 4 := by
          dsimp only [δ]
          field_simp
          ring
        _ ≤ _ := by gcongr
    have ht' := (mul_le_mul_of_nonneg_left (hlower'.trans hlower) ha.le).trans hupper
    simpa only [mul_assoc] using ht'
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 (S / (a * c)))
  have hr' : 1 ≤ (r : ℝ) := (le_max_left _ _).trans hr.le
  have hr₁ : 1 ≤ r := by exact_mod_cast hr'
  have hcontra := (div_lt_iff₀ (show 0 < a * c by positivity)).mp ((le_max_right _ _).trans_lt hr)
  have h := hbound r hr₁
  have hrr : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr', mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α := ℝ) r)]
  linarith only [h, hcontra, mul_le_mul_of_nonneg_right hrr (show 0 ≤ a * c by positivity)]

end Phi44.Proofs
