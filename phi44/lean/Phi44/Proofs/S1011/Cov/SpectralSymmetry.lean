module

public import Phi44.Proofs.S1011.Cov.PositionSymmetry
public import Phi44.Defs.S1011.Spectral
import Phi44.Proofs.S1011.Cov.SpectralUniqueness
import Mathlib.MeasureTheory.Constructions.Pi

/-! Lattice symmetries in the Brillouin zone and in the two Fourier
coefficients of Theorem 10.1 (paper lines 3044 and 3213–3217). -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set Finset

private theorem signedPerm_real_measurable (e : Equiv.Perm (Fin 4))
    (s : Fin 4 → Bool) : Measurable (covariance_signedPerm (A := ℝ) e s) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : Fin 4 → ℝ => if s i then -x (e i) else x (e i))
  split_ifs
  · exact (measurable_pi_apply _).neg
  · exact measurable_pi_apply _

private noncomputable def signedPermMeasurableEquiv (e : Equiv.Perm (Fin 4))
    (s : Fin 4 → Bool) : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) where
  toEquiv := (covariance_signedPerm e s).toEquiv
  measurable_toFun := signedPerm_real_measurable e s
  measurable_invFun := signedPerm_real_measurable e.symm (fun i => s (e.symm i))

private theorem signedPerm_preserving (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    MeasurePreserving (covariance_signedPerm (A := ℝ) e s) volume volume := by
  let R (i : Fin 4) (x : ℝ) := if s i then -x else x
  have hR (i : Fin 4) : MeasurePreserving (R i) volume volume := by
    unfold R
    split_ifs
    · exact Measure.measurePreserving_neg _
    · exact MeasurePreserving.id _
  have hf := measurePreserving_pi (fun _ : Fin 4 => (volume : Measure ℝ)) (fun _ => volume) hR
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) e.symm
  have hP : MeasurePreserving P volume volume := volume_measurePreserving_piCongrLeft _ _
  have hp (p : Fin 4 → ℝ) : P p = fun i => p (e i) := by
    funext i
    simp only [P, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
  have h := hf.comp hP
  change MeasurePreserving (fun p i => R i (P p i)) volume volume at h
  simp_rw [hp] at h
  exact h

private theorem signed_zone_iff (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (p : Fin 4 → ℝ) :
    covariance_signedPerm e s p ∈ brillouinZone ↔ p ∈ brillouinZone := by
  have ha (i : Fin 4) : |covariance_signedPerm e s p i| = |p (e i)| := by
    change |(if s i then -p (e i) else p (e i))| = _
    split_ifs <;> simp only [abs_neg]
  have hz (q : Fin 4 → ℝ) : q ∈ brillouinZone ↔ ∀ i, |q i| ≤ Real.pi :=
    ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (abs_le.mp (h i)).1,
      fun i => (abs_le.mp (h i)).2⟩⟩
  rw [hz, hz]
  simp only [ha]
  exact ⟨fun h i => by simpa only [e.apply_symm_apply] using h (e.symm i), fun h i => h (e i)⟩

private theorem momentumDot_signedPerm (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool)
    (p : Fin 4 → ℝ) (x : Site) :
    momentumDot (covariance_signedPerm e s p) (covariance_signedPerm e s x) = momentumDot p x := by
  unfold momentumDot
  refine (sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp e (fun j => p j * (x j : ℝ)))
  change (if s i then -p (e i) else p (e i)) *
    (((if s i then -x (e i) else x (e i)) : ℤ) : ℝ) = _
  split_ifs <;> simp only [Int.cast_neg, neg_mul_neg]

private theorem latticeSymbol_signedPerm (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (p : Fin 4 → ℝ) :
    latticeSymbol (covariance_signedPerm e s p) = latticeSymbol p := by
  unfold latticeSymbol
  congr 1
  refine (sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp e (fun j => 1 - Real.cos (p j)))
  change 1 - Real.cos (if s i then -p (e i) else p (e i)) = _
  split_ifs <;> simp only [Real.cos_neg]

private theorem signed_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (f : (Fin 4 → ℝ) → E) :
    (∫ p in brillouinZone, f (covariance_signedPerm e s p)) = ∫ p in brillouinZone, f p := by
  have hzone : (covariance_signedPerm (A := ℝ) e s) ⁻¹' brillouinZone = brillouinZone :=
    Set.ext (signed_zone_iff e s)
  have he := (signedPermMeasurableEquiv e s).measurableEmbedding
  have h := (signedPerm_preserving e s).setIntegral_preimage_emb he f brillouinZone
  rwa [hzone] at h

/-- The free Green function has the lattice symmetries. -/
public theorem covariance_latticeGreen_signedPerm (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) (x : Site) :
    latticeGreen (covariance_signedPerm e s x) = latticeGreen x := by
  unfold latticeGreen
  congr 1
  rw [← signed_setIntegral e s (fun p => Real.cos (momentumDot p (covariance_signedPerm e s x)) / latticeSymbol p)]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    dsimp only
    rw [momentumDot_signedPerm e s, latticeSymbol_signedPerm e s])

/-- Coordinate permutation and sign changes preserve spectral versions when
the position correlation is invariant under the same change. -/
public theorem covariance_spectral_signedPerm {g : ℝ} {G : (Fin 4 → ℝ) → ℝ}
    (hG : IsCriticalSpectralDensity g G) (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool)
    (hs : ∀ x : Site, twoPoint g (covariance_signedPerm e s x) = twoPoint g x) :
    IsCriticalSpectralDensity g (fun p => G (covariance_signedPerm e s p)) := by
  let E := covariance_signedPerm (A := ℝ) e s
  let Z := covariance_signedPerm (A := ℤ) e s
  have he : MeasurableEmbedding E := (signedPermMeasurableEquiv e s).measurableEmbedding
  have hzone : E ⁻¹' brillouinZone = brillouinZone := Set.ext (signed_zone_iff e s)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hzone]
    exact ((signedPerm_preserving e s).integrableOn_comp_preimage he).mpr hG.1
  · intro j p
    have hu : E ((2 * Real.pi) • momentumUnit j) =
        if s (e.symm j) then -((2 * Real.pi) • momentumUnit (e.symm j))
        else (2 * Real.pi) • momentumUnit (e.symm j) := by
      funext i
      by_cases hi : i = e.symm j
      · subst i
        change (if s (e.symm j) then -(((2 * Real.pi) • momentumUnit j) (e (e.symm j)))
          else ((2 * Real.pi) • momentumUnit j) (e (e.symm j))) = _
        rw [e.apply_symm_apply]
        split_ifs <;> simp only [momentumUnit, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same]
      · have hj : e i ≠ j := fun h => hi (e.eq_symm_apply.mpr h)
        change (if s i then -(((2 * Real.pi) • momentumUnit j) (e i))
          else ((2 * Real.pi) • momentumUnit j) (e i)) = _
        split_ifs <;> simp only [momentumUnit, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne hi,
          Pi.single_eq_of_ne hj, smul_zero, neg_zero]
    change G (E (p + _)) = G (E p)
    rw [E.map_add, hu]
    split_ifs
    · have h := hG.2.1 (e.symm j) (E p + -((2 * Real.pi) • momentumUnit (e.symm j)))
      rw [add_assoc, neg_add_cancel, add_zero] at h
      exact h.symm
    · exact hG.2.1 _ _
  · intro x
    rw [← hs x, hG.2.2 (Z x)]
    congr 1
    rw [← signed_setIntegral e s (fun p => exp (I * (momentumDot p (Z x) : ℂ)) * (G p : ℂ))]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp only
    rw [momentumDot_signedPerm e s]

/-- A signed permutation takes a site to the nonnegative orthant with its
largest coordinate in the first position. -/
public theorem covariance_site_first_max (x : Site) :
    ∃ (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      let y := covariance_signedPerm e s x
      (∀ j, 0 ≤ y j ∧ y j ≤ y 0) ∧ siteNorm y = siteNorm x ∧ siteNorm y ≤ 2 * (y 0 : ℝ) := by
  classical
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin 4)) (fun j => |x j|) univ_nonempty
  let e := Equiv.swap 0 j
  let s (i : Fin 4) := decide (x (e i) < 0)
  let y := covariance_signedPerm e s x
  have hy (i : Fin 4) : y i = |x (e i)| := by
    change (if decide (x (e i) < 0) then -x (e i) else x (e i)) = _
    by_cases h : x (e i) < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have he : e 0 = j := Equiv.swap_apply_left _ _
  have hmax (i : Fin 4) : 0 ≤ y i ∧ y i ≤ y 0 := by
    rw [hy, hy, he]
    exact ⟨abs_nonneg _, hj _ (mem_univ _)⟩
  refine ⟨e, s, hmax, ?_, ?_⟩
  · unfold siteNorm
    congr 1
    change (∑ i, (y i : ℝ) ^ 2) = ∑ i, (x i : ℝ) ^ 2
    simp_rw [hy, Int.cast_abs, sq_abs]
    exact Equiv.sum_comp e (fun i => (x i : ℝ) ^ 2)
  · have hy₀ : (0 : ℝ) ≤ y 0 := by exact_mod_cast (hmax 0).1
    have hi (i : Fin 4) : ((y i : ℝ)) ^ 2 ≤ ((y 0 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast (hmax i).1) (by exact_mod_cast (hmax i).2) 2
    unfold siteNorm
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _ : Fin 4, ((y 0 : ℝ)) ^ 2 := sum_le_sum fun i _ => hi i
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

end Phi44.Proofs
