module

public import SigmaModel.Proofs.Loc.PinLower.ChartBox
import all SigmaModel.Proofs.Drift.TorusIntegrals.PinnedMeasure
public import SigmaModel.Proofs.Loc.PinLower.ChartEnergy
public import SigmaModel.Proofs.Loc.PinLower.GaussianBox
public import SigmaModel.Statements.Loc.PinnedPressure
import all SigmaModel.Proofs.Bg.Gauss2.Pinned.Integral

/-! Lower pinned integral with a pointwise short-chart density estimate, L3170–L3177. -/

public section

open MeasureTheory Finset
open scoped Matrix Kronecker

namespace SigmaModel.LocPin

open DriftTorus GaussianCoordinates Bg

private theorem inverse_scaled_colors {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (hA : A.PosDef) (d : ℕ) {b : ℝ} (hb : 0 < b) :
    (b • (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹ =
      b⁻¹ • (A⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    mul_one, Matrix.one_kronecker_one, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]

private theorem chartMass_log {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} (o : X) :
    Real.log (chartMass (FreeSites o) n) =
      -((Fintype.card X : ℝ) - 1) * Real.log (locSphereArea n) := by
  have hcard : Fintype.card (FreeSites o) = Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl (· = o), Fintype.card_subtype_eq]
  have hcard' : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨o⟩
  unfold chartMass locSphereArea
  rw [ENNReal.toReal_inv, Real.log_pow, Real.log_inv, hcard, Nat.cast_sub hcard']
  ring

private theorem log_one_sub_lower {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    -2 * ε ≤ Real.log (1 - ε) := by
  have hp : 0 < 1 - ε := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hinv : (1 - ε)⁻¹ - 1 ≤ 2 * ε := by
    rw [inv_eq_one_div]
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_nonneg hε (show 0 ≤ 1 - 2 * ε by linarith)]
  linarith

/-- Lower log integral for a normalized product sphere, given a short-chart energy bound. -/
theorem pinned_log_lower {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 0 < n) (o : X) (e : Sph n) (M : Matrix X X ℝ)
    {b V r ε C vol err : ℝ} (hb : 0 < b) (hV : 0 < V) (hr : 0 ≤ r)
    (hR : (n : ℝ) * r < 1)
    (hpd : (pinnedMatrix M o).PosDef)
    (hdiag : ∀ x, ((pinnedMatrix M o)⁻¹) x x ≤ V)
    (hrow : ∀ x, ∑ y, M x y = 0) (hcol : ∀ y, ∑ x, M x y = 0)
    (habs : ∀ x, ∑ y, |M x y| ≤ C)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (htail : 2 * (Fintype.card (TangentIndex (FreeSites o) n) : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (b⁻¹ * V))) ≤ ε)
    (f : Config X n → ℝ) (hf : Continuous f) (hf0 : ∀ q, 0 ≤ f q)
    (hrot : ∀ g q, f (rotConfig g q) = f q)
    (hlow : ∀ q, (∀ x, ‖(q x : Amb n) - q o‖ ≤ 2 * ((n : ℝ) * r)) →
      Real.exp (vol - b * kineticGram M (spinGram q) - err) ≤ f q) :
    (Fintype.card X - 1 : ℕ) * (-Real.log (locSphereArea n) +
      ((n : ℝ) - 1) / 2 * Real.log (2 * Real.pi / b)) -
        ((n : ℝ) - 1) / 2 * Real.log (pinnedMatrix M o).det +
        vol - err - b * (C * Fintype.card X * ((n : ℝ) * r) ^ 4 / 2) - 2 * ε ≤
      Real.log (∫ q, f q ∂productUnif X n) := by
  classical
  let I := FreeSites o
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif I n) := by unfold productUnif; infer_instance
  let K := pinnedMatrix M o ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
  let A := b • K
  let R := (n : ℝ) * r
  let D := vol - err - b * (C * Fintype.card X * R ^ 4 / 2)
  let G (z : TangentIndex I n → ℝ) := Real.exp (-(z ⬝ᵥ (A *ᵥ z)) / 2)
  let B : Set (TangentIndex I n → ℝ) := {z | ∀ j, |z j| < r}
  have hA : A.PosDef := (hpd.kronecker Matrix.PosDef.one).smul hb
  have hd (j : TangentIndex I n) : A⁻¹ j j ≤ b⁻¹ * V := by
    change (b • (pinnedMatrix M o ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)))⁻¹ j j ≤ _
    rw [inverse_scaled_colors _ hpd _ hb]
    simpa [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] using
      mul_le_mul_of_nonneg_left (hdiag j.1) (inv_nonneg.mpr hb.le)
  have hG : Integrable G := by
    simpa only [G, zero_dotProduct, add_zero] using (GaussianQuadraticIntegral.proof A 0 hA).1
  have hB : MeasurableSet B := by
    have heq : B = ⋂ j : TangentIndex I n, {z : TangentIndex I n → ℝ | |z j| < r} := by
      ext z
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun j => (isOpen_lt
      (continuous_abs.comp (continuous_apply j)) continuous_const).measurableSet
  have hbox (z : TangentIndex I n → ℝ) (hz : z ∈ B) (x : I) :
      ‖tangentFields (fun _ : I => e) z x‖ ≤ R :=
    tangent_norm_le e z x hr (fun j => (hz (x,j)).le)
  let f' := fun q : Config I n => f (insertPin o e q)
  have hf' : Continuous f' := hf.comp (continuous_insertPin o e)
  have hfi : Integrable f' (productUnif I n) :=
    hf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl (z : TangentIndex I n → ℝ) (hz : z ∈ B) :
      Real.exp D * G z ≤
        f' (fun x => chartSpin e (tangentFields (fun _ : I => e) z x : Amb n)) := by
    let q := insertPin o e
      (fun x => chartSpin e (tangentFields (fun _ : I => e) z x : Amb n))
    have hpin : q o = e := by simp [q, insertPin]
    have hc (x : X) : ‖(q x : Amb n) - q o‖ ≤ 2 * R := by
      rw [hpin]
      by_cases hx : x ≠ o
      · simpa [q, insertPin, hx] using chartSpin_chord e
          (tangentFields (fun _ : I => e) z ⟨x,hx⟩) hR.le (hbox z hz ⟨x,hx⟩)
      · obtain rfl : x = o := by simpa using hx
        simp [hpin, R]
        positivity
    have hE := pinned_chart_energy M o e hR.le hrow hcol habs z (hbox z hz)
    have hquad : z ⬝ᵥ (A *ᵥ z) = b * (z ⬝ᵥ (K *ᵥ z)) := by
      simp [A, Matrix.smul_mulVec, dotProduct_smul]
    change Real.exp D * Real.exp (-(z ⬝ᵥ (A *ᵥ z)) / 2) ≤ f q
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (hlow q hc)
    change kineticGram M (spinGram q) ≤ _ at hE
    rw [hquad]
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_left hE hb.le]
  have hchart := chart_box_lower hn e f' hf'.measurable hfi (fun q => hf0 _)
    (fun z => Real.exp D * G z) (hG.const_mul _) (fun z => by positivity)
    B hB (fun z hz x => (hbox z hz x).trans_lt hR) hl
  rw [integral_const_mul] at hchart
  have htail' := gaussian_box_integral A hA (show 0 < b⁻¹ * V by positivity) hr hd htail hε
  have hmass := (mul_le_mul_of_nonneg_left htail'
    (mul_nonneg (chartMass_pos I hn).le (Real.exp_pos D).le))
  have hlower := hmass.trans (by simpa only [mul_assoc] using hchart)
  change _ ≤ ∫ q, f (insertPin o e q) ∂productUnif I n at hlower
  rw [← integral_pin hn o e hf hrot] at hlower
  obtain ⟨_, hGint⟩ := GaussianQuadraticIntegral.proof A 0 hA
  simp only [zero_dotProduct, add_zero, zero_div, Real.exp_zero, mul_one] at hGint
  have hGint' : (∫ z, G z) = (√A.det)⁻¹ *
      (2 * Real.pi) ^ ((Fintype.card (TangentIndex I n) : ℝ) / 2) := hGint
  have hZ : 0 < ∫ z, G z := by rw [hGint']; positivity [hA.det_pos]
  have hlpos : 0 < chartMass I n * Real.exp D * ((1 - ε) * ∫ z, G z) :=
    mul_pos (mul_pos (chartMass_pos I hn) (Real.exp_pos _))
      (mul_pos (by linarith) hZ)
  have hp := Real.log_le_log hlpos hlower
  rw [Real.log_mul (mul_ne_zero (chartMass_pos I hn).ne' (Real.exp_ne_zero _))
    (mul_ne_zero (by linarith) hZ.ne'),
    Real.log_mul (chartMass_pos I hn).ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by linarith) hZ.ne', chartMass_log (n := n) o] at hp
  have hcard : Fintype.card I = Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl (· = o), Fintype.card_subtype_eq]
  have hcard' : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn' : 1 ≤ n := by omega
  have hdet : A.det = b ^ Fintype.card (TangentIndex I n) * (pinnedMatrix M o).det ^ (n - 1) := by
    simp [A, K, Matrix.det_kronecker, hcard]
  have hlogG : Real.log (∫ z, G z) =
      (Fintype.card X - 1 : ℕ) * (((n : ℝ) - 1) / 2 * Real.log (2 * Real.pi / b)) -
        ((n : ℝ) - 1) / 2 * Real.log (pinnedMatrix M o).det := by
    rw [hGint', Real.log_mul (by positivity [hA.det_pos]) (by positivity), Real.log_inv,
      Real.log_sqrt hA.det_pos.le, Real.log_rpow (by positivity), hdet,
      Real.log_mul (pow_ne_zero _ hb.ne') (pow_ne_zero _ hpd.det_pos.ne'),
      Real.log_pow, Real.log_pow, Fintype.card_prod, Fintype.card_fin, hcard,
      Nat.cast_mul, Nat.cast_sub hcard', Nat.cast_sub hn', Real.log_div (by positivity) hb.ne']
    ring
  rw [hlogG] at hp
  have hεlog := log_one_sub_lower hε hε₁
  rw [Nat.cast_sub hcard'] at hp
  rw [Nat.cast_sub hcard']
  dsimp [D, R] at hp
  linarith

end SigmaModel.LocPin
