module

public import SigmaModel.Proofs.Tools.AngleGrowth.Parameters

/-!
Growth under iterated angle operators followed by a score contraction, as at L3939–L3946
and L3965–L3981. These estimates retain one power of the contraction amplitude per iteration
and allow the contraction coefficients themselves to have polynomial growth.
-/

public section

namespace SigmaModel.Tools

open Bg LiftFlatScore Finset
open scoped Matrix

noncomputable section

private theorem neg_contract_jet {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {x : E} {A B : ℝ}
    {w g : E → I → ℝ} (hw : ∀ i, JetAt r (fun y => w y i) x A)
    (hg : ∀ i, JetAt r (fun y => g y i) x B) :
    JetAt r (fun y => -(∑ i, w y i * g y i)) x
      ((Fintype.card I : ℝ) * (2 ^ r * A * B)) := by
  have h := (JetAt.sum univ (fun i _ => (hw i).mul (hg i))).smul (-1)
  simpa [smul_eq_mul] using h

/-- Iterates of a scalar angle homotopy contracted against a polynomially bounded field. -/
theorem gaussianG0_contract_iterate_growth (C A : ℝ) (D M r d a b J : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (s B η : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (w : (I → ℝ) → I → ℝ)
      (f : (I → ℝ) → ℝ), 1 ≤ s → 0 ≤ B → 0 ≤ η → P.PosSemidef →
      (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D → ‖m‖ ≤ A * s ^ M →
      (∀ i z, JetAt r (fun y => w y i) z (η * s ^ a * (1 + ‖z‖) ^ b)) →
      (∀ z, JetAt r f z (B * (1 + ‖z‖) ^ d)) →
      let T := fun g z => -(∑ i, w z i * gaussianG0 P m g z i)
      ∀ z, JetAt r (T^[J] f) z (K * B * η ^ J * s ^ e * (1 + ‖z‖) ^ (d + J * b)) := by
  induction J with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro I _ _ s B η P m w f hs hB hη hP hdiag hcard hm hw hf T z
    simpa using hf z
  | succ J ih =>
    obtain ⟨K, e, hK, hprev⟩ := ih
    let l := d + J * b
    let t := M * l + D * (l + 1)
    obtain ⟨G, hG, hnext⟩ := gaussianG0_growth C A D M r l hC hA
    refine ⟨(1 + A) * 2 ^ r * G * K, D + a + e + t, by positivity, ?_⟩
    intro I _ _ s B η P m w f hs hB hη hP hdiag hcard hm hw hf T z
    have h₀ := hprev s B η P m w f hs hB hη hP hdiag hcard hm hw hf
    have h₁ := hnext s (K * B * η ^ J * s ^ e) P m (T^[J] f) hs
      (by positivity) hP hdiag hcard hm h₀
    rw [Function.iterate_succ_apply']
    change JetAt r (fun y => -(∑ i, w y i * gaussianG0 P m (T^[J] f) y i)) z _
    refine (neg_contract_jet (fun i => hw i z) (fun i => h₁ i z)).mono ?_
    calc
      _ ≤ ((1 + A) * s ^ D) *
          (2 ^ r * (η * s ^ a * (1 + ‖z‖) ^ b) *
            (G * (K * B * η ^ J * s ^ e) * s ^ t * (1 + ‖z‖) ^ l)) := by
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by
        rw [Nat.succ_mul, ← add_assoc d, pow_add (1 + ‖z‖) (d + J * b) b,
          pow_succ η J]
        simp only [pow_add, l]
        ring

/-- Iterates of a vector angle homotopy contracted against a polynomially bounded field. -/
theorem gaussianG1_contract_iterate_growth (C A : ℝ) (D M r d a b J : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (s B η : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (w f : (I → ℝ) → I → ℝ),
      1 ≤ s → 0 ≤ B → 0 ≤ η → P.PosSemidef →
      (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D → ‖m‖ ≤ A * s ^ M →
      (∀ i z, JetAt r (fun y => w y i) z (η * s ^ a * (1 + ‖z‖) ^ b)) →
      (∀ j z, JetAt r (fun y => f y j) z (B * (1 + ‖z‖) ^ d)) →
      let T := fun g z j => -(∑ i, w z i * gaussianG1 P m g z i j)
      ∀ j z, JetAt r (fun y => (T^[J] f) y j) z
        (K * B * η ^ J * s ^ e * (1 + ‖z‖) ^ (d + J * b)) := by
  induction J with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro I _ _ s B η P m w f hs hB hη hP hdiag hcard hm hw hf T j z
    simpa using hf j z
  | succ J ih =>
    obtain ⟨K, e, hK, hprev⟩ := ih
    let l := d + J * b
    let t := M * l + D * (l + 1)
    obtain ⟨G, hG, hnext⟩ := gaussianG1_growth C A D M r l hC hA
    refine ⟨(1 + A) * 2 ^ r * G * K, D + a + e + t, by positivity, ?_⟩
    intro I _ _ s B η P m w f hs hB hη hP hdiag hcard hm hw hf T j z
    have h₀ := hprev s B η P m w f hs hB hη hP hdiag hcard hm hw hf
    have h₁ := hnext s (K * B * η ^ J * s ^ e) P m (T^[J] f) hs
      (by positivity) hP hdiag hcard hm h₀
    simp only [Function.iterate_succ_apply']
    change JetAt r (fun y => -(∑ i, w y i * gaussianG1 P m (T^[J] f) y i j)) z _
    refine (neg_contract_jet (fun i => hw i z) (fun i => h₁ i j z)).mono ?_
    calc
      _ ≤ ((1 + A) * s ^ D) *
          (2 ^ r * (η * s ^ a * (1 + ‖z‖) ^ b) *
            (G * (K * B * η ^ J * s ^ e) * s ^ t * (1 + ‖z‖) ^ l)) := by
        gcongr
        exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = _ := by
        rw [Nat.succ_mul, ← add_assoc d, pow_add (1 + ‖z‖) (d + J * b) b,
          pow_succ η J]
        simp only [pow_add, l]
        ring

open MeasureTheory ProbabilityTheory Set

/-- Iterates of scalar score contractions with joint parameter and coordinate derivatives. -/
theorem gaussianG0_param_contract_iterate_growth (A : ℝ) (D M r d a b J : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B η : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
      (W : (E × (I → ℝ)) → I → ℝ) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → 0 ≤ η → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) → (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ i w, w ∈ S → ∀ z, JetAt r (fun y => W y i) (w, z)
        (η * s ^ a * (1 + ‖z‖) ^ b)) →
      (∀ w ∈ S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) →
      let T := fun g p => -(∑ i, W p i *
        gaussianG0 (P p.1) (m p.1) (fun z => g (p.1, z)) p.2 i)
      ∀ p : E × (I → ℝ), p.1 ∈ S →
        JetAt r (T^[J] f) p (K * B * η ^ J * s ^ e * (1 + ‖p.2‖) ^ (d + J * b)) := by
  induction J with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro I E _ _ _ _ _ s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf T p hp
    simpa using hf p.1 hp p.2
  | succ J ih =>
    obtain ⟨K, e, hK, hprev⟩ := ih
    let l := d + J * b
    let t := (M + D) * (l + r + 1)
    obtain ⟨G, hG, hnext⟩ := gaussianG0_param_growth A D M r l hA
    have hA0 := zero_le_one.trans hA
    refine ⟨A * 2 ^ r * G * K, D + a + e + t, by positivity, ?_⟩
    intro I E _ _ _ _ _ s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf T p hp
    have h₀ := hprev s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf
    have h₁ := hnext s (K * B * η ^ J * s ^ e) S P m R (T^[J] f) hs
      (by positivity) hS hcard hLaw hm hR (fun w hw z => h₀ (w, z) hw)
    rw [Function.iterate_succ_apply']
    change JetAt r (fun y => -(∑ i, W y i *
      gaussianG0 (P y.1) (m y.1) (fun z => (T^[J] f) (y.1, z)) y.2 i)) p _
    refine (neg_contract_jet (fun i => hW i p.1 hp p.2) (fun i => h₁ i p hp)).mono ?_
    calc
      _ ≤ (A * s ^ D) * (2 ^ r * (η * s ^ a * (1 + ‖p.2‖) ^ b) *
          (G * (K * B * η ^ J * s ^ e) * s ^ t * (1 + ‖p.2‖) ^ l)) := by gcongr
      _ = _ := by
        rw [Nat.succ_mul, ← add_assoc d, pow_add (1 + ‖p.2‖) (d + J * b) b, pow_succ η J]
        simp only [pow_add, l]
        ring

/-- Iterates of vector score contractions with joint parameter and coordinate derivatives. -/
theorem gaussianG1_param_contract_iterate_growth (A : ℝ) (D M r d a b J : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B η : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (W f : (E × (I → ℝ)) → I → ℝ),
      1 ≤ s → 0 ≤ B → 0 ≤ η → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) → (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ i w, w ∈ S → ∀ z, JetAt r (fun y => W y i) (w, z)
        (η * s ^ a * (1 + ‖z‖) ^ b)) →
      (∀ j w, w ∈ S → ∀ z, JetAt r (fun y => f y j) (w, z) (B * (1 + ‖z‖) ^ d)) →
      let T := fun g p j => -(∑ i, W p i *
        gaussianG1 (P p.1) (m p.1) (fun z => g (p.1, z)) p.2 i j)
      ∀ j (p : E × (I → ℝ)), p.1 ∈ S →
        JetAt r (fun y => (T^[J] f) y j) p
          (K * B * η ^ J * s ^ e * (1 + ‖p.2‖) ^ (d + J * b)) := by
  induction J with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro I E _ _ _ _ _ s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf T j p hp
    simpa using hf j p.1 hp p.2
  | succ J ih =>
    obtain ⟨K, e, hK, hprev⟩ := ih
    let l := d + J * b
    let t := (M + D) * (l + r + 1)
    obtain ⟨G, hG, hnext⟩ := gaussianG1_param_growth A D M r l hA
    have hA0 := zero_le_one.trans hA
    refine ⟨A * 2 ^ r * G * K, D + a + e + t, by positivity, ?_⟩
    intro I E _ _ _ _ _ s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf T j p hp
    have h₀ := hprev s B η S P m R W f hs hB hη hS hcard hLaw hm hR hW hf
    have h₁ := hnext s (K * B * η ^ J * s ^ e) S P m R (T^[J] f) hs
      (by positivity) hS hcard hLaw hm hR (fun j w hw z => h₀ j (w, z) hw)
    simp only [Function.iterate_succ_apply']
    change JetAt r (fun y => -(∑ i, W y i *
      gaussianG1 (P y.1) (m y.1) (fun z => (T^[J] f) (y.1, z)) y.2 i j)) p _
    refine (neg_contract_jet (fun i => hW i p.1 hp p.2) (fun i => h₁ i j p hp)).mono ?_
    calc
      _ ≤ (A * s ^ D) * (2 ^ r * (η * s ^ a * (1 + ‖p.2‖) ^ b) *
          (G * (K * B * η ^ J * s ^ e) * s ^ t * (1 + ‖p.2‖) ^ l)) := by gcongr
      _ = _ := by
        rw [Nat.succ_mul, ← add_assoc d, pow_add (1 + ‖p.2‖) (d + J * b) b, pow_succ η J]
        simp only [pow_add, l]
        ring

end

end SigmaModel.Tools
