module

public import Phi44Eps.Proofs.S10.Compare.State
import Phi44Eps.Proofs.S10.Calculus.JoinForm
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Compare.Linear
import Phi44Eps.Proofs.S10.Compare.Moves
import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The image of a late law under an orthogonal map

Paper `paper/phi44eps.tex`, lines 3700–3712. The equations of Section 7 with the kernel of `ℝ³` are invariant under the orthogonal maps `O` of `ℝ³`. The norms change by an absolute factor.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm

variable {m : ℕ}

theorem map_add_signed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) : (μ + ν).map φ = μ.map φ + ν.map φ := by
  refine VectorMeasure.ext fun s hs => ?_
  simp only [VectorMeasure.map_apply _ hφ hs, _root_.add_apply]

theorem map_smul_signed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (c : ℝ) (μ : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) : (c • μ).map φ = c • μ.map φ := by
  refine VectorMeasure.ext fun s hs => ?_
  simp only [VectorMeasure.map_apply _ hφ hs, _root_.smul_apply]

theorem map_sum_signed {X Y κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] (s : Finset κ) (μ : κ → SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    (∑ k ∈ s, μ k).map φ = ∑ k ∈ s, (μ k).map φ := by
  refine VectorMeasure.ext fun t ht => ?_
  simp only [VectorMeasure.map_apply _ hφ ht, FunLike.coe_sum, Finset.sum_apply]

theorem map_univ_signed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) : μ.map φ Set.univ = μ Set.univ := by
  rw [VectorMeasure.map_apply _ hφ MeasurableSet.univ, Set.preimage_univ]

section Rotate

variable (O : Space ≃ₗᵢ[ℝ] Space)

private theorem mO : Measurable (O : Space → Space) := O.continuous.measurable

private theorem rot_sub (μ ν : SignedMeasure (Fin m → Space)) : (μ - ν).map (rotateConfig O) = μ.map (rotateConfig O) - ν.map (rotateConfig O) := (map_sub_signed μ ν (measurable_rotateConfig O)).symm

private theorem rot_add (μ ν : SignedMeasure (Fin m → Space)) : (μ + ν).map (rotateConfig O) = μ.map (rotateConfig O) + ν.map (rotateConfig O) := map_add_signed μ ν (measurable_rotateConfig O)

private theorem rot_smul (c : ℝ) (μ : SignedMeasure (Fin m → Space)) : (c • μ).map (rotateConfig O) = c • μ.map (rotateConfig O) := map_smul_signed c μ (measurable_rotateConfig O)

private theorem rot_sum {κ : Type*} (s : Finset κ) (μ : κ → SignedMeasure (Fin m → Space)) : (∑ k ∈ s, μ k).map (rotateConfig O) = ∑ k ∈ s, (μ k).map (rotateConfig O) :=
  map_sum_signed s μ (measurable_rotateConfig O)

private theorem rot_update {κ : Type*} [DecidableEq κ] (P η : SignedMeasure Space) (j : κ) :
    (fun i => (Function.update (fun _ : κ => P) j η i).map O) = Function.update (fun _ => P.map O) j (η.map O) := by
  funext i
  by_cases hi : i = j
  · subst hi; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

theorem star4_rotate (η : Fin 4 → SignedMeasure Space) : (star4 η).map (rotateConfig O) = star4 fun i => (η i).map O := tree_rotate O _ _

theorem quarticT_rotate (P : SignedMeasure Space) : (quarticT P).map (rotateConfig O) = quarticT (P.map O) := star4_rotate O _

theorem quarticD_rotate (P η : SignedMeasure Space) : (quarticD P η).map (rotateConfig O) = quarticD (P.map O) (η.map O) := by
  rw [quarticD, rot_sum]
  exact sum_congr rfl fun j _ => by rw [star4_rotate, rot_update]

theorem pair6_rotate (B : Finset (Fin 6)) (η₀ : SignedMeasure Space) (η : Fin 6 → SignedMeasure Space) : (pair6 B η₀ η).map (rotateConfig O) = pair6 B (η₀.map O) fun i => (η i).map O := by
  rw [pair6, tree_rotate, pair6]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem sexticT_rotate (P : SignedMeasure Space) (B : Finset (Fin 6)) : (sexticT P B).map (rotateConfig O) = sexticT (P.map O) B := pair6_rotate O _ _ _

theorem sexticD_rotate (P η : SignedMeasure Space) (B : Finset (Fin 6)) : (sexticD P η B).map (rotateConfig O) = sexticD (P.map O) (η.map O) B := by
  rw [sexticD, rot_add, rot_sum, pair6_rotate]
  congr 1
  exact sum_congr rfl fun j _ => by rw [pair6_rotate, rot_update]

theorem contact_mass_rotate (μ : SignedMeasure (Fin (m + 2) → Space)) : contact (μ.map (rotateConfig O)) Set.univ = contact μ Set.univ := by
  rw [contact_rotate, map_univ_signed _ (measurable_rotateConfig O)]

theorem loop3_rotate (P : SignedMeasure Space) : loop3 (P.map O) = loop3 P := by
  rw [loop3, loop3, ← contact_mass_rotate O (treeMeasure (fun _ : Fin 3 => ({2} : Finset (Fin 3))) fun _ => P), tree_rotate]

theorem site_conv_rotate (P Q : SignedMeasure Space) : (signedConv P Q).map O = signedConv (P.map O) (Q.map O) := map_signedConv (mO O) (map_add O) P Q

theorem jumps_rotate (Q : SignedMeasure Space) (j : ℝ) (μ : SignedMeasure (Fin m → Space)) : (jumps Q j μ).map (rotateConfig O) = jumps (Q.map O) j (μ.map (rotateConfig O)) := by
  rw [jumps, rot_smul, rot_sum, jumps]
  congr 1
  exact sum_congr rfl fun i _ => by rw [rot_sub, conv_rotate, edge_rotate]

theorem even_rotate {P : SignedMeasure Space} (h : P.map (fun v => -v) = P) : (P.map O).map (fun v => -v) = P.map O := by
  refine VectorMeasure.ext fun s hs => ?_
  have h1 : (O : Space → Space) ⁻¹' ((fun v => -v) ⁻¹' s) = (fun v => -v) ⁻¹' ((O : Space → Space) ⁻¹' s) := by
    ext v
    simp only [Set.mem_preimage, map_neg]
  rw [VectorMeasure.map_apply _ measurable_neg hs, VectorMeasure.map_apply _ (mO O) (measurable_neg hs), VectorMeasure.map_apply _ (mO O) hs, h1,
    ← VectorMeasure.map_apply _ measurable_neg (mO O hs), h]

theorem etaModel_rotate (a : ℝ) (L : LateData) : (L.rotate O).etaModel a = (L.etaModel a).map (rotateConfig O) := by
  rw [LateData.etaModel, LateData.etaModel, rot_sub, rot_smul, rot_smul, ← displacement_rotate, ← contact_rotate]
  rfl

theorem quarticModel_rotate (a : ℝ) (L : LateData) : (L.rotate O).quarticModel a = (L.quarticModel a).map (rotateConfig O) := by
  rw [LateData.quarticModel, LateData.quarticModel, rot_sub, rot_sub, rot_smul, rot_smul, rot_smul, quarticT_rotate, quarticD_rotate, ← contact_rotate]
  rfl

theorem sexticModel_rotate (a : ℝ) (L : LateData) : (L.rotate O).sexticModel a = (L.sexticModel a).map (rotateConfig O) := by
  rw [LateData.sexticModel, LateData.sexticModel, rot_sub, rot_smul, rot_smul, rot_sub, rot_sum, rot_sum, rot_smul, ← contact_rotate]
  have h1 (B : Finset (Fin 6)) : (join B L.M2 L.M2 - (36 * L.g ^ 2) • join B (quarticT L.P) (quarticT L.P)).map (rotateConfig O) =
      join B (L.rotate O).M2 (L.rotate O).M2 - (36 * L.g ^ 2) • join B (quarticT (L.rotate O).P) (quarticT (L.rotate O).P) := by
    rw [rot_sub, rot_smul, ← join_rotate, ← join_rotate, quarticT_rotate]
    rfl
  have h2 (B : Finset (Fin 6)) : (L.g ^ 2 • sexticD L.P L.eta B + (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) • sexticT L.P B).map (rotateConfig O) =
      L.g ^ 2 • sexticD (L.rotate O).P (L.rotate O).eta B + (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) • sexticT (L.rotate O).P B := by
    rw [rot_add, rot_smul, rot_smul, sexticD_rotate, sexticT_rotate]
    rfl
  simp only [h1, h2]
  rfl

theorem heat_rotate_signed : (signedDiff heatLaw 0).map O = signedDiff heatLaw 0 := by
  refine ext_integral fun f hf hB => ?_
  have hfin := isFiniteMeasure_heatLaw
  have h1 (μ : Measure Space) [IsFiniteMeasure μ] {f : Space → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) : ∫ᵛ v, f v ∂•(signedDiff μ 0) = ∫ v, f v ∂μ := by
    rw [integral_signedDiff μ 0 (Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hB)) (integrable_zero_measure), integral_zero_measure, sub_zero]
  rw [integral_map_bdd _ (mO O) hf hB, h1 _ (f := fun x => f (O x)) (hf.comp (mO O)) fun _ => hB _, h1 _ hf hB]
  exact (heatLaw_rotate O).integral_comp O.toHomeomorph.measurableEmbedding f

end Rotate

private theorem turn_scale {T C x y z : ℝ≥0∞} {t : ℝ≥0∞} (h : x ≤ t * y) (ht : t ≤ T) (hy : y ≤ C * z) : x ≤ T * C * z :=
  h.trans ((mul_le_mul' ht hy).trans_eq (mul_assoc _ _ _).symm)

/-- **The rotated law.** -/
theorem exists_rotate : ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ {C e s : ℝ≥0∞} {a b t : ℝ} {L : LateData}, IsLate C e s a b t L → C ≤ T * C ∧ ∀ O : Space ≃ₗᵢ[ℝ] Space, IsLate (T * C) e s a b t (L.rotate O) := by
  have ht (m : ℕ) := turn_ne_top m
  set T : ℝ≥0∞ := 1 + turn 2 + turn 4 + turn 6 with hT
  have t1 : 1 ≤ T := by rw [hT, add_assoc, add_assoc]; exact le_self_add
  have t2 : turn 2 ≤ T := by rw [hT, add_assoc, add_assoc]; exact le_self_add.trans (le_add_of_nonneg_left zero_le)
  have t4 : turn 4 ≤ T := by rw [hT, add_assoc]; exact le_self_add.trans (le_add_of_nonneg_left zero_le)
  have t6 : turn 6 ≤ T := le_add_of_nonneg_left zero_le
  refine ⟨T, by finiteness [ht 2, ht 4, ht 6], fun {C e s a b t L} h => ?_⟩
  have hC : C ≤ T * C := le_mul_of_one_le_left' t1
  have k0 {x : ℝ≥0∞} (hx : x ≤ C) : x ≤ T * C := hx.trans hC
  have k1 {x z : ℝ≥0∞} (hx : x ≤ C * z) : x ≤ T * C * z := hx.trans (mul_le_mul' hC le_rfl)
  refine ⟨hC, fun O => ?_⟩
  have hO : Measurable (O : Space → Space) := O.continuous.measurable
  have hOm (m : ℕ) : Measurable (rotateConfig (m := m) O) := measurable_rotateConfig O
  have z4 {μ : SignedMeasure (Fin 4 → Space)} (h : configNorm μ = 0) : configNorm (μ.map (rotateConfig O)) = 0 :=
    le_antisymm ((configNorm_rotate_le (by norm_num) O μ).trans_eq (by rw [h, mul_zero])) zero_le
  have z6 {μ : SignedMeasure (Fin 6 → Space)} (h : configNorm μ = 0) : configNorm (μ.map (rotateConfig O)) = 0 :=
    le_antisymm ((configNorm_rotate_le (by norm_num) O μ).trans_eq (by rw [h, mul_zero])) zero_le
  exact
    { a_le := k0 h.a_le
      b_le := k0 h.b_le
      y_le := k0 h.y_le
      x_eq := h.x_eq
      g_le := k1 h.g_le
      P_one := k0 ((dOne_rotate_le O _).trans h.P_one)
      P_mass := (map_univ_signed _ hO).trans h.P_mass
      P_even := even_rotate O h.P_even
      K_one := k0 ((dOne_rotate_le O _).trans h.K_one)
      K_mass := (map_univ_signed _ hO).trans h.K_mass
      K_even := even_rotate O h.K_even
      K_near := by
        change displacementNorm (L.K.map O - signedDiff heatLaw 0) ≤ _
        rw [← heat_rotate_signed O]
        exact turn_scale (displacementNorm_rotate_sub_le O _ _) t2 h.K_near
      eta_one := k1 ((dOne_rotate_le O _).trans h.eta_one)
      eta_even := even_rotate O h.eta_even
      M2_one := k1 ((cOne_rotate_le O _).trans h.M2_one)
      M3_one := k1 ((cOne_rotate_le O _).trans h.M3_one)
      M4_one := k1 ((cOne_rotate_le O _).trans h.M4_one)
      E4_one := k1 ((cOne_rotate_le O _).trans h.E4_one)
      E4_norm := turn_scale (configNorm_rotate_le (by norm_num) O _) t4 h.E4_norm
      E4_mass := (map_univ_signed _ (hOm 4)).trans h.E4_mass
      E6_one := k1 ((cOne_rotate_le O _).trans h.E6_one)
      g_eq := (map_univ_signed _ (hOm 4)).trans h.g_eq
      rho_eq := by
        change ‖L.rho - a * L.y * L.x ^ 2 / 2 * contact (L.M2.map (rotateConfig O)) Set.univ‖ₑ ≤ _
        rw [contact_mass_rotate]
        exact k1 h.rho_eq
      tau_eq := by
        change ‖L.tau - a * L.y * L.x / 12 * contact (L.M3.map (rotateConfig O)) Set.univ‖ₑ ≤ _
        rw [contact_mass_rotate]
        exact k1 h.tau_eq
      eta_eq := by
        rw [etaModel_rotate]
        change configNorm ((L.eta.map O).map displacementConfig - _) ≤ _
        rw [displacement_rotate]
        exact turn_scale (configNorm_rotate_sub_le (by norm_num) O _ _) t2 h.eta_eq
      E4_eq := by
        have h1 := z4 h.E4_eq
        rw [rot_sub, rot_sub, rot_smul, quarticT_rotate] at h1
        exact h1
      F4_eq := by
        rw [quarticModel_rotate]
        exact turn_scale (configNorm_rotate_sub_le (by norm_num) O _ _) t4 h.F4_eq
      F6_eq := by
        rw [sexticModel_rotate]
        exact turn_scale (configNorm_rotate_sub_le (by norm_num) O _ _) t6 h.F6_eq
      beta_eq := by
        change ‖L.beta - 18 * a * L.y * L.x ^ 2 * loop3 (L.P.map O)‖ₑ ≤ _
        rw [loop3_rotate]
        exact k1 h.beta_eq
      er_eq := by
        change ‖L.er - (2 * a * L.y * L.x ^ 2 * L.g * contact (L.E4.map (rotateConfig O)) Set.univ - a * L.y * L.x / 12 * contact (L.E6.map (rotateConfig O)) Set.univ)‖ₑ ≤ _
        rw [contact_mass_rotate, contact_mass_rotate]
        exact k1 h.er_eq
      Pdot_eq := by
        change L.Pdot.map O = (a * L.y) • (signedConv (signedConv (L.P.map O) (L.K.map O)) (L.P.map O) - L.P.map O) + L.eta.map O
        rw [h.Pdot_eq, map_add_signed _ _ hO, map_smul_signed _ _ hO, ← map_sub_signed _ _ hO, site_conv_rotate, site_conv_rotate]
      eta_mass := (map_univ_signed _ hO).trans h.eta_mass
      E4dot_eq := by
        have h1 := z4 h.E4dot_eq
        rw [rot_sub, rot_add, rot_add, rot_smul, jumps_rotate, site_conv_rotate] at h1
        exact h1
      E4dot_mass := (map_univ_signed _ (hOm 4)).trans h.E4dot_mass
      E6dot_eq := by
        have h1 := z6 h.E6dot_eq
        rw [rot_sub, rot_add, rot_sub, rot_smul, jumps_rotate, site_conv_rotate] at h1
        exact h1 }

private theorem map_id_signed {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X) {φ : X → X} (h : φ = id) : μ.map φ = μ := by
  rw [h]
  exact VectorMeasure.map_id μ

theorem rotate_refl (L : LateData) : L.rotate (LinearIsometryEquiv.refl ℝ Space) = L := by
  have h1 (μ : SignedMeasure Space) : μ.map (LinearIsometryEquiv.refl ℝ Space) = μ := map_id_signed μ rfl
  have h2 {m : ℕ} (μ : SignedMeasure (Fin m → Space)) : μ.map (rotateConfig (LinearIsometryEquiv.refl ℝ Space)) = μ := map_id_signed μ rfl
  simp only [LateData.rotate, h1, h2]

end Phi44Eps.Proofs.Compare
