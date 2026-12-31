module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radially normalized extensions (P2:L1082–1084)

Their derivatives away from zero are related to those on unit fields by
coordinatewise dilation. This gives uniform local continuity on a closed
patch chart from the first site jets.
-/

public section

open SigmaModel.Compact
open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {X E : Type*} [Fintype X] [DecidableEq X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

omit [Fintype X] [DecidableEq X] [NormedSpace ℝ E] in
theorem normalizedExtension_pos_scale (U : Config X n → E)
    (v : X → Amb n) (a : X → ℝ) (ha : ∀ x, 0 < a x) :
    normalizedExtension U (fun x => a x • v x) = normalizedExtension U v := by
  classical
  by_cases hv : ∀ x, v x ≠ 0
  · have hv' : ∀ x, a x • v x ≠ 0 :=
      fun x => smul_ne_zero (ha x).ne' (hv x)
    rw [normalizedExtension, normalizedExtension, dite_eq_left hv', dite_eq_left hv]
    congr 1
    funext x
    apply Subtype.ext
    change hat (a x • v x) = hat (v x)
    unfold hat
    rw [norm_smul, Real.norm_of_nonneg (ha x).le, smul_smul]
    congr 1
    field_simp [(ha x).ne', norm_ne_zero_iff.mpr (hv x)]
  · have hv' : ¬ ∀ x, a x • v x ≠ 0 := by
      intro hh
      apply hv
      intro x h
      exact hh x (by simp [h])
    rw [normalizedExtension, normalizedExtension, dite_eq_right hv', dite_eq_right hv]

/-- Multiply each ambient coordinate by a scalar. -/
@[expose] def scaleSites (a : X → ℝ) : (X → Amb n) →L[ℝ] (X → Amb n) :=
  ContinuousLinearMap.pi fun x => a x • ContinuousLinearMap.proj x

omit [Fintype X] [DecidableEq X] in
@[simp] theorem scaleSites_apply (a : X → ℝ) (v : X → Amb n) (x : X) :
    scaleSites a v x = a x • v x := by
  simp [scaleSites]

omit [DecidableEq X] in
theorem fderiv_normalizedExtension_at (U : Config X n → E)
    (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (v : X → Amb n) (hv : v ∈ ambientChart D) :
    ∃ q : Config X n, q ∈ D ∧
      fderiv ℝ (normalizedExtension U) v =
        (fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n))).comp
          (scaleSites (fun x => ‖v x‖⁻¹)) := by
  obtain ⟨hnz, hq⟩ := hv
  let q : Config X n := fun x => unitSpin (v x) (hnz x)
  let A : (X → Amb n) →L[ℝ] (X → Amb n) := scaleSites (fun x => ‖v x‖⁻¹)
  have hA : A v = fun x => (q x : Amb n) := by
    funext x
    rfl
  have hq' := ambientChart_coe D q hq
  have hd := (hU.contDiffAt ((isOpen_ambientChart D hD).mem_nhds hq')).differentiableAt
    (by simp)
  have he : normalizedExtension U ∘ A = normalizedExtension U := by
    funext w
    exact normalizedExtension_pos_scale U w _ (fun x => inv_pos.mpr (norm_pos_iff.mpr (hnz x)))
  refine ⟨q, hq, ?_⟩
  conv_lhs => rw [← he]
  rw [fderiv_comp v (hA.symm ▸ hd) A.differentiableAt, A.fderiv, hA]

theorem norm_fderiv_of_site_jets (U : Config X n → E) (q : Config X n)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x (u : Amb n), ‖u‖ ≤ 1 → ‖jet U q ![x] ![u]‖ ≤ C) :
    ‖fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n))‖ ≤
      Fintype.card X * C := by
  let A := fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n))
  have hsing (x : X) (u : Amb n) (hu : ‖u‖ ≤ 1) : ‖A (Pi.single x u)‖ ≤ C := by
    simpa [jet, iteratedFDeriv_one_apply, A] using h x u hu
  have hsing' (x : X) (u : Amb n) : ‖A (Pi.single x u)‖ ≤ C * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · let w := ‖u‖⁻¹ • u
      have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr hu]
      have he : (Pi.single x u : X → Amb n) = ‖u‖ • (Pi.single x w : X → Amb n) := by
        ext y
        by_cases hxy : y = x
        · subst y
          simp [w, smul_smul, norm_ne_zero_iff.mpr hu]
        · simp [hxy]
      rw [he, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
      exact (mul_le_mul_of_nonneg_left (hsing x w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have he : u = ∑ x, Pi.single x (u x) := by
    ext x
    simp [Finset.sum_apply, Finset.sum_pi_single]
  conv_lhs => rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, C * ‖u x‖ := Finset.sum_le_sum fun x _ => hsing' x (u x)
    _ ≤ ∑ _x : X, C * ‖u‖ :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm u x) hC
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

theorem norm_fderiv_of_site_jets_off_sphere (U : Config X n → E)
    (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ q ∈ D, ∀ x (u : Amb n), ‖u‖ ≤ 1 → ‖jet U q ![x] ![u]‖ ≤ C)
    (v : X → Amb n) (hv : v ∈ ambientChart D)
    (hhalf : ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖) :
    ‖fderiv ℝ (normalizedExtension U) v‖ ≤ 2 * Fintype.card X * C := by
  obtain ⟨q, hq, he⟩ := fderiv_normalizedExtension_at U D hD hU v hv
  have hscale : ‖(scaleSites (fun x => ‖v x‖⁻¹) :
      (X → Amb n) →L[ℝ] (X → Amb n))‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro x
    rw [scaleSites_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h' : ‖v x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hhalf x]) (by norm_num)]
      linarith [hhalf x]
    exact mul_le_mul h' (norm_le_pi_norm w x) (norm_nonneg _) (by norm_num)
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ (normalizedExtension U) (fun x => (q x : Amb n))‖ *
        ‖(scaleSites (fun x => ‖v x‖⁻¹) : (X → Amb n) →L[ℝ] (X → Amb n))‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Fintype.card X * C) * 2 :=
      mul_le_mul (norm_fderiv_of_site_jets U q C hC (h q hq)) hscale (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [DecidableEq X] in
theorem iteratedFDeriv_normalizedExtension_at (U : Config X n → E)
    (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (v : X → Amb n) (hv : v ∈ ambientChart D) (m : ℕ) :
    ∃ q : Config X n, q ∈ D ∧
      iteratedFDeriv ℝ m (normalizedExtension U) v =
        ContinuousMultilinearMap.compContinuousLinearMap
          (iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n)))
          (fun _ => scaleSites (fun x => ‖v x‖⁻¹)) := by
  obtain ⟨hnz, hq⟩ := hv
  let q : Config X n := fun x => unitSpin (v x) (hnz x)
  let A : (X → Amb n) →L[ℝ] (X → Amb n) := scaleSites (fun x => ‖v x‖⁻¹)
  have hA : A v = fun x => (q x : Amb n) := by
    funext x
    rfl
  have hq' := ambientChart_coe D q hq
  have he : normalizedExtension U ∘ A = normalizedExtension U := by
    funext w
    exact normalizedExtension_pos_scale U w _ (fun x => inv_pos.mpr (norm_pos_iff.mpr (hnz x)))
  have ho := isOpen_ambientChart D hD
  have ha : A v ∈ ambientChart D := by rw [hA]; exact hq'
  have hc := A.iteratedFDerivWithin_comp_right hU ho.uniqueDiffOn
    (ho.preimage A.continuous).uniqueDiffOn ha (i := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m (ho.preimage A.continuous) ha,
    iteratedFDerivWithin_of_isOpen m ho ha, he, hA] at hc
  exact ⟨q, hq, hc⟩

theorem weighted_jet_off_sphere (U : Config X n → E)
    (D : Set (Config X n)) (hD : IsOpen D)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart D))
    (v : X → Amb n) (hv : v ∈ ambientChart D)
    (hhalf : ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖) {m : ℕ}
    (C : ℝ) (hC : 0 ≤ C) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (h : ∀ q ∈ D, ∀ (I : Fin m → X) (u : Fin m → Amb n),
      (∀ j, ‖u j‖ ≤ 1) → ‖jet U q I u‖ ≤ C * ∏ j, W (I j))
    (I : Fin m → X) (u : Fin m → Amb n) (hu : ∀ j, ‖u j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (normalizedExtension U) v (fun j => Pi.single (I j) (u j))‖ ≤
      (2 : ℝ) ^ m * C * ∏ j, W (I j) := by
  obtain ⟨q, hq, he⟩ := iteratedFDeriv_normalizedExtension_at U D hD hU v hv m
  rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hs (j : Fin m) :
      scaleSites (fun x => ‖v x‖⁻¹) (Pi.single (I j) (u j)) =
        ‖v (I j)‖⁻¹ • (Pi.single (I j) (u j) : X → Amb n) := by
    ext x
    by_cases hx : x = I j
    · subst x
      simp
    · simp [hx]
  simp_rw [hs, ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_of_nonneg
    (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))]
  have hp : ∏ j : Fin m, ‖v (I j)‖⁻¹ ≤ (2 : ℝ) ^ m := by
    calc
      _ ≤ ∏ _j : Fin m, (2 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
        intro j _
        rw [inv_le_comm₀ (by linarith [hhalf (I j)]) (by norm_num)]
        linarith [hhalf (I j)]
      _ = _ := by simp
  have hqj := h q hq I u hu
  unfold jet at hqj
  have hqj' : 0 ≤ C * ∏ j, W (I j) :=
    mul_nonneg hC (Finset.prod_nonneg fun j _ => hW (I j))
  exact (mul_le_mul hp hqj (norm_nonneg _) (by positivity)).trans_eq (by ring)

end SigmaModel.CompactLocalCentres
