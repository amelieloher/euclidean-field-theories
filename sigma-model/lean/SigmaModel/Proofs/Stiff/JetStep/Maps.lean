module

public import SigmaModel.Proofs.Stiff.JetStep.Torus
public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
public import SigmaModel.Proofs.Drift.MapFolding.SchurFold
public import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth
public import SigmaModel.Proofs.Drift.OneStep.BlockDiagonal
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# The finite coarse map on two inputs

For `ReferenceJetStep` (P2:L2985–3015). The three orders of the finite coarse map, the
correction bounds of `CompactFiniteMapRegularity` as entry bounds, and the diagonal terms.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped ENNReal Matrix
open SigmaModel.Pred

/-- The data required from a finite input tensor pair. -/
structure FiniteInput {d s : ℕ} [NeZero s] (A : DriftTensors d (Site s s)) (ρ M : ℝ) : Prop where
  boundF : TensorLe A.F ρ M
  boundG : TensorLe A.G ρ M
  multiF : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
    ∀ w, A.F I w = T w
  multiG : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
    ∀ w, A.G I w = T w
  transF : ∀ x I w, A.F (fun j => x + I j) w = A.F I w
  transG : ∀ x I w, A.G (fun j => x + I j) w = A.G I w

/-! ### The three orders of the finite map -/

section Formula

variable {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Orders four and six of the finite map in terms of its corrections. -/
theorem finiteMap_high (Q : Matrix Y X ℝ) (A : DriftTensors d X) (t : ℝ) (hQ : ∀ y, ∑ x, Q y x ≠ 0)
    (hF : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, A.F I w = T w)
    (hG : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, A.G I w = T w) :
    (∀ I w, driftFiniteMap Q A t 4 I w =
      (driftFiniteCorrections Q A 4).1 I w + t * (driftFiniteCorrections Q A 4).2 I w) ∧
    ∀ I w, driftFiniteMap Q A t 6 I w = (driftFiniteCorrections Q A 6).2 I w := by
  have h := fun n => DriftPlaneMap.gaussian_terms_smooth (n := n) Q A
    (Matrix.of A.K + Qᵀ * Q)⁻¹ hQ hF hG
  constructor
  · intro I w
    have e := DriftMapFold.finite_map_eq_corrections Q A t 4 (h _).1.contDiffAt
      (h _).2.contDiffAt I w
    simpa using e
  · intro I w
    have e := DriftMapFold.finite_map_eq_corrections Q A t 6 (h _).1.contDiffAt
      (h _).2.contDiffAt I w
    simpa using e

/-- Order two of the finite map at a symmetric Schur matrix. -/
theorem finiteMap_two (Q : Matrix Y X ℝ) (A : DriftTensors d X) (t : ℝ) (hQ : ∀ y, ∑ x, Q y x ≠ 0)
    (hF : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, A.F I w = T w)
    (hG : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, A.G I w = T w)
    (S : Matrix Y Y ℝ) (hS : 1 - Q * (Matrix.of A.K + Qᵀ * Q)⁻¹ * Qᵀ = S)
    (hsym : ∀ x y, S x y = S y x) (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftFiniteMap Q A t 2 I w = S (I 0) (I 1) * inner ℝ (w 0) (w 1) +
      t * (driftFiniteCorrections Q A 2).1 I w +
      t ^ 2 * (driftFiniteCorrections Q A 2).2 I w := by
  have h := fun n => DriftPlaneMap.gaussian_terms_smooth (n := n) Q A
    (Matrix.of A.K + Qᵀ * Q)⁻¹ hQ hF hG
  have e := DriftMapFold.finite_map_eq_corrections Q A t 2 (h _).1.contDiffAt
    (h _).2.contDiffAt I w
  rw [e]
  simp only [ite_true, hS]
  rw [DriftMapFold.quadratic_entry S hsym]

end Formula

/-! ### The block average -/

section Block

variable {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ} {a : ℕ → ℝ}

/-- The weighted average between the two squares of one observation. -/
@[expose] def stepAverage (φ : ℝ → ℝ) (L s : ℕ) [NeZero L] [NeZero s] :
    Matrix (Site s s) (Site (L * s) (L * s)) ℝ :=
  driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s)) (Periods.square s s)

private theorem average_eq (y : Site s s) (x : Site (L * s) (L * s)) :
    stepAverage φ L s y x = ∑ j : (ordinaryGrid φ L).block,
      if (Periods.square (L * s) (L * s)).siteOf (ordinaryGrid φ L) (Periods.square s s)
        y j.1 = x then (ordinaryGrid φ L).weight j.1 else 0 :=
  (Finset.sum_coe_sort (ordinaryGrid φ L).block fun k =>
    if (Periods.square (L * s) (L * s)).siteOf (ordinaryGrid φ L) (Periods.square s s)
      y k = x then (ordinaryGrid φ L).weight k else 0).symm

theorem average_row (ha : (ordinaryGrid φ L).IsRegular a) (y : Site s s) :
    ∑ x, stepAverage φ L s y x ≠ 0 := by
  have h : ∑ x, stepAverage φ L s y x = 1 := by
    simp_rw [average_eq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact ObsEnergy.grid_weight_sum ha
  rw [h]
  exact one_ne_zero

/-- At a common precision the fourth and sixth corrections differ by the prediction of the
difference of their top tensors. -/
theorem diagonal_terms (ha : (ordinaryGrid φ L).IsRegular a)
    (A B : DriftTensors d (Site (L * s) (L * s))) (hK : A.K = B.K)
    (hF : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, A.F I w = T w)
    (hF' : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, B.F I w = T w)
    (hG : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, A.G I w = T w)
    (hG' : ∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, B.G I w = T w) :
    let Q := stepAverage (s := s) φ L
    let C := (Matrix.of A.K + Qᵀ * Q)⁻¹
    ((∀ I w (p : Equiv.Perm (Fin 4)), (A.F - B.F) (I ∘ p) (w ∘ p) = (A.F - B.F) I w) →
      (driftFiniteCorrections Q A 4).1 - (driftFiniteCorrections Q B 4).1 =
        driftTensorPrediction (C * Qᵀ) (A.F - B.F)) ∧
    (A.F = B.F → (∀ I w (p : Equiv.Perm (Fin 6)), (A.G - B.G) (I ∘ p) (w ∘ p) = (A.G - B.G) I w) →
      (driftFiniteCorrections Q A 6).2 - (driftFiniteCorrections Q B 6).2 =
        driftTensorPrediction (C * Qᵀ) (A.G - B.G)) := by
  intro Q C
  have hw : ∑ j : (ordinaryGrid φ L).block, (ordinaryGrid φ L).weight j.1 = 1 :=
    ObsEnergy.grid_weight_sum ha
  have hQ : Q = fun y x => ∑ j : (ordinaryGrid φ L).block,
      if (Periods.square (L * s) (L * s)).siteOf (ordinaryGrid φ L) (Periods.square s s)
        y j.1 = x then (ordinaryGrid φ L).weight j.1 else 0 := by
    funext y x
    exact average_eq y x
  constructor
  · intro hsym
    have h := DriftMapOneStepBounds.block_quartic_sub _ hw
      (fun y (j : (ordinaryGrid φ L).block) => (Periods.square (L * s) (L * s)).siteOf
        (ordinaryGrid φ L) (Periods.square s s) y j.1) A B hK hF hF' hG hG' hsym
    rw [← hQ] at h
    exact h
  · intro hFeq hsym
    have h := DriftMapOneStepBounds.block_sextic_sub _ hw
      (fun y (j : (ordinaryGrid φ L).block) => (Periods.square (L * s) (L * s)).siteOf
        (ordinaryGrid φ L) (Periods.square s s) y j.1) A B hK hFeq hF hF' hG hG' hsym
    rw [← hQ] at h
    exact h

end Block

/-! ### The correction bounds -/

section Lipschitz

variable {d s m n : ℕ} [NeZero s] [NeZero n]

private theorem mix_zero {X : Type} (A B : DriftTensors d X) : A.mix B 0 = A := by
  obtain ⟨K, F, G⟩ := A
  simp [DriftTensors.mix]

private theorem mix_one {X : Type} (A B : DriftTensors d X) : A.mix B 1 = B := by
  obtain ⟨K, F, G⟩ := B
  simp [DriftTensors.mix]

/-- A correction line bound gives entry bounds for its two endpoints. -/
private theorem line_entries {c C e : ℝ} {δ : ℝ≥0∞}
    {D : ℝ → Fin 2 → DriftTensor d (Site s s) m} (hc : 0 ≤ c) (hC : 0 ≤ C) (he : 0 ≤ e)
    (h : DriftCorrectionLineBound (Periods.square s s).dist c C δ D)
    (hδ : δ ≤ ENNReal.ofReal e) (p : Fin 2) :
    TensorLe (D 1 p - D 0 p) (c / 2) (C * e) ∧ TensorLe (D 0 p) (c / 2) C := by
  constructor
  · refine tensorLe_of_periods hc (mul_nonneg hC he) ?_
    refine (h p).2.2.trans ?_
    rw [ENNReal.ofReal_mul hC]
    exact mul_le_mul' le_rfl hδ
  · refine tensorLe_of_periods hc hC ?_
    have h0 := (h p).2.1 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using h0

/-- The entry bounds for the corrections of one input and for their change. -/
structure CorrectionBounds (D D' : DriftTensor d (Site s s) m × DriftTensor d (Site s s) m)
    (ρ C e : ℝ) : Prop where
  change₁ : TensorLe (D'.1 - D.1) ρ (C * e)
  change₂ : TensorLe (D'.2 - D.2) ρ (C * e)
  size₁ : TensorLe D.1 ρ C
  size₂ : TensorLe D.2 ρ C

/-- The conclusion of `CompactFiniteMapRegularity` for one scalar pair and one square, read in
the graph distance. -/
theorem correction_bounds {Q : Matrix (Site s s) (Site n n) ℝ} {h h' B c C : ℝ}
    {κ κ' : Lattice → ℝ} (hh' : 0 < h') (hhh' : h' ≤ h) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hL : ∀ (A A' : DriftTensors d (Site n n)),
      A.K = planeFold n (convKer κ) → A'.K = planeFold n (convKer κ') →
      (∀ U ∈ ({A, A'} : Set (DriftTensors d (Site n n))), ∀ m, m = 4 ∨ m = 6 →
        driftTensorNorm (Periods.square n n).dist h' (U.entry m) ≤ ENNReal.ofReal B ∧
        (∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
          ∀ w, U.entry m I w = T w) ∧
        ∀ x I w, U.entry m (fun j => x + I j) w = U.entry m I w) →
      ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
        let δ := ∑ j ∈ ({2, 4, 6} : Finset ℕ),
          driftTensorNorm (Periods.square n n).dist (min h h' / 2) (A.entry j - A'.entry j)
        DriftCorrectionLineBound (Periods.square s s).dist c C δ (fun u p =>
          let D := driftFiniteCorrections Q (A.mix A' u) m
          if p = 0 then D.1 else D.2))
    {A A' : DriftTensors d (Site n n)} (hK : A.K = planeFold n (convKer κ))
    (hK' : A'.K = planeFold n (convKer κ')) (hA : FiniteInput A h' B)
    (hA' : FiniteInput A' h' B) {e₂ e₄ e₆ : ℝ} (h₂ : 0 ≤ e₂) (h₄ : 0 ≤ e₄) (h₆ : 0 ≤ e₆)
    (d₂ : MatrixLe (Matrix.of A.K - Matrix.of A'.K) h' e₂)
    (d₄ : TensorLe (A.F - A'.F) h' e₄) (d₆ : TensorLe (A.G - A'.G) h' e₆)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
    CorrectionBounds (driftFiniteCorrections Q A m) (driftFiniteCorrections Q A' m)
      (c / 2) C (e₂ + e₄ + e₆) := by
  have hinput : ∀ U ∈ ({A, A'} : Set (DriftTensors d (Site n n))), ∀ m, m = 4 ∨ m = 6 →
      driftTensorNorm (Periods.square n n).dist h' (U.entry m) ≤ ENNReal.ofReal B ∧
      (∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, U.entry m I w = T w) ∧
      ∀ x I w, U.entry m (fun j => x + I j) w = U.entry m I w := by
    intro U hU m hm
    have hU' : FiniteInput U h' B := by
      rcases hU with rfl | rfl
      · exact hA
      · exact hA'
    rcases hm with rfl | rfl
    · exact ⟨norm_periods_of_tensorLe hh'.le le_rfl hU'.boundF, hU'.multiF, hU'.transF⟩
    · exact ⟨norm_periods_of_tensorLe hh'.le le_rfl hU'.boundG, hU'.multiG, hU'.transG⟩
  have hline := hL A A' hK hK' hinput m hm
  have hmin : min h h' = h' := min_eq_right hhh'
  have hhalf : h' / 2 ≤ h' := by linarith
  have n₂ : driftTensorNorm (Periods.square n n).dist (h' / 2) (A.entry 2 - A'.entry 2) ≤
      ENNReal.ofReal e₂ := by
    refine norm_periods_of_tensorLe (by positivity) hhalf ?_
    have h := tensorLe_scalar (d := d) h₂ d₂
    intro I w hw
    have he : (A.entry 2 - A'.entry 2) I w =
        (Matrix.of A.K - Matrix.of A'.K) (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
      simp [DriftTensors.entry, sub_mul]
    rw [he]
    exact h I w hw
  have n₄ : driftTensorNorm (Periods.square n n).dist (h' / 2) (A.entry 4 - A'.entry 4) ≤
      ENNReal.ofReal e₄ := norm_periods_of_tensorLe (by positivity) hhalf d₄
  have n₆ : driftTensorNorm (Periods.square n n).dist (h' / 2) (A.entry 6 - A'.entry 6) ≤
      ENNReal.ofReal e₆ := norm_periods_of_tensorLe (by positivity) hhalf d₆
  have hδ : (∑ j ∈ ({2, 4, 6} : Finset ℕ), driftTensorNorm (Periods.square n n).dist
      (min h h' / 2) (A.entry j - A'.entry j)) ≤ ENNReal.ofReal (e₂ + e₄ + e₆) := by
    rw [hmin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ENNReal.ofReal_add (add_nonneg h₂ h₄) h₆,
      ENNReal.ofReal_add h₂ h₄, add_assoc (ENNReal.ofReal e₂)]
    exact add_le_add n₂ (add_le_add n₄ n₆)
  have he : 0 ≤ e₂ + e₄ + e₆ := add_nonneg (add_nonneg h₂ h₄) h₆
  have h1 := line_entries hc hC he hline hδ 0
  have h2 := line_entries hc hC he hline hδ 1
  simp only [mix_zero, mix_one, ite_true] at h1 h2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

end Lipschitz

end

end SigmaModel.ReferenceJetStep
