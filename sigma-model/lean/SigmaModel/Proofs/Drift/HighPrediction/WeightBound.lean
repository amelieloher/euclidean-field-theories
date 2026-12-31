module

public import SigmaModel.Proofs.Drift.HighPrediction.Expansion
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Drift.HighPrediction.TensorNorm

/-!
# Prediction weight bounds for `DriftHighPrediction`

L2366–L2369. Absorbing the fine displacement in the input exponential
leaves one inverse power of the side for each difference.
-/

public section

namespace SigmaModel.DriftHighPrediction

noncomputable section

/-- An entry estimate and a difference estimate with part of the input rate allocated
to the fine displacement. -/
structure RowEstimate {X Y : Type} (dist : X → X → ℝ) (dist' : Y → Y → ℝ)
    (block : X → Y) (p : X → Y → ℝ) (h a C L : ℝ) : Prop where
  value : ∀ x Y, |p x Y| ≤ C * Real.exp (-a * dist' (block x) Y)
  difference : ∀ x y Y, |p y Y - p x Y| ≤
    C / L * Real.exp (h / 12 * dist x y) * Real.exp (-a * dist' (block x) Y)

/-- Absorb the length factor and the exponent in the telescoped prediction difference. -/
theorem absorb_difference {L B h r t u : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hh : 0 < h)
    (ht : 0 ≤ t) (hrL : 8 * r / L ≤ h / 24) :
    B / L * t * Real.exp (u + 8 * r * t / L) ≤
      (B * (1 + 24 / h)) / L * Real.exp (h / 12 * t) * Real.exp u := by
  have ht' : t ≤ (24 / h) * Real.exp (h / 24 * t) := by
    have he := Real.add_one_le_exp (h / 24 * t)
    have he' : h / 24 * t ≤ Real.exp (h / 24 * t) := by linarith only [he]
    calc
      t = (24 / h) * (h / 24 * t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by positivity)
  have hE : Real.exp (8 * r * t / L) ≤ Real.exp (h / 24 * t) := by
    apply Real.exp_le_exp.mpr
    convert mul_le_mul_of_nonneg_right hrL ht using 1
    ring
  rw [Real.exp_add]
  calc
    _ = (B / L) * (t * Real.exp (8 * r * t / L)) * Real.exp u := by ring
    _ ≤ B / L * ((24 / h) * Real.exp (h / 24 * t) * Real.exp (h / 24 * t)) * Real.exp u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul ht' hE (Real.exp_nonneg _) (by positivity))
          (div_nonneg hB hL.le)) (Real.exp_nonneg _)
    _ = B * (24 / h) / L * Real.exp (h / 12 * t) * Real.exp u := by
      rw [mul_assoc (24 / h), ← Real.exp_add, show h / 24 * t + h / 24 * t = h / 12 * t by ring]
      ring
    _ ≤ _ := by gcongr; linarith

def differenceFactor {k : ℕ} (L : ℝ) (S : Finset (Fin k)) (i : Fin k) : ℝ :=
  if i ∈ S then L⁻¹ else 1

theorem differenceFactor_nonneg {k : ℕ} {L : ℝ} (hL : 0 ≤ L) (S : Finset (Fin k)) (i : Fin k) :
    0 ≤ differenceFactor L S i := by
  unfold differenceFactor
  split <;> positivity

theorem differenceFactor_prod_le {k : ℕ} {L : ℝ} (hL : 1 ≤ L) (S : Finset (Fin k)) :
    (∏ i, differenceFactor L S i) ≤ 1 := by
  calc
    _ ≤ ∏ _ : Fin k, (1 : ℝ) := Finset.prod_le_prod₀
      (fun i _ => differenceFactor_nonneg (zero_le_one.trans hL) S i) (fun i _ => by
        unfold differenceFactor
        split
        · exact inv_le_one_of_one_le₀ hL
        · rfl)
    _ = 1 := Finset.prod_const_one

theorem differenceFactor_univ {k : ℕ} (L : ℝ) :
    (∏ i : Fin k, differenceFactor L Finset.univ i) = (L ^ k)⁻¹ := by
  simp [differenceFactor]

private theorem row_weight_factor {X Y : Type} {dist : X → X → ℝ} {dist' : Y → Y → ℝ}
    {block : X → Y} {p : X → Y → ℝ} {h a C L D : ℝ}
    (hr : RowEstimate dist dist' block p h a C L) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : 0 ≤ h) (hD : 0 ≤ D) {k : ℕ} (I : Fin (k + 1) → Y)
    (S : Finset (Fin k)) (J : Fin (k + 1) → X)
    (hd : ∀ i, dist (J 0) (J i) ≤ D) (i : Fin k) :
    |if i ∈ S then p (J i.succ) (I i.succ) - p (J 0) (I i.succ) else p (J 0) (I i.succ)| ≤
      C * differenceFactor L S i * Real.exp (h / 12 * D) *
        Real.exp (-a * dist' (block (J 0)) (I i.succ)) := by
  unfold differenceFactor
  split
  · rw [← div_eq_mul_inv]
    refine (hr.difference (J 0) (J i.succ) (I i.succ)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hd i.succ) (by positivity))) (div_nonneg hC hL)
  · rw [mul_one]
    refine (hr.value (J 0) (I i.succ)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC
      (Real.one_le_exp (by positivity))) (Real.exp_nonneg _)

theorem expandedWeight_bound {X Y : Type} {dist : X → X → ℝ} {dist' : Y → Y → ℝ}
    {block : X → Y} {p : X → Y → ℝ} {h a C L D : ℝ}
    (hr : RowEstimate dist dist' block p h a C L) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : 0 ≤ h) (hD : 0 ≤ D) {k : ℕ} (hk : k ≤ 6) (I : Fin (k + 1) → Y)
    (S : Finset (Fin k)) (J : Fin (k + 1) → X) (hd : ∀ i, dist (J 0) (J i) ≤ D) :
    |expandedWeight p I S J| ≤ C ^ (k + 1) * (∏ i, differenceFactor L S i) *
      Real.exp (h / 2 * D) * ∏ i, Real.exp (-a * dist' (block (J 0)) (I i)) := by
  let E := Real.exp (h / 12 * D)
  let F (i : Fin (k + 1)) := Real.exp (-a * dist' (block (J 0)) (I i))
  let v (i : Fin k) := if i ∈ S then p (J i.succ) (I i.succ) - p (J 0) (I i.succ)
    else p (J 0) (I i.succ)
  have hp : (∏ i, |v i|) ≤ ∏ i, C * differenceFactor L S i * E * F i.succ :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => row_weight_factor hr hC hL hh hD I S J hd i)
  have hE : E ^ k ≤ Real.exp (h / 2 * D) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have ht := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 6 by exact_mod_cast hk)
      (show 0 ≤ h / 12 * D by positivity)
    linarith only [ht]
  unfold expandedWeight
  change |p (J 0) (I 0) * (∏ i, v i)| ≤ _
  rw [abs_mul, Finset.abs_prod]
  refine (mul_le_mul (hr.value (J 0) (I 0)) hp (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg hC (Real.exp_nonneg _))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfac : 0 ≤ ∏ i, differenceFactor L S i :=
    Finset.prod_nonneg fun i _ => differenceFactor_nonneg hL S i
  change C * F 0 * ((C ^ k * (∏ i, differenceFactor L S i)) * E ^ k * ∏ i : Fin k, F i.succ) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg (pow_nonneg hC _) hfac))
    (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
    (mul_nonneg hC (Real.exp_nonneg _))).trans_eq ?_
  change _ = C ^ (k + 1) * _ * Real.exp (h / 2 * D) * ∏ i, F i
  rw [Fin.prod_univ_succ, pow_succ]
  ring

end

end SigmaModel.DriftHighPrediction
