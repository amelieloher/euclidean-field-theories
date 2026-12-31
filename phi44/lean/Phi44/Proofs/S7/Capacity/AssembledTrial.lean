module

public import Phi44.Proofs.S7.Capacity.EnergyData
public import Phi44.Proofs.S7.Capacity.AssemblyForms
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembling the cutoff minimizers for a weighted column

Paper lines 1110–1115 and 1165. The screened and weighted square
forms use bounded overlap. The compensated form uses overlap for
nearby supports and exponential decay for distant supports.
-/

open Filter Matrix Finset

namespace Phi44.Proofs

/-- Uniform envelope convolution with one spare exponential rate. -/
public theorem capacity_envelope_convolution {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (W : TorusField N), (∀ x, 0 ≤ W x) →
    ∀ y : TorusSite N,
      ∑ z, Real.exp (-a * torusDist y z) * env (2 * a) W ![z] ≤ B * env (a / 2) W ![y] := by
  obtain ⟨B, hB, hmass⟩ := capacity_exp_mass (half_pos ha)
  refine ⟨B, hB, ?_⟩
  intro N _ W hW y
  simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ z, (W u * Real.exp (-(a / 2) * torusDist u y)) * Real.exp (-(a / 2) * torusDist y z) := by
      refine sum_le_sum fun z _ => ?_
      have h₁ : Real.exp (-a * torusDist y z) * (W u * Real.exp (-(2 * a) * torusDist u z)) =
          W u * Real.exp (-a * torusDist y z + -(2 * a) * torusDist u z) := by
        rw [Real.exp_add]; ring
      rw [h₁, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hW u)
      have hd := coercive_dist_triangle u z y
      rw [coercive_dist_comm z y] at hd
      linarith only [mul_le_mul_of_nonneg_left hd (half_pos ha).le,
        mul_nonneg ha.le (coercive_dist_nonneg u z)]
    _ ≤ _ := by
      rw [← mul_sum, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hmass N y) (mul_nonneg (hW u) (Real.exp_pos _).le)

/-- Construct a global trial for a sum of localized comparison fields.
The amplitude bound contains one factor of the inverse side. -/
public theorem capacity_assembled_trial_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) {r a γ M : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hγ : 0 < γ) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ A ≥ (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
      ∀ (N : ℕ) [NeZero b] [NeZero N], Odd b → 2 * a / (b : ℝ) ≤ r / 16 →
      ∀ (δ Λ ϱ : ℝ) (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      D.IsSymm → IsWeight w → CurvatureBounds γ δ Λ ϱ D w → CapacityAttained b ϱ δ D w →
      let P := D - δ • weightedLaplacian ϱ w
      let W := capacityWeight b ϱ δ D w
      (∀ x x', |P x x'| ≤ A * env r w ![x, x']) →
      (∀ y, 0 ≤ W y) →
      (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) →
      ∀ (y : TorusSite N) (s : ℝ) (F : TorusSite N → TorusField (b * N)),
      (∀ z x, F z x ≠ 0 → blockCutoff b z x ≠ 0) →
      (∀ z x, |F z x| ≤ (s / b) * Real.exp (-(a / 2) * torusDist y z)) →
      (∀ z x x', |F z x - F z x'| ≤
        ((s / b) * Real.exp (-(a / 2) * torusDist y z) / b) * torusDist x x') →
      ∃ u : TorusField (b * N), (u ⬝ᵥ (P *ᵥ u)) +
        coerciveEnergy b (u - (fun x => ∑ z, F z x * blockCutoff b z x)) +
        capacityR (r / 2) w u ≤ C * s ^ 2 * env (a / 2) W ![y] := by
  obtain ⟨C₀, hC₀, hOverlap⟩ := capacity_cutoff_overlap
  obtain ⟨H, hH, hMass⟩ := capacity_exp_mass (by norm_num : (0 : ℝ) < 1)
  obtain ⟨B, hB, hMul⟩ := capacity_trial_mul hr
  obtain ⟨J, hJ, hAssembly⟩ := capacity_form_assembly hr
  obtain ⟨D₀, hD₀, hMin⟩ := capacity_minimizer_cost_of hT hΔ (half_pos hr) ha γ hγ M hM
  obtain ⟨V, hV, hconv⟩ := capacity_envelope_convolution ha
  let L := Real.exp 10 * H
  let K := (L + 2 * C₀) * (9 / capacityConst + 1) + (C₀ + 1) * D₀
  have hc : 0 < capacityConst := by norm_num [capacityConst]
  have hL : 0 < L := by dsimp only [L]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K * V, by positivity, ?_⟩
  intro A hA
  filter_upwards [
    capacity_eventually_le_scaled (s := 1) (A := A * B * D₀) one_pos (by decide : 2 ≠ 0),
    capacity_eventually_le_scaled (s := r / 2) (A := A * J * C₀) (half_pos hr) (by decide : 1 ≠ 0)]
    with b hb₁ hb₂
  intro N _ _ hb hbr δ Λ ϱ D w hD hw hCurv hAtt P W hPe hW hmean y s F hSupp hVal hLip
  classical
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hs : 0 ≤ s := by
    have hh := (abs_nonneg _).trans (hVal y (scaleSite b y))
    rw [coercive_dist_self, mul_zero, Real.exp_zero, mul_one] at hh
    exact (div_nonneg_iff.mp hh).elim And.left (fun h => False.elim (hb₀.not_ge h.2))
  have hP : FormLE 0 P := by
    intro f
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans
      (capacity_compensated_form_lower hCurv f)
  have hPs : P.IsSymm := hD.sub ((capacity_weighted_symm ϱ w).smul _)
  obtain ⟨U, hU⟩ := hMin b N hb (hbr.trans_eq (by ring)) δ Λ ϱ D w hw hCurv hAtt hmean hW
  let u (z : TorusSite N) (x : TorusSite (b * N)) := F z x * U z x
  let g (z : TorusSite N) (x : TorusSite (b * N)) := F z x * blockCutoff b z x
  let e (z : TorusSite N) (x : TorusSite (b * N)) := F z x * (U z x - blockCutoff b z x)
  let a₀ (z : TorusSite N) := (s / b) * Real.exp (-(a / 2) * torusDist y z)
  let Z (z : TorusSite N) := (b : ℝ) ^ 2 * env (2 * a) W ![z]
  have hZ (z : TorusSite N) : 0 ≤ Z z :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le)
  have hu (z : TorusSite N) (x : TorusSite (b * N)) (hx : u z x ≠ 0) : blockCutoff b z x ≠ 0 :=
    hSupp z x (fun hh => hx (by simp only [u, hh, zero_mul]))
  have he (z : TorusSite N) (x : TorusSite (b * N)) (hx : e z x ≠ 0) : blockCutoff b z x ≠ 0 :=
    hSupp z x (fun hh => hx (by simp only [e, hh, zero_mul]))
  have hov (v : TorusSite N → TorusField (b * N))
      (hv : ∀ z x, v z x ≠ 0 → blockCutoff b z x ≠ 0) (x : TorusSite (b * N)) :
      ((univ.filter fun z => v z x ≠ 0).card : ℝ) ≤ C₀ :=
    (Nat.cast_le.mpr (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, hv z x (mem_filter.mp hz).2⟩)).trans
      (hOverlap b N x)
  have hnear (z : TorusSite N) : ((univ.filter fun z' => torusDist z z' ≤ 10).card : ℝ) ≤ L := by
    simp only [L]
    calc
      _ = ∑ _z' ∈ univ.filter (fun z' => torusDist z z' ≤ 10), (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ z' ∈ univ.filter (fun z' => torusDist z z' ≤ 10),
          Real.exp 10 * Real.exp (-(1 : ℝ) * torusDist z z') :=
        sum_le_sum fun z' hz' => by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          linarith only [(mem_filter.mp hz').2]
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)).trans (hMass N z)
  have hsep (z z' : TorusSite N) (x x' : TorusSite (b * N))
      (hz : ¬ torusDist z z' ≤ 10) (hx : u z x ≠ 0) (hx' : u z' x' ≠ 0) : (b : ℝ) ≤ torusDist x x' := by
    have h₁ := capacity_cutoff_radius z x (hu z x hx)
    have h₂ := capacity_cutoff_radius z' x' (hu z' x' hx')
    have h₃ := coercive_dist_triangle (scaleSite b z) x (scaleSite b z')
    have h₄ := coercive_dist_triangle x x' (scaleSite b z')
    have h₅ := torusDist1_le_two_dist (scaleSite b z) (scaleSite b z')
    rw [torusDist1_scaleSite, Nat.cast_mul] at h₅
    have h₆ := mul_le_mul_of_nonneg_left (torusDist_le_dist1 z z') hb₀.le
    rw [coercive_dist_comm (scaleSite b z) x] at h₃
    have h₇ := mul_lt_mul_of_pos_left (lt_of_not_ge hz) hb₀
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  have hs₁ : A * B * ((b : ℝ) ^ 2)⁻¹ * D₀ ≤ 1 := by
    rw [show A * B * ((b : ℝ) ^ 2)⁻¹ * D₀ = (A * B * D₀) / (b : ℝ) ^ 2 by ring, div_le_one (pow_pos hb₀ 2)]
    simpa only [one_mul] using hb₁
  have hs₂ : A * J * C₀ * Real.exp (-(r / 2) * (b : ℝ)) ≤ 1 := by
    have hstep := (show A * J * C₀ ≤ (r / 2) * (b : ℝ) by simpa only [pow_one] using hb₂).trans
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
    exact (mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le).trans_eq (by
      rw [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have htrial (z : TorusSite N) : (u z ⬝ᵥ (P *ᵥ u z)) + coerciveEnergy b (e z) ≤
      (9 / capacityConst + 1) * (a₀ z ^ 2 * Z z) := by
    have h := hMul (b * N) b (U z) (blockCutoff b z) w (F z) (fun x => (hw x).1)
      A (a₀ z) hA (by dsimp only [a₀]; positivity) (hVal z) (hLip z) P hP hPe
    have heq : u z - g z = e z := by
      funext x
      simp only [u, g, e, Pi.sub_apply, mul_sub]
    change (u z ⬝ᵥ (P *ᵥ u z)) + coerciveEnergy b (u z - g z) ≤ _ at h
    rw [heq, show capacityTrialEnergy _ P (blockCutoff b z) (U z) =
      capacityObjective b ϱ δ D w z (U z) from rfl, (hU z).1] at h
    have ht₁ : 9 * ((b : ℝ) ^ 2 / capacityConst * W z) ≤ (9 / capacityConst) * Z z := by
      dsimp only [Z]
      have hsingle : W z ≤ env (2 * a) W ![z] := by
        have h := single_le_sum (f := fun z' => W z' * Real.exp (-(2 * a) * torusDist z' z))
          (fun z' _ => mul_nonneg (hW z') (Real.exp_pos _).le) (mem_univ z)
        simpa only [env, Fin.sum_univ_one, Matrix.cons_val_zero, coercive_dist_self, mul_zero, Real.exp_zero,
          mul_one] using h
      rw [show 9 * ((b : ℝ) ^ 2 / capacityConst * W z) =
        ((9 / capacityConst) * (b : ℝ) ^ 2) * W z by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    have ht₂ : A * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w (U z) ≤ Z z := by
      refine (mul_le_mul_of_nonneg_left (hU z).2 (by positivity)).trans ?_
      change _ ≤ Z z
      rw [show A * B * ((b : ℝ) ^ 2)⁻¹ * (D₀ * (b : ℝ) ^ 2 * env (2 * a) W ![z]) =
        (A * B * ((b : ℝ) ^ 2)⁻¹ * D₀) * Z z by dsimp only [Z]; ring]
      exact mul_le_of_le_one_left (hZ z) hs₁
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add ht₁ ht₂) (sq_nonneg _)).trans_eq (by ring))
  have hrw (z : TorusSite N) : capacityR (r / 2) w (u z) ≤ D₀ * (a₀ z ^ 2 * Z z) := by
    have hh : capacityR (r / 2) w (u z) ≤ a₀ z ^ 2 * capacityR (r / 2) w (U z) := by
      simp only [capacityR, mul_sum, u]
      refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
      rw [mul_pow, mul_left_comm (a₀ z ^ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hVal z x') 2)
        (sq_nonneg _)) (mul_nonneg (hw x).1 (Real.exp_pos _).le)
    exact hh.trans ((mul_le_mul_of_nonneg_left (hU z).2 (sq_nonneg _)).trans_eq (by dsimp only [Z]; ring))
  refine ⟨fun x => ∑ z, u z x, ?_⟩
  have hp := hAssembly (b * N) P w hPs hP (fun x => (hw x).1) A hA hPe u
    (fun z z' => torusDist z z' ≤ 10) L C₀ b
    (fun z z' => by rw [coercive_dist_comm z z']) hnear (hov u hu) hsep
  have hq := capacity_screened_assembly b hC₀.le e (hov e he)
  have hR := capacity_R_assembly (r / 2) w (fun x => (hw x).1) u (hov u hu)
  have hd : (fun x => ∑ z, u z x) - (fun x => ∑ z, g z x) = fun x => ∑ z, e z x := by
    funext x
    simp only [Pi.sub_apply, ← sum_sub_distrib, u, g, e, mul_sub]
  rw [hd]
  have hnR : 0 ≤ ∑ z, capacityR (r / 2) w (u z) :=
    sum_nonneg fun _ _ => sum_nonneg fun x _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hw x).1 (Real.exp_pos _).le) (sq_nonneg _)
  have hnE : 0 ≤ ∑ z, coerciveEnergy b (e z) :=
    sum_nonneg fun z _ => coercive_energy_nonneg b (e z)
  have hnP : 0 ≤ ∑ z, u z ⬝ᵥ (P *ᵥ u z) :=
    sum_nonneg fun z _ => by simpa only [zero_mulVec, dotProduct_zero] using hP (u z)
  have hS := sum_le_sum (s := univ) (fun z _ => htrial z)
  have hR' := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun z _ => hrw z))
    (show 0 ≤ C₀ + 1 by positivity)
  have he₁ := mul_le_mul_of_nonneg_left hS (show 0 ≤ L + 2 * C₀ by positivity)
  simp only [sum_add_distrib, ← mul_sum] at he₁ hR'
  have hbig := mul_le_of_le_one_left hnR hs₂
  have hsums : (∑ z, a₀ z ^ 2 * Z z) ≤ s ^ 2 * (V * env (a / 2) W ![y]) := by
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (hconv N W hW y) (sq_nonneg _))
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [a₀, Z]
    rw [mul_pow, ← Real.exp_nat_mul, div_pow]
    push_cast
    rw [show 2 * (-(a / 2) * torusDist y z) = -a * torusDist y z by ring]
    field_simp [hb₀.ne']
  have hmain : (fun x => ∑ z, u z x) ⬝ᵥ (P *ᵥ fun x => ∑ z, u z x) +
      coerciveEnergy b (fun x => ∑ z, e z x) + capacityR (r / 2) w (fun x => ∑ z, u z x) ≤
      K * ∑ z, a₀ z ^ 2 * Z z := by
    dsimp only [K]
    linarith only [hp, hq, hR, hbig, he₁, hR', mul_nonneg hL.le hnE,
      mul_nonneg (show 0 ≤ 2 * C₀ by positivity) hnP]
  exact hmain.trans ((mul_le_mul_of_nonneg_left hsums hK.le).trans_eq (by ring))

end Phi44.Proofs
