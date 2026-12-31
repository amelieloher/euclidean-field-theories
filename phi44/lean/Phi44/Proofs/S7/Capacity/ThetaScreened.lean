module

public import Phi44.Proofs.S7.Capacity.ThetaBound
public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Phi44.Proofs.S7.Coercive.Blocks
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screened upper bound with reciprocal multipliers

Combine the row sum and difference bounds for the precision with
the block observation bound of paper lines 1174–1175.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem capacity_row_sum_constant {N : ℕ} [NeZero N]
    (S : Matrix (TorusSite N) (TorusSite N) ℝ) (hS : IsConvolution S) (x : TorusSite N) :
    ∑ y, S x y = ∑ y, S 0 y := by
  calc
    _ = ∑ y, S (x + -x) (y + -x) := sum_congr rfl fun y _ => (hS (-x) x y).symm
    _ = _ := by
      simp only [add_neg_cancel]
      exact Equiv.sum_comp (Equiv.addRight (-x)) (S 0)

private theorem capacity_sqrt_mass {b N : ℕ} [NeZero b] [NeZero N] (f : TorusField N) :
    ((b : ℝ)⁻¹ * Real.sqrt (∑ x, f x ^ 2)) ≤ Real.sqrt (coerciveEnergy b f) := by
  have hh : coerciveMass b f ≤ coerciveEnergy b f := by
    rw [coercive_energy_eq]
    exact le_add_of_nonneg_left (coercive_laplacian_nonneg f)
  refine (le_of_eq ?_).trans (Real.sqrt_le_sqrt hh)
  unfold coerciveMass
  rw [Real.sqrt_mul (by positivity), ← inv_pow, Real.sqrt_sq (by positivity)]

private theorem capacity_block_observation_bound_of (hT : GaussianReference.planeWave.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ψ u v : TorusField (b * N))
    (hψ : ∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') :
    |capacityConjugated ψ ((blockAvg b N)ᵀ * blockAvg b N) u v| ≤
      Real.exp 2 * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v)) := by
  let T := blockAvg b N
  let f (z : TorusSite N) (x : TorusSite (b * N)) := Real.exp (ψ x - ψ (scaleSite b z)) * u x
  let g (z : TorusSite N) (x : TorusSite (b * N)) := Real.exp (ψ (scaleSite b z) - ψ x) * v x
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have he (z : TorusSite N) (x : TorusSite (b * N)) (hx : inBlock b z x) :
      |ψ x - ψ (scaleSite b z)| ≤ 1 := by
    have hh := (hψ x (scaleSite b z)).trans (mul_le_mul_of_nonneg_left
      (coercive_block_radius z x hx) (div_nonneg hη hb₀.le))
    rw [div_mul_cancel₀ _ hb₀.ne'] at hh
    exact hh.trans hη'
  have hrow (z : TorusSite N) :
      (T *ᵥ fun x => Real.exp (ψ x) * u x) z * (T *ᵥ fun x => Real.exp (-ψ x) * v x) z =
        (T *ᵥ f z) z * (T *ᵥ g z) z := by
    have h₁ : (fun x => Real.exp (ψ x) * u x) = Real.exp (ψ (scaleSite b z)) • f z := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, f, ← mul_assoc, ← Real.exp_add]
      rw [show ψ (scaleSite b z) + (ψ x - ψ (scaleSite b z)) = ψ x by ring]
    have h₂ : (fun x => Real.exp (-ψ x) * v x) = Real.exp (-ψ (scaleSite b z)) • g z := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, g, ← mul_assoc, ← Real.exp_add]
      rw [show -ψ (scaleSite b z) + (ψ (scaleSite b z) - ψ x) = -ψ x by ring]
    rw [h₁, h₂, mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hbound (h : TorusSite N → TorusField (b * N)) (p : TorusField (b * N))
      (hp : ∀ z x, inBlock b z x → h z x ^ 2 ≤ Real.exp 2 * p x ^ 2) :
      ∑ z, ((T *ᵥ h z) z) ^ 2 ≤ Real.exp 2 * coerciveEnergy b p := by
    calc
      _ ≤ ∑ z, ((b : ℝ) ^ 2)⁻¹ * ∑ x ∈ univ.filter (inBlock b z), Real.exp 2 * p x ^ 2 :=
        sum_le_sum fun z _ => coercive_block_row_sq hb z (h z) _ (hp z)
      _ = Real.exp 2 * coerciveMass b p := by
        rw [← mul_sum, capacity_sum_by_block_of hT hb]
        simp only [coerciveMass, ← mul_sum]
        ring
      _ ≤ _ := by
        rw [coercive_energy_eq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (coercive_laplacian_nonneg p)) (Real.exp_pos _).le
  have hf := hbound f u (fun z x hx => by
    dsimp only [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (he z x hx)).2])) (sq_nonneg _))
  have hg := hbound g v (fun z x hx => by
    dsimp only [g]
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (he z x hx)).1])) (sq_nonneg _))
  rw [capacityConjugated, coercive_block_pair]
  change |∑ z, (T *ᵥ fun x => Real.exp (ψ x) * u x) z * (T *ᵥ fun x => Real.exp (-ψ x) * v x) z| ≤ _
  simp only [hrow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun z => |(T *ᵥ f z) z|) (fun z => |(T *ᵥ g z) z|)
  simp only [sq_abs] at hh
  refine hh.trans ((mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (Real.exp_pos _).le, mul_mul_mul_comm,
    ← pow_two, Real.sq_sqrt (Real.exp_pos _).le]

/-- The upper screened form coefficient is fixed before the perturbation
rate. The allowed size of the perturbation absorbs its own tail cost. -/
public theorem capacity_theta_bound_of (hT : GaussianReference.planeWave.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) {r A M : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∃ B > (0 : ℝ), ∀ q > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ (b N : ℕ) [NeZero b] [NeZero N] (_hb : Odd b) {η E : ℝ},
      0 ≤ η → η ≤ 1 → η / (b : ℝ) ≤ min r q / 4 → 0 ≤ E → K * E ≤ 1 →
    ∀ (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ), S.IsSymm → IsConvolution S →
      |∑ x, S 0 x| ≤ M / (b : ℝ) ^ 2 →
      (∀ x y, |S x y| ≤ A * Real.exp (-r * torusDist x y) + E * Real.exp (-q * torusDist x y)) →
      ∀ ψ u v : TorusField (b * N),
      (∀ x y, |ψ x - ψ y| ≤ (η / (b : ℝ)) * torusDist x y) →
      |capacityConjugated ψ (S + (blockAvg b N)ᵀ * blockAvg b N) u v| ≤
        B * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v)) := by
  obtain ⟨L, hL, hL'⟩ := capacity_exp_difference_bound_of hΔ hr
  let B := M + (A * L + 1) / 2 + Real.exp 2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro q hq
  obtain ⟨K, hK, hK'⟩ := capacity_exp_difference_bound_of hΔ hq
  refine ⟨K, hK, ?_⟩
  intro b N _ _ hb η E hη hη₁ hηq hE hKE S hS hConv hm hEntry ψ u v hψ
  let m := ∑ x, S 0 x
  let H := Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v)
  have hH : 0 ≤ H := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdiag : |m * ∑ x, u x * v x| ≤ M * H := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |u x|) (fun x => |v x|)
    simp only [sq_abs] at hh
    have hbnd : |∑ x, u x * v x| ≤ Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) :=
      (abs_sum_le_sum_abs (fun x => u x * v x) univ).trans (by simpa only [abs_mul] using hh)
    rw [abs_mul]
    refine (mul_le_mul hm hbnd (abs_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul (capacity_sqrt_mass (b := b) u) (capacity_sqrt_mass (b := b) v)
      (by positivity) (Real.sqrt_nonneg _)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h hM)
  have hDr := hL' b (b * N) η hη hη₁ (hηq.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))) ψ u v hψ
  have hDq := hK' b (b * N) η hη hη₁ (hηq.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))) ψ u v hψ
  let p (x y : TorusSite (b * N)) := u x - Real.exp (ψ y - ψ x) * u y
  let l (x y : TorusSite (b * N)) := v x - Real.exp (ψ x - ψ y) * v y
  have hdiff : |∑ x, ∑ y, S x y * p x y * l x y| ≤ (A * L + 1) * H := by
    calc
      _ ≤ ∑ x, ∑ y, (A * Real.exp (-r * torusDist x y) + E * Real.exp (-q * torusDist x y)) *
          |p x y| * |l x y| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hEntry x y) (abs_nonneg _)) (abs_nonneg _)
      _ = A * (∑ x, ∑ y, Real.exp (-r * torusDist x y) * |p x y| * |l x y|) +
          E * (∑ x, ∑ y, Real.exp (-q * torusDist x y) * |p x y| * |l x y|) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ ≤ _ := by
        have hh := add_le_add (mul_le_mul_of_nonneg_left hDr hA) (mul_le_mul_of_nonneg_left hDq hE)
        refine hh.trans ?_
        change A * (L * H) + E * (K * H) ≤ _
        have hh' := mul_le_mul_of_nonneg_right hKE hH
        linarith only [hh']
  have hS' : |capacityConjugated ψ S u v| ≤ (M + (A * L + 1) / 2) * H := by
    rw [capacity_conjugation_differences S hS m (capacity_row_sum_constant S hConv)]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    change |m| * |∑ x, u x * v x| + (1 / 2) * |∑ x, ∑ y, S x y * p x y * l x y| ≤ _
    rw [abs_mul] at hdiag
    exact (add_le_add hdiag (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans_eq (by ring)
  have he : capacityConjugated ψ (S + (blockAvg b N)ᵀ * blockAvg b N) u v =
      capacityConjugated ψ S u v + capacityConjugated ψ ((blockAvg b N)ᵀ * blockAvg b N) u v := by
    simp only [capacityConjugated, add_mulVec, dotProduct_add]
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hS' (capacity_block_observation_bound_of hT hb hη hη₁ ψ u v hψ)).trans_eq
    (by change _ = B * H; dsimp only [B]; ring))

end Phi44.Proofs
