module

public import Phi44.Proofs.S7.Capacity.WeightedExtension
public import Phi44.Proofs.S7.Capacity.WeightedTrial
import Phi44.Proofs.S7.Capacity.BlockGradient
import Phi44.Proofs.S7.Capacity.Compensated
import Phi44.Proofs.S7.Capacity.OscillationDensity
import Phi44.Proofs.S7.Capacity.Schur
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry and column bounds from the localized energy

Paper lines 1181–1187. The square sum at the requested rate follows
by estimating the differences of the weighted extension along paths.
For the entries use reciprocal exponential weights on the two columns.
-/

open Matrix Finset

namespace Phi44.Proofs

/-- Gradient cost of a weighted extension column from its block amplitudes. -/
public theorem capacity_column_P_of (hT : GaussianReference.planeWave.Stmt)
    {r a M : ℝ} (hr : 0 < r) (ha : 0 < a) (hM : 0 < M) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (hb : Odd b),
      a / (b : ℝ) ≤ r / 8 →
      ∀ (w g : TorusField (b * N)) (W : TorusField N), (∀ x, 0 ≤ w x) → (∀ z, 0 ≤ W z) →
      (∀ z, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b z), w x ≤ M * W z) →
      ∀ (y : TorusSite N) (A : ℝ), 0 ≤ A →
      (∀ x k, |g (x + unitSite k) - g x| ≤
        A / (b : ℝ) ^ 2 * Real.exp (-(a / 2) * torusDist y (capacityBlockIndex hT hb x))) →
      capacityP r w g ≤ B * A ^ 2 * env (a / 2) W ![y] := by
  obtain ⟨D, hD, hpath⟩ := capacity_P_from_pair hr
  let L := 2 * Real.exp (2 * a)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨D * L ^ 2 * M, by positivity, ?_⟩
  intro b N _ _ hb hbr w g W hw hW hmean y A hA hgrad
  let a₀ (z : TorusSite N) := Real.exp (-(a / 2) * torusDist y z)
  have hshift (z z' : TorusSite N) : a₀ z' ≤ 1 * Real.exp ((a / 2) * torusDist z z') * a₀ z := by
    dsimp only [a₀]
    rw [one_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := coercive_dist_triangle y z' z
    rw [coercive_dist_comm z' z] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (half_pos ha).le]
  have hpair := capacity_pair_from_block_gradient hT hb (half_pos ha).le
    (show 2 * (a / 2) / (b : ℝ) ≤ r / 8 by rw [show 2 * (a / 2) = a by ring]; exact hbr)
    g a₀ (fun _ => (Real.exp_pos _).le) zero_le_one
    (show 0 ≤ A / (b : ℝ) ^ 2 by positivity) hshift hgrad
  let Z := capacityBlockIndex (N := N) hT hb
  let c (x : TorusSite (b * N)) := (L * A / (b : ℝ) ^ 2) * a₀ (Z x)
  have hp := hpath (b * N) w g c hw (fun x x' => (hpair x x').trans_eq (by dsimp only [c, L, Z]; ring_nf))
  refine hp.trans ?_
  rw [← capacity_sum_by_block_of hT hb (fun x => w x * c x ^ 2)]
  have he (z : TorusSite N) :
      ∑ x ∈ univ.filter (inBlock b z), w x * c x ^ 2 =
        ((L * A / (b : ℝ) ^ 2) * a₀ z) ^ 2 * ∑ x ∈ univ.filter (inBlock b z), w x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hZ : Z x = z := capacityBlockIndex_eq hT hb (mem_filter.mp hx).2
    rw [show c x = (L * A / (b : ℝ) ^ 2) * a₀ z by simp only [c, hZ], mul_comm]
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hm (z : TorusSite N) : (∑ x ∈ univ.filter (inBlock b z), w x) ≤ (b : ℝ) ^ 4 * (M * W z) := by
    have hh := hmean z
    rw [inv_mul_eq_div] at hh
    exact ((div_le_iff₀ (pow_pos hb₀ 4)).mp hh).trans_eq (mul_comm _ _)
  simp only [he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (hm z) (sq_nonneg _)) hD.le).trans ?_
  simp only [env, Fin.sum_univ_one, Matrix.cons_val_zero, mul_sum]
  refine sum_le_sum fun z _ => ?_
  dsimp only [a₀]
  rw [mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show 2 * (-(a / 2) * torusDist y z) = -a * torusDist y z by ring, coercive_dist_comm y z]
  have hE := Real.exp_le_exp.mpr (show -a * torusDist z y ≤ -(a / 2) * torusDist z y by
    linarith only [mul_nonneg ha.le (coercive_dist_nonneg z y)])
  have hE' := mul_le_mul_of_nonneg_right hE (show 0 ≤ D * L ^ 2 * M * A ^ 2 * W z by
    exact mul_nonneg (by positivity) (hW z))
  convert hE' using 1 <;> field_simp [hb₀.ne']

/-- Pass from the localized weighted trial energy and the extension's
difference cost to the column sum at the requested rate. -/
public theorem capacity_columns_of_localized (hΔ : BoundsAtEveryField.deltaw.Stmt)
    {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N] (ϱ δ Λ η : ℝ)
      (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      IsWeight w → CurvatureBounds γ δ Λ ϱ D w → 4 * ϱ ≤ η →
      ∀ (y : TorusSite N) (v f : TorusField (b * N)) (T : ℝ),
      let ρ (x : TorusSite (b * N)) := Real.exp (η * torusDist x (scaleSite b y) / b)
      let u (x : TorusSite (b * N)) := ρ x * v x
      let g (x : TorusSite (b * N)) := ρ x * f x
      (u ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ u)) + coerciveEnergy b (u - g) ≤ T →
      capacityP r w g ≤ T →
      ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') *
        Real.exp (8 * ϱ * torusDist x' (scaleSite b y) / b) * v x' ^ 2 ≤ B * T := by
  obtain ⟨C, hC, hcost⟩ := capacity_compensated_R_cost_of hΔ hr γ hγ
  refine ⟨2 * C, by positivity, ?_⟩
  intro b N _ _ ϱ δ Λ η D w hw hCurv hη y v f T ρ u g hE hP
  have hh := hcost (b * N) b δ Λ ϱ w u g D hw hCurv
  change capacityR r w u ≤ C * ((u ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ u)) +
    coerciveEnergy b (u - g) + capacityP r w g) at hh
  refine le_trans ?_ (hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hE hP) hC.le).trans_eq (by ring)))
  unfold capacityR
  refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
  dsimp only [u, ρ]
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x).1 (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have hh' := mul_le_mul_of_nonneg_right hη (coercive_dist_nonneg x' (scaleSite b y))
  have hh'' := div_le_div_of_nonneg_right hh' (Nat.cast_nonneg b)
  linarith only [hh'', show (4 * ϱ * torusDist x' (scaleSite b y)) / b * 2 =
    8 * ϱ * torusDist x' (scaleSite b y) / b by ring,
    show (η * torusDist x' (scaleSite b y)) / b * 2 =
    2 * (η * torusDist x' (scaleSite b y) / b) by ring]

end Phi44.Proofs
