module

public import SigmaModel.Proofs.Step.FormalBounds.SpinNorm
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Exp.SquareNormal.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation of exponential coefficient weights (L1943, L1962)

At a site the local bound grows by a fixed exponential when the coefficient
anchor is moved. A kernel application pays for this growth with its row bound.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem anchor_one (I : FormalInput G G') {a : ℝ} (ha : 0 ≤ a) (Y : G') :
    ∀ l, 1 ≤ anchorWeight I.grid I.fine I.coarse a Y l := by
  intro l
  cases l with
  | pole => exact le_rfl
  | out Z => exact Real.one_le_exp (mul_nonneg ha (dist_nonneg I.coarse Y Z))
  | noise x => exact Real.one_le_exp (mul_nonneg ha (dist_nonneg I.fine _ x))

/-- Exponential factor for moving the coefficient anchor away from a fine site. -/
@[expose] noncomputable def locationFactor (I : FormalInput G G') (a D : ℝ)
    (Y : G') (x : G) : ℝ :=
  Real.exp (a * D * I.fine.dist (I.fine.blockBase I.grid I.coarse Y) x)

theorem locationFactor_nonneg (I : FormalInput G G') (a D : ℝ) (Y : G') (x : G) :
    0 ≤ locationFactor I a D Y x := Real.exp_nonneg _

private theorem locationFactor_mono (I : FormalInput G G') {a D E : ℝ}
    (ha : 0 ≤ a) (hDE : D ≤ E) (Y : G') (x : G) :
    locationFactor I a D Y x ≤ locationFactor I a E Y x := by
  unfold locationFactor
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDE ha) (dist_nonneg I.fine _ _)

theorem locationFactor_add (I : FormalInput G G') (a D E : ℝ) (Y : G') (x : G) :
    locationFactor I a (D + E) Y x = locationFactor I a D Y x * locationFactor I a E Y x := by
  simp only [locationFactor, ← Real.exp_add]
  congr 1
  ring

/-- Moving a field from site y to site x costs the kernel path between the sites. -/
theorem locationFactor_shift (I : FormalInput G G') {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (Y : G') (x y : G) :
    locationFactor I a D Y y ≤ locationFactor I a D Y x *
      Real.exp (a * D * I.fine.dist x y) := by
  unfold locationFactor
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left
    (dist_triangle I.fine (I.fine.blockBase I.grid I.coarse Y) x y) (mul_nonneg ha hD)]

/-- Scalar coefficient bound with a specified base site and displacement exponent. -/
@[expose] def LocalScalar {H : Type*} (I : FormalInput G G') (a : ℝ) (s : H → G)
    (F : H → Formal G G') (K D : ℝ) : Prop :=
  ∀ Y h, TruncatedNormLe (F h) (anchorWeight I.grid I.fine I.coarse a Y)
    (K * locationFactor I a D Y (s h))

/-- Analogous vector coefficient bound, including the free leg. -/
@[expose] def LocalVector {H : Type*} (I : FormalInput G G') (a : ℝ) (s : H → G)
    (U : H → FormalVec G G') (K D : ℝ) : Prop :=
  ∀ Y h, VectorNormLe (U h) (anchorWeight I.grid I.fine I.coarse a Y)
    (K * locationFactor I a D Y (s h))

variable {H : Type*} {I : FormalInput G G'} {a : ℝ} {s : H → G}

theorem local_scalar_mono {F : H → Formal G G'} {K D L E : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hKL : K ≤ L) (hDE : D ≤ E)
    (h : LocalScalar I a s F K D) : LocalScalar I a s F L E := by
  intro Y x
  apply trunc_mono (h Y x)
  exact mul_le_mul hKL (locationFactor_mono I ha hDE Y (s x))
    (locationFactor_nonneg I a D Y (s x)) (hK.trans hKL)

theorem local_vector_mono {U : H → FormalVec G G'} {K D L E : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hKL : K ≤ L) (hDE : D ≤ E)
    (h : LocalVector I a s U K D) : LocalVector I a s U L E := by
  intro Y x
  apply vec_mono (h Y x)
  exact mul_le_mul hKL (locationFactor_mono I ha hDE Y (s x))
    (locationFactor_nonneg I a D Y (s x)) (hK.trans hKL)

theorem local_scalar_add {F J : H → Formal G G'} {K L D E : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hF : LocalScalar I a s F K D) (hJ : LocalScalar I a s J L E) :
    LocalScalar I a s (fun h => F h + J h) (K + L) (D + E) := by
  have hF' := local_scalar_mono ha hK le_rfl (le_add_of_nonneg_right hE) hF
  have hJ' := local_scalar_mono ha hL le_rfl (le_add_of_nonneg_left hD) hJ
  intro Y x
  rw [add_mul]
  exact trunc_add (hF' Y x) (hJ' Y x)

theorem local_scalar_neg {F : H → Formal G G'} {K D : ℝ}
    (hF : LocalScalar I a s F K D) : LocalScalar I a s (fun h => -F h) K D :=
  fun Y x => trunc_neg (hF Y x)

theorem local_scalar_mul {F J : H → Formal G G'} {K L D E : ℝ}
    (hF : LocalScalar I a s F K D) (hJ : LocalScalar I a s J L E) :
    LocalScalar I a s (fun h => F h * J h) (8 * (K * L)) (D + E) := by
  intro Y x
  rw [locationFactor_add]
  convert trunc_mul (hF Y x) (hJ Y x) using 1
  ring

theorem local_scalar_smul {F : H → Formal G G'} {K D : ℝ}
    (hF : LocalScalar I a s F K D) (t : ℝ) :
    LocalScalar I a s (fun h => t • F h) (|t| * K) D := by
  intro Y x
  rw [mul_assoc]
  exact trunc_smul (hF Y x) t

theorem local_vector_add {U V : H → FormalVec G G'} {K L D E : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hU : LocalVector I a s U K D) (hV : LocalVector I a s V L E) :
    LocalVector I a s (fun h => U h + V h) (K + L) (D + E) := by
  have hU' := local_vector_mono ha hK le_rfl (le_add_of_nonneg_right hE) hU
  have hV' := local_vector_mono ha hL le_rfl (le_add_of_nonneg_left hD) hV
  intro Y x
  rw [add_mul]
  exact vec_add (anchor_one I ha Y) (hU' Y x) (hV' Y x)

theorem local_vector_neg {U : H → FormalVec G G'} {K D : ℝ}
    (hU : LocalVector I a s U K D) : LocalVector I a s (fun h => -U h) K D :=
  fun Y x => vec_neg (hU Y x)

theorem local_vector_smul {F : H → Formal G G'} {U : H → FormalVec G G'} {K L D E : ℝ}
    (hF : LocalScalar I a s F K D) (hU : LocalVector I a s U L E) :
    LocalVector I a s (fun h => F h • U h) (8 * (K * L)) (D + E) := by
  intro Y x
  rw [locationFactor_add]
  convert vec_formal_smul (hF Y x) (hU Y x) using 1
  ring

theorem local_dot {U V : H → FormalVec G G'} {K L D E : ℝ} (ha : 0 ≤ a)
    (hU : LocalVector I a s U K D) (hV : LocalVector I a s V L E) :
    LocalScalar I a s (fun h => formalDot (U h) (V h)) (64 * (K * L)) (D + E) := by
  intro Y x
  rw [locationFactor_add]
  convert trunc_dot (anchor_one I ha Y) (hU Y x) (hV Y x) using 1
  ring

theorem local_scalar_const {K : ℝ} {F : Formal G G'}
    (hF : ∀ Y, TruncatedNormLe F (anchorWeight I.grid I.fine I.coarse a Y) K) :
    LocalScalar I a s (fun _ => F) K 0 := by
  intro Y x
  simpa [locationFactor] using hF Y

theorem local_scalar_gpow (ha : 0 ≤ a) (j : ℕ) :
    LocalScalar I a s (fun _ => formalG ^ j) 1 0 :=
  local_scalar_const (fun Y => trunc_g_pow (fun l => zero_le_one.trans (anchor_one I ha Y l)) j)

theorem local_scalar_one (ha : 0 ≤ a) : LocalScalar I a s (fun _ => 1) 1 0 :=
  local_scalar_const (fun Y => trunc_one (fun l => zero_le_one.trans (anchor_one I ha Y l)))

theorem local_outSpin (I : FormalInput G G') {a : ℝ} (ha : 0 ≤ a)
    (hg : I.grid.IsLawful) (hT : I.fine.IsCoarse I.grid I.coarse) :
    LocalVector I a (I.fine.blockBase I.grid I.coarse) outSpin 17000 6 := by
  intro Y Z
  have hv := outSpin_bound (anchor_one I ha Y) rfl Z
  apply vec_mono hv
  change 17000 * Real.exp (a * I.coarse.dist Y Z) ^ 6 ≤ _
  rw [← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [locationFactor, Real.exp_le_exp]
  have h := SquareNormal.coarse_dist_le hg hT Y Z
  have hs : 1 ≤ (I.grid.side : ℝ) := by exact_mod_cast hg.side_pos
  have h' := (le_mul_of_one_le_left (dist_nonneg I.coarse Y Z) hs).trans h
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h' ha]

theorem local_vector_shift {U : H → FormalVec G G'} {s' : H → G}
    {K D R : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hU : LocalVector I a s U K D) (h : ∀ x, I.fine.dist (s' x) (s x) ≤ R) :
    LocalVector I a s' U (K * Real.exp (a * D * R)) D := by
  intro Y x
  apply vec_mono (hU Y x)
  calc
    _ ≤ K * (locationFactor I a D Y (s' x) * Real.exp (a * D * I.fine.dist (s' x) (s x))) :=
      mul_le_mul_of_nonneg_left (locationFactor_shift I ha hD Y _ _) hK
    _ ≤ K * (locationFactor I a D Y (s' x) * Real.exp (a * D * R)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (h x) (mul_nonneg ha hD)))
          (locationFactor_nonneg I a D Y (s' x))) hK
    _ = _ := by ring

theorem local_ref (I : FormalInput G G') {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hg : I.grid.IsLawful) (hT : I.fine.IsCoarse I.grid I.coarse) :
    LocalVector I a id I.ref (17000 * Real.exp (12 * r * I.grid.side)) 6 := by
  have h : LocalVector I a (fun x => I.fine.blockBase I.grid I.coarse (I.parent x)) I.ref
      17000 6 := fun Y x => local_outSpin I ha hg hT Y (I.parent x)
  have h' := local_vector_shift ha (by norm_num : (0 : ℝ) ≤ 17000)
    (by norm_num : (0 : ℝ) ≤ 6) h (s' := id) (R := 2 * I.grid.side) (fun x => by
      rw [id_eq, dist_symm I.fine]
      exact SquareNormal.parent_base_dist hg hT x)
  apply local_vector_mono ha (by positivity) _ le_rfl h'
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right har (Nat.cast_nonneg (α := ℝ) I.grid.side)]

theorem local_noise (I : FormalInput G G') {a : ℝ} (ha : 0 ≤ a) :
    LocalVector I a id (fun x => legVec (.noise x)) 1 1 := by
  intro Y x
  simpa [locationFactor, anchorWeight] using vec_leg (anchor_one I ha Y) (.noise x)

/-- The row estimate used for local scalar or vector kernel application. -/
private theorem local_row_sum {J : Type*} {t : J → G} {A : J → H → ℝ}
    {K D r R C : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hD : 0 ≤ D) (har : a * D ≤ r)
    (hA : KernelLe (fun j h => I.fine.dist (t j) (s h)) r A R C) (Y : G') (j : J) :
    Summable (fun h => |A j h| * (K * locationFactor I a D Y (s h))) ∧
    (∑' h, |A j h| * (K * locationFactor I a D Y (s h))) ≤
      (R * K) * locationFactor I a D Y (t j) := by
  let f := fun h => Real.exp (r * I.fine.dist (t j) (s h)) * |A j h|
  let g := fun h => |A j h| * (K * locationFactor I a D Y (s h))
  let M := K * locationFactor I a D Y (t j)
  have hM : 0 ≤ M := mul_nonneg hK (locationFactor_nonneg I a D Y (t j))
  have hf : Summable f ∧ (∑' h, f h) ≤ R := by
    simpa only [Real.norm_eq_abs, f] using hA.1 j
  have hle (x : H) : g x ≤ M * f x := by
    dsimp [f, g, M]
    have he := locationFactor_shift I ha hD Y (t j) (s x)
    have hex : Real.exp (a * D * I.fine.dist (t j) (s x)) ≤
        Real.exp (r * I.fine.dist (t j) (s x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right har (dist_nonneg I.fine _ _))
    calc
      _ ≤ |A j x| * (K * (locationFactor I a D Y (t j) *
          Real.exp (r * I.fine.dist (t j) (s x)))) := by
        gcongr
        exact he.trans (mul_le_mul_of_nonneg_left hex (locationFactor_nonneg I a D Y _))
      _ = _ := by ring
  have hs : Summable g := (hf.1.mul_left M).of_nonneg_of_le
    (fun h => mul_nonneg (abs_nonneg _) (mul_nonneg hK (locationFactor_nonneg I a D Y _))) hle
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' x, M * f x := hs.tsum_le_tsum hle (hf.1.mul_left M)
    _ = M * ∑' x, f x := tsum_mul_left
    _ ≤ M * R := mul_le_mul_of_nonneg_left hf.2 hM
    _ = _ := by dsimp [M]; ring

theorem local_vector_kernel {J : Type*} {t : J → G} {A : J → H → ℝ}
    {K D r R C : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hD : 0 ≤ D) (har : a * D ≤ r)
    {U : H → FormalVec G G'} (hU : LocalVector I a s U K D)
    (hA : KernelLe (fun j h => I.fine.dist (t j) (s h)) r A R C) :
    LocalVector I a t (kerVec A U) (R * K) D := by
  intro Y j
  have h := local_row_sum ha hK hD har hA Y j
  exact vec_mono (vec_kernel (anchor_one I ha Y) (hU Y) A j h.1) h.2

end SigmaModel.FormalBoundsEstimates
