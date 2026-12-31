module

public import Phi44.Proofs.S7.Capacity.WeightedExtension
public import Phi44.Proofs.S7.Capacity.WeightedTrial
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Capacity.Schur
import Phi44.Proofs.S7.Capacity.Envelope
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrywise renewal by two opposite multipliers

Paper lines 1183–1187. The product of multiplier values at the
two block centers supplies the decay in their separation.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Distances from two fixed centers have a difference of Lipschitz
constant at most two. -/
public theorem capacity_abs_distance_diff {N : ℕ} [NeZero N] (x x' o : TorusSite N) :
    |torusDist x o - torusDist x' o| ≤ torusDist x x' := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [coercive_dist_triangle x x' o],
    by linarith only [coercive_dist_triangle x' x o, coercive_dist_comm x' x]⟩

/-- A column solves the perturbed precision equation with right
side given by the reference extension. -/
public theorem capacity_column_equation {b N : ℕ} [NeZero b] [NeZero N]
    (S D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hΘ : (S + (blockAvg b N)ᵀ * blockAvg b N).PosDef)
    (hΘD : (S + (blockAvg b N)ᵀ * blockAvg b N + D).PosDef)
    (y : TorusSite N) :
    let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
    (Θ + D) *ᵥ (fun x => columnMatrix b S D x y) =
      Θ *ᵥ (fun x => capacityExtensionMatrix S x y) := by
  intro Θ
  let T := (blockAvg b N)ᵀ
  have ha := (Matrix.isUnit_iff_isUnit_det Θ).mp hΘ.isUnit
  have hb := (Matrix.isUnit_iff_isUnit_det (Θ + D)).mp hΘD.isUnit
  have he (A B : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) :
      A *ᵥ (fun x => (B * T) x y) = fun x => (A * B * T) x y := by
    funext x
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  change (Θ + D) *ᵥ (fun x => ((Θ + D)⁻¹ * T) x y) = Θ *ᵥ (fun x => (Θ⁻¹ * T) x y)
  rw [he, he, Matrix.mul_nonsing_inv _ hb, Matrix.mul_nonsing_inv _ ha]

/-- Entrywise bound from the localized column energy and the two
conjugated bilinear estimates. All three coefficients precede the
fine block size and the curvature envelope parameter. -/
public theorem capacity_renewal_entries_of (hSq : CompletingSquare.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {a ϱ η r B C : ℝ}
    (hϱ : 0 ≤ ϱ) (hη : 4 * ϱ ≤ η) (ha : 4 * ϱ ≤ a / 2)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (S D P : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (w : TorusField (b * N)) (W : TorusField N)
    (hw : ∀ x, 0 ≤ w x) (hW : ∀ y, 0 ≤ W y) (hP : FormLE 0 P)
    (hD : D.IsSymm)
    (hΘ : (S + (blockAvg b N)ᵀ * blockAvg b N).PosDef)
    (hΘD : (S + (blockAvg b N)ᵀ * blockAvg b N + D).PosDef) :
    let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
    let V (y : TorusSite N) (x : TorusSite (b * N)) := columnMatrix b S D x y
    let F (y : TorusSite N) (x : TorusSite (b * N)) := capacityExtensionMatrix S x y
    (∀ ψ : TorusField (b * N), (∀ x x', |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x') →
      (∀ u v, |capacityConjugated ψ Θ u v| ≤ B * (Real.sqrt (coerciveEnergy b u) * Real.sqrt (coerciveEnergy b v))) ∧
      (∀ u v, |capacityConjugated ψ D u v| ≤
        Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) +
          B * (Real.sqrt (capacityR r w u) * Real.sqrt (capacityR r w v))) ∧
      ∀ y, let ρ (u : TorusField (b * N)) := fun x => Real.exp (ψ x) * u x
        (ρ (V y) ⬝ᵥ (P *ᵥ ρ (V y))) + coerciveEnergy b (ρ (V y - F y)) +
          capacityR r w (ρ (V y)) ≤ C * Real.exp (ψ (scaleSite b y)) ^ 2 * env (a / 2) W ![y]) →
    ∀ y z : TorusSite N, |renewedCurvature b S D y z| ≤ (1 + 2 * B) * C * env (2 * ϱ) W ![y, z] := by
  intro Θ V F hlocal y z
  let o := scaleSite b y
  let o' := scaleSite b z
  let ψ (x : TorusSite (b * N)) := η / (2 * (b : ℝ)) * (torusDist x o - torusDist x o')
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hη₀ : 0 ≤ η := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hϱ).trans hη
  have hψ (x x' : TorusSite (b * N)) : |ψ x - ψ x'| ≤ (η / (b : ℝ)) * torusDist x x' := by
    dsimp only [ψ]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have he : torusDist x o - torusDist x o' - (torusDist x' o - torusDist x' o') =
        (torusDist x o - torusDist x' o) - (torusDist x o' - torusDist x' o') := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (capacity_abs_distance_diff x x' o) (capacity_abs_distance_diff x x' o'))) (by positivity)).trans_eq (by ring)
  have hnψ (x x' : TorusSite (b * N)) : |(-ψ) x - (-ψ) x'| ≤ (η / (b : ℝ)) * torusDist x x' := by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (ψ x') (ψ x)] using hψ x x'
  obtain ⟨_, _, hloc⟩ := hlocal ψ hψ
  obtain ⟨hΘb, hDb, hnloc⟩ := hlocal (-ψ) hnψ
  let ρ (u : TorusField (b * N)) := fun x => Real.exp (ψ x) * u x
  let ω (u : TorusField (b * N)) := fun x => Real.exp (-ψ x) * u x
  have hInv₁ (u : TorusField (b * N)) : (fun x => Real.exp (-ψ x) * ρ u x) = u := by
    funext x
    dsimp only [ρ]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hInv₂ (u : TorusField (b * N)) : (fun x => Real.exp (-(-ψ) x) * ω u x) = u := by
    funext x
    simp only [Pi.neg_apply, neg_neg, ω, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  let I := env (a / 2) W ![y]
  let J := env (a / 2) W ![z]
  let U := C * Real.exp (ψ o) ^ 2 * I
  let T := C * Real.exp (-ψ o') ^ 2 * J
  have hI : 0 ≤ I := sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le
  have hJ : 0 ≤ J := sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hparts (v e : TorusField (b * N)) (t : ℝ)
      (h : (v ⬝ᵥ (P *ᵥ v)) + coerciveEnergy b e + capacityR r w v ≤ t) :
      (v ⬝ᵥ (P *ᵥ v)) ≤ t ∧ coerciveEnergy b e ≤ t ∧ capacityR r w v ≤ t := by
    have hp : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by simpa only [zero_mulVec, dotProduct_zero] using hP v
    have hq := coercive_energy_nonneg b e
    have hr : 0 ≤ capacityR r w v := sum_nonneg fun x _ => sum_nonneg fun x' _ =>
      mul_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) (sq_nonneg _)
    exact ⟨by linarith only [h, hq, hr], by linarith only [h, hp, hr], by linarith only [h, hp, hq]⟩
  obtain ⟨hUP, hUQ, hUR⟩ := hparts (ρ (V y)) (ρ (V y - F y)) U (hloc y)
  obtain ⟨hTP, hTQ, hTR⟩ := hparts (ω (V z)) (ω (V z - F z)) T (hnloc z)
  have hbil (A : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (u v : TorusField (b * N)) :
      capacityConjugated (-ψ) A (ρ u) (ω v) = u ⬝ᵥ (A *ᵥ v) := by
    unfold capacityConjugated
    rw [hInv₂]
    change (fun x => Real.exp (-ψ x) * ρ u x) ⬝ᵥ _ = _
    rw [hInv₁]
  have hentry : renewedCurvature b S D y z =
      V y ⬝ᵥ (D *ᵥ V z) + (V y - F y) ⬝ᵥ (Θ *ᵥ (V z - F z)) := by
    let h : TorusField N := Pi.single y 1
    let g : TorusField N := Pi.single z 1
    have hv (y' : TorusSite N) : columnMatrix b S D *ᵥ Pi.single y' 1 = V y' := by
      funext x
      simp only [mulVec, dotProduct_single, mul_one, V]
    have hf (y' : TorusSite N) : Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ Pi.single y' 1) = F y' := by
      rw [mulVec_mulVec]
      funext x
      simp only [F, capacityExtensionMatrix, mulVec, dotProduct_single, mul_one, Θ]
    have hh := capacity_schur_bilinear_of hSq hΘ hΘD hD h g
    dsimp only [h, g] at hh
    change Pi.single y 1 ⬝ᵥ (renewedCurvature b S D *ᵥ Pi.single z 1) =
      _ + (_ - Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ Pi.single y 1)) ⬝ᵥ
        (Θ *ᵥ (_ - Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ Pi.single z 1))) at hh
    rw [hv, hv, hf, hf, single_dotProduct, one_mul] at hh
    simpa only [mulVec, dotProduct_single, mul_one] using hh
  have hbound : |renewedCurvature b S D y z| ≤ (1 + 2 * B) * (Real.sqrt U * Real.sqrt T) := by
    rw [hentry, ← hbil D, ← hbil Θ]
    refine (abs_add_le _ _).trans ?_
    have hmono {x x' : ℝ} (hx : x ≤ U) (hx' : x' ≤ T) :
        Real.sqrt x * Real.sqrt x' ≤ Real.sqrt U * Real.sqrt T :=
      mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hx') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (add_le_add ((hDb _ _).trans (add_le_add (hmono hUP hTP)
      (mul_le_mul_of_nonneg_left (hmono hUR hTR) hB))) ((hΘb _ _).trans
        (mul_le_mul_of_nonneg_left (hmono hUQ hTQ) hB))).trans_eq (by ring)
  have he : Real.sqrt U * Real.sqrt T =
      C * (Real.exp (ψ o - ψ o') * Real.sqrt (I * J)) := by
    dsimp only [U, T]
    rw [Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)), Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)),
      Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_mul hI, sub_eq_add_neg, Real.exp_add]
    nlinarith only [congrArg (fun x => x * (Real.exp (ψ o) * Real.exp (-ψ o') * Real.sqrt I * Real.sqrt J))
      (Real.sq_sqrt hC)]
  have hdec : ψ o - ψ o' ≤ -(η / 2) * torusDist y z := by
    dsimp only [ψ]
    rw [coercive_dist_self, coercive_dist_self, zero_sub, coercive_dist_comm o' o]
    have hd := (capacity_centers_comparable (b := b) y z).1
    have h := mul_le_mul_of_nonneg_left hd (div_nonneg hη₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb₀.le))
    have hc : η / (2 * (b : ℝ)) * ((b : ℝ) * torusDist y z) = η / 2 * torusDist y z := by field_simp [hb₀.ne']
    rw [hc] at h
    linarith only [h]
  rw [he] at hbound
  refine hbound.trans ?_
  have hEnv := capacity_envelope_geometric_le (r := 2 * ϱ) (a := a / 2) (η := η / 2)
    (by positivity) (by linarith only [ha]) (by linarith only [hη]) W hW y z
  have hfinal := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdec) (Real.sqrt_nonneg (I * J))).trans hEnv
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfinal hC) (by positivity)).trans_eq (by ring)

end Phi44.Proofs
