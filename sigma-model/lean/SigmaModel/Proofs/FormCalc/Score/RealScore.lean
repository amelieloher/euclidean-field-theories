module

public import SigmaModel.Proofs.FormCalc.Score.Scaling
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence

/-!
# Score at constant speed

The change of rotation amplitude between L5410–L5422 and L5735–L5740.
-/

public section

open MeasureTheory

namespace SigmaModel.FormCalc.MobScoreAux

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem scaled_rotation {ν : Measure (Config ι n)} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : IsClass (cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A))
      (rotArr (fun _ => 1) fun _ => A))
    (h₂ : IsClass (cls ν (rotArr (𝕜 := ℝ) (fun _ => a) fun _ => A))
      (rotArr (fun _ => a) fun _ => A)) :
    cls ν (rotArr (𝕜 := ℝ) (fun _ => a) fun _ => A) =
      a • cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A) := by
  let V := cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h₁, h₂, Lp.coeFn_smul a V.val] with q hq₁ hq₂ hq
  change _ = (a • V.val) q
  rw [hq₂, hq]
  change _ = a • V.val q
  rw [show V.val q = _ from hq₁]
  apply PiLp.ext
  intro I
  simp [arr, rotArr, oneArr]

private theorem speed_cost {β h : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n}
    {K : (ι → Amb n) → ℝ} {P : Set ι} {f : ι → ℝ}
    (hh : 0 < h) (d : IsScoreData β c g K P f (fun _ => h))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let ν := scoreLaw β c g K
    let w : ι → ℝ := fun _ => h / √β
    ∀ x, h ^ 2 * labelCost w (cls ν (rotArr (𝕜 := ℝ) (fun y => (w y)⁻¹) fun _ => A)) x =
      β * labelCost w (cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A)) x := by
  intro ν w x
  have hw : ∀ y, w y ≠ 0 := fun _ => (div_pos hh (Real.sqrt_pos.2 d.beta_pos)).ne'
  have h₁ := (RotationDivergence.proof ℝ ι n β c g K P (fun _ => 1) (fun _ => 1) A
    d.bond_symm d.weight_smooth d.weight_local d.weight_rot (fun _ _ _ _ => rfl)
    (fun _ => one_ne_zero) hA).1
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one] at h₁
  have h₂ := (RotationDivergence.proof ℝ ι n β c g K P (fun _ => 1) w A
    d.bond_symm d.weight_smooth d.weight_local d.weight_rot (fun _ _ _ _ => rfl)
    hw hA).1
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_div] at h₂
  have he := scaled_rotation (ν := ν) (h / √β)⁻¹ A h₁ h₂
  change h ^ 2 * labelCost w (cls ν (rotArr (fun _ => (h / √β)⁻¹) fun _ => A)) x = _
  rw [he, labelCost_smul, ← mul_assoc, Real.norm_eq_abs, sq_abs, ← mul_pow, inv_div]
  have hs : h * (√β / h) = √β := by field_simp
  rw [hs, Real.sq_sqrt d.beta_pos.le]

theorem real_score_bound (hS : ScoreBound.Stmt) (hn : 2 ≤ n)
    {β h : ℝ} {c : ι → ι → ℝ} {g : ι → Amb n}
    {K : (ι → Amb n) → ℝ} {P : Set ι} {f : ι → ℝ}
    (hh : 0 < h) (d : IsScoreData β c g K P f (fun _ => h))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let ν := scoreLaw β c g K
    let w : ι → ℝ := fun _ => h / √β
    let e := labelCost w (cls ν (rotArr (𝕜 := ℝ) (fun _ => 1) fun _ => A))
    let S := funCls ν fun q => rotScore β c g f A (ambient q)
    ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 ≤
      β * ((∑ x, ∑ y, c x y * (f x - f y) ^ 2 * ((e x + e y) / 2)) / 2) := by
  intro ν w e S
  have hb := (hS ι n hn β c g K P f (fun _ => h) d A hA).2
  change ‖minPair (extGraph ℝ ν w 0) S‖ ^ 2 ≤
    (∑ x, ∑ y, c x y * (f x - f y) ^ 2 *
      (h ^ 2 * labelCost w (cls ν (rotArr (fun y => (w y)⁻¹) fun _ => A)) x +
        h ^ 2 * labelCost w (cls ν (rotArr (fun y => (w y)⁻¹) fun _ => A)) y)) / 4 at hb
  have he := speed_cost hh d A hA
  change ∀ x, h ^ 2 * labelCost w
    (cls ν (rotArr (fun y => (w y)⁻¹) fun _ => A)) x = β * e x at he
  simp_rw [he] at hb
  refine hb.trans (le_of_eq ?_)
  simp only [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end SigmaModel.FormCalc.MobScoreAux
