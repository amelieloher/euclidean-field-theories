module

public import Phi44Eps.Statements.Foundations.FndA.DingSongSun
public import Phi44Eps.Proofs.Foundations.DSS.SignMean
import Phi44Eps.Proofs.Foundations.DSS.Conditioning
import Phi44Eps.Proofs.Foundations.DSSAlgebra.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The inequality of Ding, Song and Sun for the means

Used in Lemma 5.5(ii) (`paper/phi44eps.tex`, lines 918 and 925). The induction runs over the finite set `A` of sites that may have couplings,
and for fixed `A` over the number of sites with `h > 0`. Conditioning on the sign at `v` removes `v` from `A` and leaves the type of the sites unchanged.

* `signMean_sub_le`: the theorem for the finite sums `signMean`;
* `dingSongSunMeans`: the target.
-/

namespace Phi44Eps.Proofs

open DSS Function

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The two bounds at the site `o`, inserted into the affine formula for its mean, give the step of the induction. `A₁, c₁` and `A₂, c₂` are half the sum and half the
difference of the conditional means in the fields `g + h` and `g - h`, and `A₀, c₀` in the field `h`. -/
private theorem combine {x y z t H A₀ c₀ A₁ c₁ A₂ c₂ : ℝ} (ht : 0 ≤ t) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : Real.tanh (x + t) ≤ (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) * Real.tanh (x + H) + 1 -
      (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z))
    (h₂ : (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) * Real.tanh (y + H) - (1 - (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z)) ≤
      Real.tanh (y - t))
    (hz : Real.tanh (z + t) = (Real.tanh z + Real.tanh t) / (1 + Real.tanh t * Real.tanh z))
    (i₁ : (A₁ + c₁ * Real.tanh (x + H)) - (A₂ + c₂ * Real.tanh (y + H)) ≤ 2 * (A₀ + c₀ * Real.tanh z))
    (i₂ : (A₁ + c₁) - (A₂ - c₂) ≤ 2 * (A₀ + c₀)) :
    (A₁ + c₁ * Real.tanh (x + t)) - (A₂ + c₂ * Real.tanh (y - t)) ≤ 2 * (A₀ + c₀ * Real.tanh (z + t)) := by
  have hT₀ : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  have hT₁ := Real.tanh_lt_one t
  have hZ := Real.neg_one_lt_tanh z
  have hD : 0 < 1 + Real.tanh t * Real.tanh z := by
    have := mul_le_mul_of_nonneg_left hZ.le hT₀
    linarith only [this, hT₁]
  have hα : 0 ≤ (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) := div_nonneg (sub_nonneg.mpr hT₁.le) hD.le
  have hα₁ : (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) ≤ 1 := by
    rw [div_le_one hD]
    have := mul_le_mul_of_nonneg_left hZ.le hT₀
    linarith only [this]
  have hz' : Real.tanh (z + t) = (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) * Real.tanh z + 1 -
      (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) := by
    rw [hz, div_mul_eq_mul_div, div_add_one hD.ne', ← sub_div]
    congr 1
    ring
  rw [hz']
  generalize (1 - Real.tanh t) / (1 + Real.tanh t * Real.tanh z) = α at *
  have j₁ := mul_le_mul_of_nonneg_left h₁ hc₁
  have j₂ := mul_le_mul_of_nonneg_left h₂ hc₂
  have j₃ := mul_le_mul_of_nonneg_left i₁ hα
  have j₄ := mul_le_mul_of_nonneg_left i₂ (sub_nonneg.mpr hα₁)
  linarith only [j₁, j₂, j₃, j₄]

private theorem tanh_add (z t : ℝ) : Real.tanh (z + t) = (Real.tanh z + Real.tanh t) / (1 + Real.tanh t * Real.tanh z) := by
  have hx := (Real.cosh_pos z).ne'
  have hy := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh (z + t), Real.sinh_add, Real.cosh_add]
  simp only [Real.tanh_eq_sinh_div_cosh]
  rw [div_add_div _ _ hx hy, div_mul_div_comm, one_add_div (mul_ne_zero hy hx), mul_comm (Real.cosh t) (Real.cosh z),
    div_div_div_cancel_right₀ (mul_ne_zero hx hy), mul_comm (Real.sinh t)]

/-- `tanh (l + t) - tanh (l - t) ≤ 2 tanh t`: the case of one site. -/
private theorem tanh_sub_le (l : ℝ) {t : ℝ} (ht : 0 ≤ t) : Real.tanh (l + t) - Real.tanh (l - t) ≤ 2 * Real.tanh t := by
  have hT₀ : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  have hT₁ := Real.tanh_lt_one t
  have hL := abs_lt.mp (Real.abs_tanh_lt_one l)
  rw [sub_eq_add_neg l t, tanh_add, tanh_add, Real.tanh_neg]
  generalize Real.tanh t = T at *
  generalize Real.tanh l = L at *
  have hTL : |T * L| < 1 := by
    rw [abs_mul, abs_of_nonneg hT₀]
    exact (mul_le_of_le_one_right hT₀ (abs_lt.mpr hL).le).trans_lt hT₁
  have h₁ : 0 < 1 + T * L := by linarith only [(abs_lt.mp hTL).1]
  have h₂ : 0 < 1 + -T * L := by linarith only [(abs_lt.mp hTL).2]
  have key : 2 * T - ((L + T) / (1 + T * L) - (L + -T) / (1 + -T * L)) = 2 * T * L ^ 2 * (1 - T ^ 2) / ((1 + T * L) * (1 + -T * L)) := by
    rw [div_sub_div _ _ h₁.ne' h₂.ne', eq_div_iff (mul_pos h₁ h₂).ne', sub_mul, div_mul_cancel₀ _ (mul_pos h₁ h₂).ne']
    ring
  have hT₂ : T ^ 2 ≤ 1 := pow_le_one₀ hT₀ hT₁.le
  have : 0 ≤ 2 * T * L ^ 2 * (1 - T ^ 2) / ((1 + T * L) * (1 + -T * L)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hT₀) (sq_nonneg L)) (sub_nonneg.mpr hT₂)) (mul_pos h₁ h₂).le
  linarith only [key, this]

private theorem effField_congr (J : Matrix X X ℝ) {v : X} {g g' : X → ℝ} (h : ∀ x, x ≠ v → g x = g' x) : effField J v g = effField J v g' := by
  have : update g v (g' v) = g' := by
    funext x
    by_cases hx : x = v
    · subst hx; simp
    · simp [hx, h x hx]
  rw [← effField_update J v g (g' v), this]

private theorem effField_zero {J : Matrix X X ℝ} (hJ : J.IsSymm) (v : X) : effField J v 0 = 0 := by
  have h := signMean_self hJ 0 v
  rw [signMean_zero, Pi.zero_apply, zero_add, Real.tanh_eq_sinh_div_cosh, eq_comm, div_eq_zero_iff] at h
  exact Real.sinh_eq_zero.mp (h.resolve_right (Real.cosh_pos _).ne')

/-- The case in which `h` vanishes off `o`. -/
private theorem signMean_sub_le_single {J : Matrix X X ℝ} (hJ : J.IsSymm) (g h : X → ℝ) (o : X) (h₀ : 0 ≤ h o) (hh : ∀ x, x ≠ o → h x = 0) :
    signMean J (g + h) o - signMean J (g - h) o ≤ 2 * signMean J h o := by
  rw [signMean_self hJ, signMean_self hJ, signMean_self hJ, effField_congr J (g := g + h) (g' := g) fun x hx => by simp [hh x hx],
    effField_congr J (g := g - h) (g' := g) fun x hx => by simp [hh x hx], effField_congr J (g := h) (g' := 0) fun x hx => by simp [hh x hx],
    effField_zero hJ, add_zero, Pi.add_apply, Pi.sub_apply, add_right_comm, show g o - h o + effField J o g = g o + effField J o g - h o by ring]
  exact tanh_sub_le _ h₀

/-- **The theorem of Ding, Song and Sun** for the finite sums, with couplings between the sites of `A` only and `h` supported in `A`. -/
private theorem signMean_sub_le_aux (A : Finset X) : ∀ (n : ℕ) (J : Matrix X X ℝ) (g h : X → ℝ), IsFerromagnetic J →
    (∀ x y, x ≠ y → J x y ≠ 0 → x ∈ A) → (∀ x, 0 ≤ h x) → (∀ x, h x ≠ 0 → x ∈ A) → (Finset.univ.filter fun x => h x ≠ 0).card = n → ∀ o : X,
    signMean J (g + h) o - signMean J (g - h) o ≤ 2 * signMean J h o := by
  induction A using Finset.strongInduction with
  | H A ihA =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro J g h hJ hJA hh hhA hn o
  by_cases hv : ∃ v, v ≠ o ∧ h v ≠ 0
  swap
  · exact signMean_sub_le_single hJ.1 g h o (hh o) fun x hx => by_contra fun h' => hv ⟨x, hx, h'⟩
  obtain ⟨v, hvo, hhv⟩ := hv
  have hvA := hhA v hhv
  -- the field `h` without the site `v` has one point less in its support
  have hsub : ((Finset.univ.filter fun x => update h v 0 x ≠ 0).card) < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hle => ?_⟩
    · by_cases hxv : x = v
      · subst hxv; simp at hx
      · simpa [hxv] using hx
    · simpa using hle (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hhv⟩)
  have ih₁ (g' : X → ℝ) (w : X) : signMean J (g' + update h v 0) w - signMean J (g' - update h v 0) w ≤ 2 * signMean J (update h v 0) w := by
    refine ihn _ hsub J g' (update h v 0) hJ hJA (fun x => ?_) (fun x hx => ?_) rfl w
    · by_cases hxv : x = v
      · subst hxv; simp
      · simpa [hxv] using hh x
    · by_cases hxv : x = v
      · exact hxv ▸ hvA
      · exact hhA x (by simpa [hxv] using hx)
  -- the system conditioned on the sign at `v` has couplings in `A.erase v` only
  have ih₂ : signMean (cutMatrix J v) (condField J v (g + h) 1) o - signMean (cutMatrix J v) (condField J v (g - h) (-1)) o ≤
      2 * signMean (cutMatrix J v) (condField J v h 1) o := by
    have e₁ : condField J v (g + h) 1 = condField J v g 0 + condField J v h 1 := by
      funext x
      by_cases hxv : x = v <;> simp [condField, hxv, add_assoc]
    have e₂ : condField J v (g - h) (-1) = condField J v g 0 - condField J v h 1 := by
      funext x
      by_cases hxv : x = v <;> simp [condField, hxv]
      ring
    rw [e₁, e₂]
    refine ihA (A.erase v) (Finset.erase_ssubset hvA) _ (cutMatrix J v) _ _ (isFerromagnetic_cutMatrix hJ v) (fun x y hxy hx => ?_)
      (fun x => ?_) (fun x hx => ?_) rfl o
    · by_cases hxv : x = v
      · simp [cutMatrix, hxv] at hx
      by_cases hyv : y = v
      · simp [cutMatrix, hyv] at hx
      exact Finset.mem_erase.mpr ⟨hxv, hJA x y hxy (by simpa [cutMatrix, hxv, hyv] using hx)⟩
    · by_cases hxv : x = v
      · simp [condField, hxv]
      · simpa [condField, hxv] using add_nonneg (hh x) (hJ.2 x v hxv)
    · by_cases hxv : x = v
      · simp [condField, hxv] at hx
      refine Finset.mem_erase.mpr ⟨hxv, ?_⟩
      by_cases hhx : h x = 0
      · exact hJA x v hxv (by simpa [condField, hxv, hhx] using hx)
      · exact hhA x hhx
  -- the means with the field at `v` changed
  have hm (f : X → ℝ) (c : ℝ) (w : X) (hw : w = v) : signMean J (update f v c) w = Real.tanh (c + effField J v f) := by
    rw [hw, signMean_self hJ.1, effField_update, update_self]
  have ho (f : X → ℝ) (c : ℝ) : signMean J (update f v c) o =
      (signMean (cutMatrix J v) (condField J v f 1) o + signMean (cutMatrix J v) (condField J v f (-1)) o) / 2 +
      (signMean (cutMatrix J v) (condField J v f 1) o - signMean (cutMatrix J v) (condField J v f (-1)) o) / 2 * Real.tanh (c + effField J v f) := by
    rw [signMean_of_ne hJ.1 _ hvo.symm, effField_update, update_self, condField_update, condField_update]
  have eadd (c : ℝ) : update g v c + update h v 0 = update (g + h) v c := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]
  have esub (c : ℝ) : update g v c - update h v 0 = update (g - h) v c := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv]
  have k₁ := ih₁ (update g v (g v)) v
  rw [eadd, esub, hm _ _ v rfl, hm _ _ v rfl, hm _ _ v rfl] at k₁
  obtain ⟨H, hH₁, hH₂⟩ := dingSongSunAlgebra _ _ _ (h v) (hh v) k₁
  have k₂ := ih₁ (update g v (g v + H)) o
  rw [eadd, esub, ho, ho, ho] at k₂
  have hc (f : X → ℝ) : 0 ≤ (signMean (cutMatrix J v) (condField J v f 1) o - signMean (cutMatrix J v) (condField J v f (-1)) o) / 2 :=
    div_nonneg (sub_nonneg.mpr (condMean_neg_le hJ f o v)) zero_le_two
  rw [add_right_comm (g v) H, add_right_comm (g v) H] at k₂
  have key := combine (hh v) (hc (g + h)) (hc (g - h)) hH₁ hH₂ (tanh_add _ _) k₂ (by linarith only [ih₂])
  have u₁ := ho (g + h) (g v + h v)
  have u₂ := ho (g - h) (g v - h v)
  have u₃ := ho h (h v)
  rw [← Pi.add_apply, update_eq_self, Pi.add_apply] at u₁
  rw [← Pi.sub_apply, update_eq_self, Pi.sub_apply] at u₂
  rw [update_eq_self] at u₃
  rw [u₁, u₂, u₃, add_right_comm (g v), sub_add_eq_add_sub, add_comm (h v)]
  simpa only [zero_add] using key

/-- **The theorem of Ding, Song and Sun** for the finite sums. -/
public theorem signMean_sub_le {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (g : X → ℝ) {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (o : X) :
    DSS.signMean J (g + h) o - DSS.signMean J (g - h) o ≤ 2 * DSS.signMean J h o :=
  signMean_sub_le_aux Finset.univ _ J g h hJ (fun x _ _ _ => Finset.mem_univ x) hh (fun x _ => Finset.mem_univ x) rfl o

/-- **The theorem of Ding, Song and Sun** for the means of signs in the fields `g ± h` and `±h`. -/
public theorem dingSongSunMeans : Phi44Eps.DingSongSun.partMeans.Stmt := by
  classical
  intro X _ J g h hJ hh o
  simp only [fieldMean_ferroLaw_top]
  rw [signMean_neg, sub_neg_eq_add, ← two_mul]
  exact signMean_sub_le hJ g hh o

end Phi44Eps.Proofs
