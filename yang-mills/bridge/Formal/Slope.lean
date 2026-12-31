import Simple

/-!
Adjoint Casimir in the normalized link metric. A diagonal generator
suffices by the invariant scalar theorem. We compute its adjoint trace
as a sum of real rank-one traces, without making a basis choice for
the native color space.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS.SU

open Matrix Finset
open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {n : ℕ}

private def diag (u : Idx n → ℝ) : Mat n :=
  Matrix.diagonal fun i => Complex.I * (u i:ℂ)

private lemma diag_mem {u : Idx n → ℝ} (h : ∑ i, u i = 0) : diag u ∈ (group n).lie := by
  rw [mem]
  constructor
  · ext i j
    rw [star_eq_conjTranspose,conjTranspose_apply,Matrix.neg_apply]
    by_cases hij : i = j
    · subst j; simp [diag]
    simp [diag,hij,Ne.symm hij]
  · simp [diag,trace_diagonal,← Finset.mul_sum,← Complex.ofReal_sum,h]

private lemma diag_norm (u : Idx n → ℝ) :
    -(diag u * diag u).trace.re = ∑ i, (u i)^2 := by
  unfold diag
  rw [diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by simp; ring

private lemma diag_comm (u : Idx n → ℝ) (X : Mat n) (i j : Idx n) :
    bracket (diag u) (bracket (diag u) X) i j =
      (-(u i-u j)^2:ℝ) • X i j := by
  simp only [bracket,diag, Matrix.sub_apply,diagonal_mul,mul_diagonal]
  apply Complex.ext
  · rw [Complex.smul_re]
    simp
    ring
  · rw [Complex.smul_im]
    simp
    ring

private def part (i j : Idx n) (z : ℂ) : Mat n :=
  z.re • reUnit i j + z.im • imUnit i j

private lemma single_part (i j : Idx n) (z : ℂ) :
    part i j z = single i j z - star (single i j z) := by
  rw [part, reUnit, imUnit, star_eq_conjTranspose, conjTranspose_single,
    smul_sub, smul_add, smul_add]
  unfold unit
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,single_apply,
    Complex.real_smul, smul_eq_mul,Complex.star_def]
  split <;> split <;> apply Complex.ext <;> simp

private lemma sum_part (X : Mat n) (hs : star X = -X) :
    (∑ i, ∑ j, part i j (X i j)) = (2:ℝ) • X := by
  simp only [single_part,sum_sub_distrib,← star_sum,← matrix_eq_sum_single,
    hs,sub_neg_eq_add,two_smul]

private abbrev C (n : ℕ) := (group n).Color
private abbrev color (x : C n) : Mat n := (group n).colorMat x
private abbrev proj : Mat n →ₗ[ℝ] C n := (group n).projectColor

private def entry (i j : Idx n) : C n →ₗ[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).comp (group n).colorMat

private def slot (i j : Idx n) : Module.End ℝ (C n) :=
  (Complex.reLm.comp (entry i j)).smulRight (proj (reUnit i j)) +
  (Complex.imLm.comp (entry i j)).smulRight (proj (imUnit i j))

private lemma slot_apply (i j : Idx n) (x : C n) :
    slot i j x = proj (part i j (color x i j)) := by
  unfold part
  rw [map_add,map_smul,map_smul]
  rfl

private lemma tr_slot (i j : Idx n) (h : i ≠ j) :
    LinearMap.trace ℝ (C n) (slot i j) = 2 := by
  rw [slot, map_add,LinearMap.trace_smulRight,LinearMap.trace_smulRight]
  have hr : color (proj (reUnit i j)) = reUnit i j :=
    (group n).colorMat_project_self (re_mem i j h)
  have hi : color (proj (imUnit i j)) = imUnit i j :=
    (group n).colorMat_project_self (im_mem i j h)
  change (color (proj (reUnit i j)) i j).re + (color (proj (imUnit i j)) i j).im = 2
  rw [hr,hi]
  norm_num [reUnit, imUnit, unit, h, h.symm]

private lemma adjoint_formula {u : Idx n → ℝ} (hu : ∑ i, u i = 0) :
    (2:ℝ) • ((group n).ad (proj (diag u)) * (group n).ad (proj (diag u))) =
    ∑ i, ∑ j, (-(u i-u j)^2:ℝ) • slot i j := by
  apply LinearMap.ext
  intro x
  let A := (group n).ad (proj (diag u))
  let y := A (A x)
  have h : color y = bracket (diag u) (bracket (diag u) (color x)) := by
    have hu' : color (proj (diag u)) = diag u := (group n).colorMat_project_self (diag_mem hu)
    have step (v z : C n) : color ((group n).ad v z) = bracket (color v) (color z) :=
      (group n).colorMat_ad v z
    unfold y A
    rw [step, step, hu']
  change (2:ℝ) • y = _
  have split : (2:ℝ) • y = ∑ i, ∑ j, proj (part i j (color y i j)) := by
    have hs : star (color y) = -color y := (group n).colorMat_skew y
    have hh : proj (color y) = y := (group n).project_colorMat y
    simp only [← map_sum,sum_part _ hs,map_smul,hh]
  rw [split]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,slot_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h,diag_comm]
  unfold part
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,map_add,map_smul,smul_add,mul_smul]

private lemma difference_sum {u : Idx n → ℝ} (hu : ∑ i, u i = 0) :
    (∑ i, ∑ j, (u i-u j)^2) = 2*((n:ℝ)+2)*(∑ i, u i^2) := by
  have row (i : Idx n) : (∑ j, (u i-u j)^2) =
      (n+2:ℝ)*u i^2 + ∑ j, u j^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, mul_zero,
      sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat, Idx]
  simp_rw [row]
  rw [sum_add_distrib,← mul_sum, sum_const,card_univ,nsmul_eq_mul]
  simp [Idx]
  ring

private lemma diag_killing {u : Idx n → ℝ} (hu : ∑ i, u i = 0) :
    (group n).casimir * ⟪proj (diag u),proj (diag u)⟫_ℝ =
      2*((n:ℝ)+2)*(∑ i, u i^2) := by
  rw [← Gauge.trace_adjoint (simple n), ← difference_sum hu]
  have e := congrArg (LinearMap.trace ℝ (C n)) (adjoint_formula hu)
  have he (i j : Idx n) :
      (-(u i-u j)^2:ℝ) * (LinearMap.trace ℝ (C n)) (slot i j) =
        -(u i-u j)^2*2 := by
    by_cases h : i = j
    · simp [h]
    rw [tr_slot i j h]
  simp only [map_smul,map_sum,smul_eq_mul,he,← sum_mul,sum_neg_distrib] at e
  linarith

theorem casimir (n : ℕ) : (group n).casimir = 2*((n:ℝ)+2)^2 := by
  let u (i : Idx n) : ℝ := (if i=0 then 1 else 0)-(if i=1 then 1 else 0)
  have hz : ∑ i, u i = 0 := by simp [u,sum_sub_distrib]
  have hpos : 0 < ∑ i, u i^2 := by
    apply sum_pos' (fun i _ => sq_nonneg (u i))
    have h : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
    exact ⟨0,mem_univ _,by simp [u,h]⟩
  let x := proj (diag u)
  have h : color x = diag u := (group n).colorMat_project_self (diag_mem hz)
  have ht : -(color x*color x).trace.re = ((group n).repDim : ℝ)*⟪x,x⟫_ℝ :=
    (group n).trace_color x x
  have dim : ((group n).repDim:ℝ) = (n:ℝ)+2 := by
    change ((n+2:ℕ):ℝ) = _
    push_cast
    rfl
  rw [dim,h,diag_norm] at ht
  have nonzero : ⟪x,x⟫_ℝ ≠ 0 := by
    intro he
    rw [he,mul_zero] at ht
    exact hpos.ne' ht
  apply mul_right_cancel₀ nonzero
  calc
    _ = 2*((n:ℝ)+2)*(∑ i, u i^2) := diag_killing hz
    _ = _ := by rw [ht]; ring

/-- Slope in the normalized Wilson trace convention. -/
theorem slope (n : ℕ) :
    (group n).slopeConstant = 11*((n:ℝ)+2)^2/(12*Real.pi^2) := by
  rw [Gauge.slopeConstant, casimir]
  ring

#print axioms casimir
#print axioms slope

end YM.HS.SU
