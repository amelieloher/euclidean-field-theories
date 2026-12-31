module

public import SigmaModel.Proofs.Step.LowExpansion.FieldOrders
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-! Uniform smallness of every mean and chart argument along the Taylor segment (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- The absolute mass of a kernel row bounds its action on a bounded vector field. -/
theorem pathApply_norm_le {A B : Type} {n : ℕ} (K : A → B → ℝ)
    (hK : FiniteKernelRows K) (a : A) (f : B → ℝ → Amb n) (t R D : ℝ)
    (hR : ∑' b, |K a b| ≤ R) (hD : 0 ≤ D) (hf : ∀ b, ‖f b t‖ ≤ D) :
    ‖pathApply K f a t‖ ≤ R * D := by
  let S := (hK a).toFinset
  have hz (b : B) (hb : b ∉ S) : K a b = 0 := by
    by_contra h
    exact hb ((Set.Finite.mem_toFinset (hK a)).mpr h)
  rw [pathApply, tsum_eq_sum (s := S) (fun b hb => by simp [hz b hb])]
  calc
    _ ≤ ∑ b ∈ S, ‖K a b • f b t‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, |K a b| * D := Finset.sum_le_sum fun b _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf b) (abs_nonneg _)
    _ = (∑' b, |K a b|) * D := by
      rw [← Finset.sum_mul, tsum_eq_sum (s := S) (fun b hb => by simp [hz b hb])]
    _ ≤ _ := mul_le_mul_of_nonneg_right hR hD

/-- Subtracting a constant field commutes with a finite row. -/
theorem pathApply_sub_const {A B : Type} {n : ℕ} (K : A → B → ℝ)
    (hK : FiniteKernelRows K) (a : A) (f : B → ℝ → Amb n) (t : ℝ) (e : Amb n) :
    pathApply K (fun b t => f b t - e) a t =
      pathApply K f a t - (∑' b, K a b) • e := by
  let S := (hK a).toFinset
  have hz (b : B) (hb : b ∉ S) : K a b = 0 := by
    by_contra h
    exact hb ((Set.Finite.mem_toFinset (hK a)).mpr h)
  simp only [pathApply]
  rw [tsum_eq_sum (s := S) (fun b hb => by simp [hz b hb]),
    tsum_eq_sum (s := S) (fun b hb => by simp [hz b hb]), tsum_eq_sum (s := S) hz]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

/-- Absolute row bounds of the finite stencils used in the sampling and numerator. -/
structure StencilMass {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : SigmaModel.FormalInput X X') (R : ℝ) : Prop where
  rows : ∀ r, ∑' x, |I.rows r x| ≤ R
  rows' : ∀ r, ∑' Y, |I.rows' r Y| ≤ R
  full : ∀ h, ∑' x, |I.full h x| ≤ R
  fullT : ∀ x, ∑' h, |I.full h x| ≤ R
  cov : ∀ x, ∑' y, |I.ops.cov x y| ≤ R
  isoM : ∀ h, ∑' r, |I.ops.isoM h r| ≤ R
  isoMT : ∀ r, ∑' h, |I.ops.isoM h r| ≤ R
  isoN : ∀ h, ∑' r, |I.ops.isoN h r| ≤ R
  isoNT : ∀ r, ∑' h, |I.ops.isoN h r| ≤ R
  avg : ∀ Y, ∑' x, |I.ops.avg Y x| ≤ R
  prec : ∀ x, ∑' y, |I.prec x y| ≤ R
  precT : ∀ y, ∑' x, |I.prec x y| ≤ R

theorem sqrt_chord {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |Real.sqrt (1 - a) - 1| ≤ a := by
  have h₁ := Real.sqrt_nonneg (1 - a)
  have h₂ := Real.sq_sqrt (show 0 ≤ 1 - a by linarith)
  have h₃ : Real.sqrt (1 - a) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (show 1 - a ≤ 1 by linarith)).trans_eq Real.sqrt_one
  rw [abs_of_nonpos (sub_nonpos.mpr h₃)]
  nlinarith

namespace FormalInput

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

/-- The endpoint estimates needed for applying the ordinary scalar radical and log
composition bounds at every point of the Taylor segment. -/
structure PathValues (t : ℝ) : Prop where
  out_unit : ∀ Y, ‖pathOut φ Y t‖ = 1
  ref_unit : ∀ x, ‖pathRef I φ x t‖ = 1
  out_rad : ∀ Y, 1 - t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) ∈
    Set.Icc (1 / 2 : ℝ) 2
  chart_rad : ∀ x, 1 - inner ℝ (pathChart I φ x t) (pathChart I φ x t) ∈
    Set.Icc (1 / 2 : ℝ) 2
  mean_norm : ∀ Y, ‖pathBlockMean I φ Y t‖ ∈ Set.Icc (1 / 2 : ℝ) 2

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem out_small {t R : ℝ} (_hR : 1 ≤ R) (ht : 0 ≤ t)
    (hsmall : t * R ≤ 1 / 2) (he : ‖φ Leg.pole‖ = 1)
    (hv : ∀ Y, ‖φ (Leg.out Y)‖ ≤ R) (Y : X') :
    ‖pathOut φ Y t - φ Leg.pole‖ ≤ 2 * t * R := by
  let a := t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y))
  have ha : 0 ≤ a := by dsimp [a]; rw [real_inner_self_eq_norm_sq]; positivity
  have ha' : a ≤ t * R := by
    dsimp [a]
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    have h := mul_le_mul_of_nonneg_left (hv Y) ht
    have hnon : 0 ≤ t * ‖φ (Leg.out Y)‖ := by positivity
    nlinarith only [h, hsmall, sq_nonneg (t * ‖φ (Leg.out Y)‖),
      mul_le_mul_of_nonneg_left h (show 0 ≤ t * R by positivity),
      mul_le_mul_of_nonneg_left (h.trans hsmall) hnon]
  have h₁ := sqrt_chord ha (ha'.trans (by linarith))
  have heq : pathOut φ Y t - φ Leg.pole =
      (Real.sqrt (1 - a) - 1) • φ Leg.pole + t • φ (Leg.out Y) := by
    dsimp [pathOut, a]
    rw [sub_smul, one_smul]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht]
    nlinarith only [h₁.trans ha', mul_le_mul_of_nonneg_left (hv Y) ht])

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem out_unit_of_small {t R : ℝ} (_hR : 1 ≤ R) (ht : 0 ≤ t)
    (hsmall : t * R ≤ 1 / 2) (he : ‖φ Leg.pole‖ = 1)
    (hv : ∀ Y, ‖φ (Leg.out Y)‖ ≤ R)
    (htan : ∀ Y, inner ℝ (φ Leg.pole) (φ (Leg.out Y)) = 0) (Y : X') :
    ‖pathOut φ Y t‖ = 1 ∧
      1 - t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have hle := mul_le_mul_of_nonneg_left (hv Y) ht
  have hq : t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) ≤ 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (hle.trans hsmall) 2).trans_eq (by norm_num)
  have h0 : 0 ≤ t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hpos : 0 ≤ 1 - t ^ 2 * inner ℝ (φ (Leg.out Y)) (φ (Leg.out Y)) := by linarith
  have hE : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcross : inner ℝ (φ (Leg.out Y)) (φ Leg.pole) = 0 := by
    rw [real_inner_comm, htan]
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  have heq : inner ℝ (pathOut φ Y t) (pathOut φ Y t) = 1 := by
    simp only [pathOut, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hE, htan, hcross, mul_zero, add_zero, zero_add, mul_one]
    nlinarith [Real.sq_sqrt hpos]
  rw [real_inner_self_eq_norm_sq] at heq
  nlinarith [norm_nonneg (pathOut φ Y t)]

/-- Smallness of the chart coordinate follows from cancellation of constants in
the two gradient rows, then three absolutely bounded kernel operations. -/
private theorem pathOffset_bound (hS : FiniteFieldStencils I) (hM : FieldMass I)
    {R t : ℝ} (hB : StencilMass I R) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (hsmall : t * R ≤ 1 / 2) (he : ‖φ Leg.pole‖ = 1)
    (hv : ∀ Y, ‖φ (Leg.out Y)‖ ≤ R) :
    ∀ h, ‖pathOffset I φ h t‖ ≤ 4 * t * R ^ 3 := by
  have hOut := out_small φ hR ht hsmall he hv
  have hd (r : RowOf X') : ‖pathDual I φ r t‖ ≤ 2 * t * R ^ 2 := by
    unfold pathDual
    have h := pathApply_norm_le I.rows' hS.rows' r
      (fun Y t => pathOut φ Y t - φ Leg.pole) t R (2 * t * R)
      (hB.rows' r) (by positivity) hOut
    rw [pathApply_sub_const _ hS.rows', hM.rows', zero_smul, sub_zero] at h
    convert h using 1; ring
  have hc (h : RowOf X ⊕ X') : ‖pathCarry I φ h t‖ ≤ 2 * t * R ^ 3 := by
    unfold pathCarry
    convert pathApply_norm_le _ hS.isoM h _ t R _ (hB.isoM h) (by positivity) hd using 1
    ring
  have hr (r : RowOf X) :
      ‖pathApply I.rows (pathRef I φ) r t‖ ≤ 2 * t * R ^ 2 := by
    have h := pathApply_norm_le I.rows hS.rows r
      (fun x t => pathRef I φ x t - φ Leg.pole) t R (2 * t * R)
      (hB.rows r) (by positivity) (fun x => hOut (I.parent x))
    rw [pathApply_sub_const _ hS.rows, hM.rows, zero_smul, sub_zero] at h
    convert h using 1; ring
  have ho (r : RowOf X ⊕ X') : ‖pathOffset I φ r t‖ ≤ 4 * t * R ^ 3 := by
    cases r with
    | inl r =>
      exact (norm_sub_le _ _).trans (by
        change ‖pathApply I.rows (pathRef I φ) r t‖ +
          ‖pathCarry I φ (.inl r) t‖ ≤ _
        nlinarith only [hr r, hc (.inl r), mul_le_mul_of_nonneg_left hR
          (show 0 ≤ 2 * t * R ^ 2 by positivity)])
    | inr Y =>
      change ‖pathOut φ Y t - pathOut φ Y t - pathCarry I φ (.inr Y) t‖ ≤ _
      rw [sub_self, zero_sub, norm_neg]
      exact (hc (.inr Y)).trans (by nlinarith [show 0 ≤ t*R^3 by positivity])

  exact ho

omit [AddCommGroup X] [AddCommGroup X'] in
private theorem tang_norm_of_unit {p : Amb n} (hp : ‖p‖ = 1) (v : Amb n) :
    ‖tang p v‖ ≤ ‖v‖ :=
  ExpSquareTangent.norm_tang_le (⟨p, mem_sphere_zero_iff_norm.mpr hp⟩ : Sph n) v

private theorem pathMean_bound (hS : FiniteFieldStencils I)
    {R t : ℝ} (hB : StencilMass I R) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (hRef : ∀ x, ‖pathRef I φ x t‖ = 1)
    (ho : ∀ r, ‖pathOffset I φ r t‖ ≤ 4 * t * R ^ 3) (x : X) :
    ‖pathMean I φ x t‖ ≤ 4 * t * R ^ 5 := by
  have hf (y : X) : ‖pathApply (kerT I.full) (pathOffset I φ) y t‖ ≤ 4 * t * R ^ 4 := by
    have hh := pathApply_norm_le (kerT I.full) hS.fullT y (pathOffset I φ)
      t R (4*t*R^3) (hB.fullT y) (by positivity) ho
    exact hh.trans_eq (by ring)
  have hproj (y : X) : ‖tang (pathRef I φ y t)
      (pathApply (kerT I.full) (pathOffset I φ) y t)‖ ≤ 4 * t * R ^ 4 :=
    (tang_norm_of_unit (hRef y) _).trans (hf y)
  unfold pathMean
  rw [norm_neg]
  refine (tang_norm_of_unit (hRef x) _).trans ?_
  have hh := pathApply_norm_le I.ops.cov hS.cov x
    (fun y s => tang (pathRef I φ y s) (pathApply (kerT I.full) (pathOffset I φ) y s))
    t R (4*t*R^4) (hB.cov x) (by positivity) hproj
  exact hh.trans_eq (by ring)

/-- Smallness of the chart coordinate follows from cancellation of constants in
the two gradient rows, then three absolutely bounded kernel operations. -/
theorem pathChart_bound (hS : FiniteFieldStencils I) (hM : FieldMass I)
    {R t : ℝ} (hB : StencilMass I R) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (hsmall : t * R ≤ 1 / 2) (he : ‖φ Leg.pole‖ = 1)
    (hv : ∀ Y, ‖φ (Leg.out Y)‖ ≤ R) (hn : ∀ x, ‖φ (Leg.noise x)‖ ≤ R)
    (htan : ∀ Y, inner ℝ (φ Leg.pole) (φ (Leg.out Y)) = 0) (x : X) :
    ‖pathChart I φ x t‖ ≤ 5 * t * R ^ 5 := by
  have hRef (y : X) : ‖pathRef I φ y t‖ = 1 :=
    (out_unit_of_small φ hR ht hsmall he hv htan (I.parent y)).1
  have ho := pathOffset_bound I φ hS hM hB hR ht hsmall he hv
  have hm := pathMean_bound I φ hS hB hR ht hRef ho x
  change ‖pathMean I φ x t + t • tang (pathRef I φ x t) (φ (Leg.noise x))‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hnoise := (tang_norm_of_unit (hRef x) (φ (Leg.noise x))).trans (hn x)
  have hpow : R ≤ R ^ 5 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 5 by decide)
  nlinarith only [hm, mul_le_mul_of_nonneg_left hnoise ht, mul_le_mul_of_nonneg_left hpow ht]

/-- The graph chart and the block normalization remain in compact smooth domains. -/
theorem path_values (hS : FiniteFieldStencils I) (hM : FieldMass I)
    {R t : ℝ} (hB : StencilMass I R) (hR : 1 ≤ R) (ht : 0 ≤ t)
    (hsmall : t * R ^ 6 ≤ 1 / 100) (he : ‖φ Leg.pole‖ = 1)
    (hv : ∀ Y, ‖φ (Leg.out Y)‖ ≤ R) (hn : ∀ x, ‖φ (Leg.noise x)‖ ≤ R)
    (htan : ∀ Y, inner ℝ (φ Leg.pole) (φ (Leg.out Y)) = 0) :
    PathValues I φ t := by
  have hpow (j : ℕ) (hj : j ≤ 6) : t * R ^ j ≤ t * R ^ 6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) ht
  have hsmall' : t * R ≤ 1 / 2 := by
    have h := hpow 1 (by decide)
    rw [pow_one] at h
    linarith
  have hOut := out_small φ hR ht hsmall' he hv
  have hunit := out_unit_of_small φ hR ht hsmall' he hv htan
  have hRef (x : X) : ‖pathRef I φ x t‖ = 1 := (hunit (I.parent x)).1
  have hChart := pathChart_bound I φ hS hM hB hR ht hsmall' he hv hn htan
  have hc (x : X) : ‖pathChart I φ x t‖ ≤ 1 / 2 := by
    nlinarith only [hChart x, hpow 5 (by decide), hsmall]
  have hr (x : X) :
      1 - inner ℝ (pathChart I φ x t) (pathChart I φ x t) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    rw [real_inner_self_eq_norm_sq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hc x) 2
    exact ⟨by nlinarith, by nlinarith [sq_nonneg ‖pathChart I φ x t‖]⟩
  have hf (x : X) : ‖pathFineSpin I φ x t - φ Leg.pole‖ ≤ 12 * t * R ^ 5 := by
    let c := inner ℝ (pathChart I φ x t) (pathChart I φ x t)
    have hc' : 0 ≤ c := by dsimp [c]; rw [real_inner_self_eq_norm_sq]; positivity
    have hcs : c ≤ ‖pathChart I φ x t‖ := by
      dsimp [c]
      rw [real_inner_self_eq_norm_sq]
      nlinarith only [mul_le_mul_of_nonneg_left (hc x) (norm_nonneg (pathChart I φ x t)),
        norm_nonneg (pathChart I φ x t)]
    have hcle : c ≤ 1 := hcs.trans ((hc x).trans (by norm_num))
    have hh := sqrt_chord hc' hcle
    have heq : pathFineSpin I φ x t - φ Leg.pole =
        (Real.sqrt (1 - c) - 1) • pathRef I φ x t + pathChart I φ x t +
          (pathRef I φ x t - φ Leg.pole) := by
      dsimp [pathFineSpin, c]
      rw [sub_smul, one_smul]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, hRef, mul_one]
    have hp : R ≤ R ^ 5 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 5 by decide)
    have hr' : ‖pathRef I φ x t - φ Leg.pole‖ ≤ 2*t*R := hOut (I.parent x)
    nlinarith only [hh.trans hcs, hChart x, hr',
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * t by positivity)]
  have hmean (Y : X') : ‖pathBlockMean I φ Y t - φ Leg.pole‖ ≤ 12 * t * R ^ 6 := by
    have h := pathApply_norm_le I.ops.avg hS.avg Y
      (fun x t => pathFineSpin I φ x t - φ Leg.pole) t R (12 * t * R ^ 5)
      (hB.avg Y) (by positivity) hf
    rw [pathApply_sub_const _ hS.avg, (hM.avg Y).tsum_eq, one_smul] at h
    change ‖pathApply I.ops.avg (pathFineSpin I φ) Y t - φ Leg.pole‖ ≤ _
    exact h.trans_eq (by ring)
  refine ⟨fun Y => (hunit Y).1, hRef, fun Y => (hunit Y).2, hr, fun Y => ?_⟩
  have hdist := hmean Y
  have hnorm := norm_sub_norm_le (pathBlockMean I φ Y t) (φ Leg.pole)
  have hnorm' := norm_sub_norm_le (φ Leg.pole) (pathBlockMean I φ Y t)
  rw [he] at hnorm
  rw [he, norm_sub_rev] at hnorm'
  exact ⟨by linarith, by linarith⟩

/-- The coordinate at the endpoint is tangent to the parent on the whole segment. -/
theorem pathChart_tangent_at {t : ℝ} (h : PathValues I φ t) (x : X) :
    inner ℝ (pathRef I φ x t) (pathChart I φ x t) = 0 := by
  have he : inner ℝ (pathRef I φ x t) (pathRef I φ x t) = 1 := by
    rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
  have htang (v : Amb n) : inner ℝ (pathRef I φ x t)
      (SigmaModel.tang (pathRef I φ x t) v) = 0 := by
    rw [SigmaModel.tang,inner_sub_right,real_inner_smul_right,he,mul_one,sub_self]
  rw [pathChart,pathMean,inner_add_right,inner_neg_right,real_inner_smul_right,htang,htang]
  simp

theorem pathFineSpin_unit_at {t : ℝ} (h : PathValues I φ t) (x : X) :
    ‖pathFineSpin I φ x t‖ = 1 := by
  have he : inner ℝ (pathRef I φ x t) (pathRef I φ x t) = 1 := by
    rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
  have ht := pathChart_tangent_at I φ h x
  have ht' : inner ℝ (pathChart I φ x t) (pathRef I φ x t) = 0 := by
    rw [real_inner_comm,ht]
  have hpos : 0 ≤ 1-inner ℝ (pathChart I φ x t) (pathChart I φ x t) := by
    linarith [(h.chart_rad x).1]
  have hv : inner ℝ (pathFineSpin I φ x t) (pathFineSpin I φ x t) = 1 := by
    simp only [pathFineSpin, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he, ht, ht', mul_zero, add_zero, zero_add, mul_one]
    nlinarith [Real.sq_sqrt hpos]
  rw [real_inner_self_eq_norm_sq] at hv
  nlinarith [norm_nonneg (pathFineSpin I φ x t)]

end FormalInput

end SigmaModel.LowExpansionAux


