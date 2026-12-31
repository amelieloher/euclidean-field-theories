module

public import YMFlow.Lib.LatticeSym.PC1
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Polynomials, helper: lattice sums on a torus

The sums `Σ_z (1 + |x - z|)^{-8} ≤ B₂⁴` over the points of a torus (uniform in the side), the sums of `e^{-κ r}` and
`(1+r)^{-8}` over the links, `r` the distance from a finite anchor set, `e^{-κr} ≤ C(κ)(1+r)^{-8}`, the distance of
coarse positions (`|by - by'| ≤ b|y - y'|`) and `L^k e^{-aL³} ≤ K e^{-wL}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2

/-- `Σ_{n ∈ ℤ} (1+|n|)^{-2}`. -/
def B2 : ℝ := ∑' n : ℤ, ((1 + |(n : ℝ)|) ^ 2)⁻¹

theorem summable_B2 : Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have hs : Summable fun k : ℕ => ((1 + (k : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k => ?_
    simp only [one_div, Nat.cast_add, Nat.cast_one]
    ring
  refine Summable.of_nat_of_neg (hs.congr fun k => ?_) (hs.congr fun k => ?_)
  · simp
  · simp

theorem B2_nonneg : 0 ≤ B2 := tsum_nonneg fun _ => by positivity

theorem sum_zmod_poly_le (L : ℕ+) :
    ∑ t : Torus L, ((1 + (CoordAbs.cabs t : ℝ)) ^ 2)⁻¹ ≤ B2 := by
  have hinj : Function.Injective (fun t : Torus L => ZMod.valMinAbs t) := fun a b h => by
    rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b]
    exact congrArg _ h
  have e : ∀ t : Torus L, ((1 + (CoordAbs.cabs t : ℝ)) ^ 2)⁻¹ =
      (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) (ZMod.valMinAbs t) := fun t => by
    show ((1 + ((ZMod.valMinAbs t).natAbs : ℝ)) ^ 2)⁻¹ = _
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [e]
  calc ∑ t : Torus L, ((1 + |((ZMod.valMinAbs t : ℤ) : ℝ)|) ^ 2)⁻¹
      = ∑ n ∈ Finset.univ.image (fun t : Torus L => ZMod.valMinAbs t), ((1 + |(n : ℝ)|) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) (fun a _ b _ h => hinj h)).symm
    _ ≤ B2 := summable_B2.sum_le_tsum _ fun _ _ => by positivity

theorem sum_pt_poly_le (L : ℕ+) (x : Pt (Torus L)) :
    ∑ z : Pt (Torus L), ((1 + (pdist x z : ℝ)) ^ 8)⁻¹ ≤ B2 ^ 4 := by
  have h1 : ∀ z : Pt (Torus L), ((1 + (pdist x z : ℝ)) ^ 8)⁻¹ ≤
      ∏ k, ((1 + (CoordAbs.cabs (x k - z k) : ℝ)) ^ 2)⁻¹ := fun z => by
    rw [Finset.prod_inv_distrib]
    have hk : ∀ k, (CoordAbs.cabs (x k - z k) : ℝ) ≤ pdist x z := fun k => by
      exact_mod_cast Finset.le_sup (f := fun i => CoordAbs.cabs (x i - z i)) (Finset.mem_univ k)
    refine inv_anti₀ (Finset.prod_pos fun k _ => by positivity) ?_
    calc ∏ k : Dir, (1 + (CoordAbs.cabs (x k - z k) : ℝ)) ^ 2 ≤ ∏ _k : Dir, (1 + (pdist x z : ℝ)) ^ 2 :=
          Finset.prod_le_prod (fun k _ => by positivity) fun k _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [hk k]) 2
      _ = (1 + (pdist x z : ℝ)) ^ 8 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Fintype.prod_sum (fun k t => ((1 + (CoordAbs.cabs (x k - t) : ℝ)) ^ 2)⁻¹)]
  have h2 : ∀ k, ∑ t : Torus L, ((1 + (CoordAbs.cabs (x k - t) : ℝ)) ^ 2)⁻¹ ≤ B2 := fun k => by
    rw [← (Equiv.subLeft (x k)).sum_comp]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    exact sum_zmod_poly_le L
  calc ∏ k : Dir, ∑ t : Torus L, ((1 + (CoordAbs.cabs (x k - t) : ℝ)) ^ 2)⁻¹
      ≤ ∏ _k : Dir, B2 :=
        Finset.prod_le_prod (fun k _ => Finset.sum_nonneg fun _ _ => by positivity) fun k _ => h2 k
    _ = B2 ^ 4 := by simp

theorem sum_link_poly_le (L : ℕ+) (x : Pt (Torus L)) :
    ∑ y : Link (Torus L), ((1 + (pdist x y.1 : ℝ)) ^ 8)⁻¹ ≤ 4 * B2 ^ 4 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  linarith [sum_pt_poly_le L x]

/-! ## Sums of functions of the distance from an anchor set -/

theorem exists_posDistTo {L : ℕ+} {Ys : Finset (Pt (Torus L))} (hY : Ys.Nonempty) (x : Pt (Torus L)) :
    ∃ y ∈ Ys, posDistTo Ys x = pdist x y := by
  unfold posDistTo
  rw [dif_pos hY]
  exact Finset.exists_mem_eq_inf' hY _

/-- A decreasing function of the distance from the anchor set is at most the sum over the anchors. -/
theorem le_sum_anchor {L : ℕ+} {Ys : Finset (Pt (Torus L))} (hY : Ys.Nonempty) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (x : Pt (Torus L)) :
    g (posDistTo Ys x) ≤ ∑ y ∈ Ys, g (pdist x y) := by
  obtain ⟨y, hy, h⟩ := exists_posDistTo hY x
  rw [h]
  exact Finset.single_le_sum (fun y _ => hg _) hy

theorem sum_exp_posDistTo_le {L : ℕ+} {Ys : Finset (Pt (Torus L))} (hY : Ys.Nonempty) {κ : ℝ} (hκ : 0 < κ) :
    ∑ e : Link (Torus L), Real.exp (-(κ * (posDistTo Ys e.1 : ℝ))) ≤
      Ys.card * (4 * YMFlow.Lib.LatticeSym.ptSum κ) := by
  calc ∑ e : Link (Torus L), Real.exp (-(κ * (posDistTo Ys e.1 : ℝ)))
      ≤ ∑ e : Link (Torus L), ∑ y ∈ Ys, Real.exp (-(κ * (pdist e.1 y : ℝ))) :=
        Finset.sum_le_sum fun e _ =>
          le_sum_anchor hY (fun n => Real.exp (-(κ * (n : ℝ)))) (fun _ => (Real.exp_pos _).le) e.1
    _ = ∑ y ∈ Ys, ∑ e : Link (Torus L), Real.exp (-(κ * (pdist y e.1 : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => ?_
        rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps]
    _ ≤ ∑ _y ∈ Ys, 4 * YMFlow.Lib.LatticeSym.ptSum κ :=
        Finset.sum_le_sum fun y _ => YMFlow.Lib.LatticeSym.sum_link_le L hκ y
    _ = Ys.card * (4 * YMFlow.Lib.LatticeSym.ptSum κ) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `e^{-κr} ≤ 2⁸(1 + 8!/κ⁸)(1+r)^{-8}`. -/
theorem exp_neg_le_inv_pow {κ r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    Real.exp (-(κ * r)) ≤ 2 ^ 8 * (1 + (Nat.factorial 8 : ℝ) / κ ^ 8) * ((1 + r) ^ 8)⁻¹ := by
  have h1 : (1 + r) ^ 8 ≤ 2 ^ 8 * (1 + r ^ 8) := by
    rcases le_total r 1 with h | h
    · have : (1 + r) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
      nlinarith [pow_nonneg hr 8]
    · have : (1 + r) ^ 8 ≤ (2 * r) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
      rw [mul_pow] at this
      nlinarith [pow_nonneg hr 8]
  have h2 : r ^ 8 ≤ (Nat.factorial 8 : ℝ) / κ ^ 8 * Real.exp (κ * r) := by
    have := Real.pow_div_factorial_le_exp (x := κ * r) (mul_nonneg hκ.le hr) 8
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc r ^ 8 * κ ^ 8 = (κ * r) ^ 8 := by ring
      _ ≤ _ := by linarith
  have h3 : 1 ≤ Real.exp (κ * r) := Real.one_le_exp (mul_nonneg hκ.le hr)
  have h4 : (1 + r) ^ 8 ≤ 2 ^ 8 * (1 + (Nat.factorial 8 : ℝ) / κ ^ 8) * Real.exp (κ * r) := by
    have : 0 ≤ (Nat.factorial 8 : ℝ) / κ ^ 8 := by positivity
    nlinarith
  have hp : 0 < (1 + r) ^ 8 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ## Coarse positions -/

theorem pdist_coarsePosT_le {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y o : Pt (Torus Lc)) :
    pdist (coarsePosT b Lf y) (coarsePosT b Lf o) ≤ b * pdist y o := by
  unfold pdist
  refine Finset.sup_le fun k _ => (YMFlow.Lib.LatticeSym.cabs_scl_sub h (y k) (o k)).trans ?_
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun i => CoordAbs.cabs (y i - o i)) (Finset.mem_univ k))

/-! ## A superpolynomial bound -/

theorem lin_le_cubic {a w L : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (hL : 1 ≤ L) :
    w * L ≤ a * L ^ 3 / 2 + w * max 1 (2 * w / a) := by
  rcases le_or_gt L (max 1 (2 * w / a)) with h | h
  · have : w * L ≤ w * max 1 (2 * w / a) := mul_le_mul_of_nonneg_left h hw
    have : 0 ≤ a * L ^ 3 / 2 := by positivity
    linarith
  · have h2 : 2 * w / a < L := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : 2 * w < a * L := by rw [div_lt_iff₀ ha] at h2; linarith
    have h4 : L ≤ L ^ 2 := by nlinarith
    have h6 : 0 ≤ w * max 1 (2 * w / a) := mul_nonneg hw (le_trans zero_le_one (le_max_left _ _))
    have h7 : w * L ≤ a * L * L ^ 2 / 2 := by nlinarith
    have h8 : a * L * L ^ 2 / 2 = a * L ^ 3 / 2 := by ring
    linarith

/-- `L^k e^{-aL³} ≤ K e^{-wL}` for `L ≥ 1`. -/
theorem cubic_exp_le {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    L ^ k * Real.exp (-(a * L ^ 3)) ≤ K * Real.exp (-(w * L)) := by
  refine ⟨(Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp (w * max 1 (2 * w / a)), by positivity, fun L hL => ?_⟩
  have h1 : L ^ k ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp (a * L ^ 3 / 2) := by
    have := Real.pow_div_factorial_le_exp (x := a * L ^ 3 / 2) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at this
    have hLk : L ^ k ≤ (L ^ 3) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hL (by omega)
    have e : (L ^ 3) ^ k = (2 / a) ^ k * (a * L ^ 3 / 2) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e] at hLk
    calc L ^ k ≤ (2 / a) ^ k * (a * L ^ 3 / 2) ^ k := hLk
      _ ≤ (2 / a) ^ k * (Real.exp (a * L ^ 3 / 2) * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h3 := lin_le_cubic ha hw hL
  calc L ^ k * Real.exp (-(a * L ^ 3))
      ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp (a * L ^ 3 / 2) * Real.exp (-(a * L ^ 3)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp (-(a * L ^ 3 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (Nat.factorial k : ℝ) * (2 / a) ^ k * Real.exp (w * max 1 (2 * w / a) + -(w * L)) := by
        gcongr; linarith
    _ = _ := by rw [Real.exp_add]; ring

end YMFlow.M2.Proofs.Polynomials
