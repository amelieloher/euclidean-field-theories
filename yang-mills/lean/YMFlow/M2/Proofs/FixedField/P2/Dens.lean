module

public import YMFlow.M2.Proofs.FixedField.P2.Fw
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Series.Series01

/-!
# l.fixedfield (i), helper: `𝔣^W` decays, and the summability of a density of degree two

`|𝔣^W(e₁,e₂)[Y₁,Y₂]| ≤ C e^{-m(|e₁|+|e₂|)} |Y₁||Y₂|` (`abs_Bw_le`, `norm_FwF_le`); `𝔣^W` is symmetric for a symmetric
`D` (`FwF_isSymm`). A form of degree two with `‖F(e₁,e₂)‖ ≤ C e^{-m(|e₁|+|e₂|)}` satisfies the summability of
d.density (`summable_density`), since `diam{0,e₁,e₂} ≤ |e₁| + |e₂|`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2 YMFlow.M2.Proofs.FixedField.P1

variable {N : ℕ} {D : Form N 2} {c M : ℝ} {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {b : ℕ} {CJ c₁ : ℝ}

theorem dec2_M_nonneg (hD : Dec2 D c M) : 0 ≤ M := by
  have h := (ContinuousMultilinearMap.opNorm_nonneg _).trans (hD ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir)))
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h

/-- The decay rate `m = min(c, c₁)/2` and the constant. -/
theorem abs_Qp_jf_le (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (z : Dir → Fin b)
    (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    |Qp D (jf Ustar z e₁ Y₁) (jf Ustar z e₂ Y₂)| ≤
      M * CJ ^ 2 * Real.exp (2 * (min c c₁ / 2) * b) *
        (∑' g : Link ℤ, Real.exp (-(min c c₁ / 2 * pdist g.1 0))) ^ 2 *
        Real.exp (-(min c c₁ / 2 * ((pdist e₁.1 0 : ℝ) + pdist e₂.1 0))) * (‖Y₁‖ * ‖Y₂‖) := by
  set m := min c c₁ / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hc hJ.2.1)
  have hmc : 2 * m ≤ c := by rw [hm]; linarith [min_le_left c c₁]
  have hmc₁ : 2 * m ≤ c₁ := by rw [hm]; linarith [min_le_right c c₁]
  have hM := dec2_M_nonneg hD
  have hCJ := hJ.1
  set S := ∑' g : Link ℤ, Real.exp (-(m * pdist g.1 0))
  have hS := Lib.Series.summable_exp_link hm0
  -- the bound of one term
  have hterm : ∀ gg : Link ℤ × Link ℤ, ‖D ![gg.1, gg.2]‖ * ‖jf Ustar z e₁ Y₁ gg.1‖ * ‖jf Ustar z e₂ Y₂ gg.2‖ ≤
      (M * CJ ^ 2 * Real.exp (2 * m * b) * Real.exp (-(m * ((pdist e₁.1 0 : ℝ) + pdist e₂.1 0))) *
        (‖Y₁‖ * ‖Y₂‖)) * (Real.exp (-(m * pdist gg.1.1 0)) * Real.exp (-(m * pdist gg.2.1 0))) := by
    intro gg
    have h1 := hD gg.1 gg.2
    have j1 : ‖jf Ustar z e₁ Y₁ gg.1‖ ≤ CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.1).1) e₁.1)) * ‖Y₁‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hJ.2.2 _ _) (norm_nonneg _))
    have j2 : ‖jf Ustar z e₂ Y₂ gg.2‖ ≤ CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.2).1) e₂.1)) * ‖Y₂‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hJ.2.2 _ _) (norm_nonneg _))
    have x1 := exp_decay_le (c := c) (c₁ := c₁) hm0.le hmc hmc₁ z gg.1 e₁
    have x2 := exp_decay_le (c := c) (c₁ := c₁) hm0.le hmc hmc₁ z gg.2 e₂
    have hE : Real.exp (-(c * ((pdist gg.1.1 0 : ℝ) + pdist gg.2.1 0))) =
        Real.exp (-(c * pdist gg.1.1 0)) * Real.exp (-(c * pdist gg.2.1 0)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE] at h1
    have hE2 : Real.exp (-(m * ((pdist e₁.1 0 : ℝ) + pdist e₂.1 0))) =
        Real.exp (-(m * pdist e₁.1 0)) * Real.exp (-(m * pdist e₂.1 0)) := by
      rw [← Real.exp_add]; ring_nf
    have hE3 : Real.exp (2 * m * b) = Real.exp (m * b) * Real.exp (m * b) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE2, hE3]
    have n0 : 0 ≤ ‖D ![gg.1, gg.2]‖ := ContinuousMultilinearMap.opNorm_nonneg _
    calc ‖D ![gg.1, gg.2]‖ * ‖jf Ustar z e₁ Y₁ gg.1‖ * ‖jf Ustar z e₂ Y₂ gg.2‖
        ≤ (M * (Real.exp (-(c * pdist gg.1.1 0)) * Real.exp (-(c * pdist gg.2.1 0)))) *
          (CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.1).1) e₁.1)) * ‖Y₁‖) *
          (CJ * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.2).1) e₂.1)) * ‖Y₂‖) := by
          gcongr
      _ = M * CJ ^ 2 * (‖Y₁‖ * ‖Y₂‖) *
          ((Real.exp (-(c * pdist gg.1.1 0)) * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.1).1) e₁.1))) *
          (Real.exp (-(c * pdist gg.2.1 0)) * Real.exp (-(c₁ * pdist (cellZ b (Lib.Misc.tl (cpt z) gg.2).1) e₂.1)))) := by
          ring
      _ ≤ M * CJ ^ 2 * (‖Y₁‖ * ‖Y₂‖) *
          ((Real.exp (m * b) * Real.exp (-(m * pdist e₁.1 0)) * Real.exp (-(m * pdist gg.1.1 0))) *
          (Real.exp (m * b) * Real.exp (-(m * pdist e₂.1 0)) * Real.exp (-(m * pdist gg.2.1 0)))) := by
          gcongr
      _ = _ := by ring
  have hsum := Summable.mul_of_nonneg hS hS (fun _ => by positivity) (fun _ => by positivity)
  have hsQ := summable_Q_norm hD hc (growsPoly_jf hJ z e₁ Y₁) (growsPoly_jf hJ z e₂ Y₂)
  set K' := M * CJ ^ 2 * Real.exp (2 * m * b) * Real.exp (-(m * ((pdist e₁.1 0 : ℝ) + pdist e₂.1 0))) *
    (‖Y₁‖ * ‖Y₂‖)
  have hs_abs : Summable fun gg : Link ℤ × Link ℤ =>
      |D ![gg.1, gg.2] ![jf Ustar z e₁ Y₁ gg.1, jf Ustar z e₂ Y₂ gg.2]| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun gg => abs_cmm2_le _ _ _) hsQ
  unfold Qp
  calc |∑' gg : Link ℤ × Link ℤ, D ![gg.1, gg.2] ![jf Ustar z e₁ Y₁ gg.1, jf Ustar z e₂ Y₂ gg.2]|
      ≤ ∑' gg : Link ℤ × Link ℤ, |D ![gg.1, gg.2] ![jf Ustar z e₁ Y₁ gg.1, jf Ustar z e₂ Y₂ gg.2]| := by
        have := norm_tsum_le_tsum_norm (f := fun gg : Link ℤ × Link ℤ =>
          D ![gg.1, gg.2] ![jf Ustar z e₁ Y₁ gg.1, jf Ustar z e₂ Y₂ gg.2]) (by simpa only [Real.norm_eq_abs] using hs_abs)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' gg : Link ℤ × Link ℤ, K' * (Real.exp (-(m * pdist gg.1.1 0)) * Real.exp (-(m * pdist gg.2.1 0))) :=
        Summable.tsum_le_tsum (fun gg => (abs_cmm2_le _ _ _).trans (hterm gg)) hs_abs (hsum.mul_left K')
    _ = K' * S ^ 2 := by
        have hn : Summable fun g : Link ℤ => ‖Real.exp (-(m * pdist g.1 0))‖ := by
          simpa only [Real.norm_eq_abs, Real.abs_exp] using hS
        rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hn hn, sq]
    _ = _ := by rw [hm]; ring

/-- The constant of the decay of `𝔣^W`. -/
def KW (c M CJ c₁ : ℝ) (b : ℕ) : ℝ :=
  M * CJ ^ 2 * Real.exp (2 * (min c c₁ / 2) * b) * (∑' g : Link ℤ, Real.exp (-(min c c₁ / 2 * pdist g.1 0))) ^ 2

theorem KW_nonneg (hD : Dec2 D c M) (hJ : JBound Ustar b CJ c₁) : 0 ≤ KW c M CJ c₁ b := by
  have := dec2_M_nonneg hD
  have := hJ.1
  unfold KW; positivity

theorem abs_Bw_le (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (e₁ e₂ : Link ℤ) (Y₁ Y₂ : Lie N) :
    |Bw D Ustar b e₁ e₂ Y₁ Y₂| ≤ Fintype.card (Dir → Fin b) * KW c M CJ c₁ b *
      Real.exp (-(min c c₁ / 2 * ((pdist e₁.1 0 : ℝ) + pdist e₂.1 0))) * (‖Y₁‖ * ‖Y₂‖) := by
  unfold Bw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => abs_Qp_jf_le hD hc hJ z e₁ e₂ Y₁ Y₂).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold KW
  ring_nf
  exact le_rfl

/-- **`‖𝔣^W(e₁,e₂)‖ ≤ C e^{-m(|e₁|+|e₂|)}`**. -/
theorem norm_FwF_le (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (es : Fin 2 → Link ℤ) :
    ‖FwF D Ustar b es‖ ≤ Fintype.card (Dir → Fin b) * KW c M CJ c₁ b *
      Real.exp (-(min c c₁ / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) := by
  have h0 := KW_nonneg hD hJ
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun Ys => ?_
  rw [FwF_apply hD hc hJ, Real.norm_eq_abs, Fin.prod_univ_two]
  exact abs_Bw_le hD hc hJ _ _ _ _

theorem FwF_isSymm (hD : Dec2 D c M) (hc : 0 < c) (hJ : JBound Ustar b CJ c₁) (hS : D.IsSymm) :
    (FwF D Ustar b).IsSymm := by
  intro σ es Ys
  rw [FwF_apply hD hc hJ, FwF_apply hD hc hJ]
  have h2 : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  rcases h2 σ with rfl | rfl
  · rfl
  · simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right, Bw]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact Q_symm hS _ _

theorem norm_cons_le (es : Fin 2 → Link ℤ) (s : Fin (2 + 1)) :
    pdist ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) s).1 0 ≤
      pdist (es 0).1 0 + pdist (es 1).1 0 := by
  refine Fin.cases ?_ (fun i => ?_) s
  · have : pdist (0 : Pt ℤ) 0 = 0 := by simp [pdist, CoordAbs.cabs]
    simp [this]
  · simp only [Fin.cons_succ]
    fin_cases i <;> simp

theorem tupleDiam_cons_le (es : Fin 2 → Link ℤ) :
    tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) ≤
      2 * (pdist (es 0).1 0 + pdist (es 1).1 0) := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  have h1 := norm_cons_le es st.1
  have h2 := norm_cons_le es st.2
  have h3 := YMFlow.Lib.LatticeSym.pdist_triangle
    ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) st.1).1 0
    ((Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) st.2).1
  rw [pdist_zero_left] at h3
  unfold ldist
  omega

/-- **The summability of d.density at degree two** from pointwise decay. -/
theorem summable_density {F : Form N 2} {C m : ℝ} (hm : 0 < m)
    (hF : ∀ es : Fin 2 → Link ℤ, ‖F es‖ ≤ C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) :
    Summable fun es : Fin 2 → Link ℤ =>
      Real.exp (m / 4 * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ)) * ‖F es‖ := by
  have hS := Lib.Series.summable_exp_link (half_pos hm)
  have hP : Summable fun p : Link ℤ × Link ℤ =>
      C * (Real.exp (-(m / 2 * pdist p.1.1 0)) * Real.exp (-(m / 2 * pdist p.2.1 0))) :=
    (Summable.mul_of_nonneg hS hS (fun _ => by positivity) (fun _ => by positivity)).mul_left C
  have hP' := (piFinTwoEquiv fun _ => Link ℤ).summable_iff.2 hP
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le
    (ContinuousMultilinearMap.opNorm_nonneg _)) (fun es => ?_) hP'
  simp only [Function.comp, piFinTwoEquiv_apply]
  have hT : (tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ) : ℝ) ≤
      2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0) := by exact_mod_cast tupleDiam_cons_le es
  have h1 := hF es
  have hC : 0 ≤ C := by
    have := (ContinuousMultilinearMap.opNorm_nonneg _).trans h1
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 this
  calc Real.exp (m / 4 * tupleDiam (Fin.cons ((0 : Pt ℤ), (0 : Dir)) es : Fin (2 + 1) → Link ℤ)) * ‖F es‖
      ≤ Real.exp (m / 4 * (2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) *
          (C * Real.exp (-(m * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0)))) := by
        gcongr
    _ = C * (Real.exp (-(m / 2 * pdist (es 0).1 0)) * Real.exp (-(m / 2 * pdist (es 1).1 0))) := by
        rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]; ring_nf

end YMFlow.M2.Proofs.FixedField.P2
