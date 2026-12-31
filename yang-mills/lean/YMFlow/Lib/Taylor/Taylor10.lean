module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor09

/-!
# YMFlow.Lib.Taylor.Taylor10

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Stability.ClassBasic`
- `YMFlow.M1.Proofs.Taylor.QSmooth`
- `YMFlow.M2.Proofs.LaplaceRadius.Basic`
- `YMFlow.M1.Proofs.Byparts.Cont`
- `YMFlow.M1.Proofs.CondLaw.Path`
- `YMFlow.M1.Proofs.DerivNorm.Row`
- `YMFlow.M1.Proofs.Fluctuation.Base`
- `YMFlow.M1.Proofs.Fluctuation.MatT`
- `YMFlow.M1.Proofs.Interpolation.Core`
- `YMFlow.M1.Proofs.Interpolation.Tree`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow Matrix
open scoped ENNReal

theorem cls_quad_nonneg {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η)
    (A : Link ℤ →₀ ℝ) : 0 ≤ K.quad A := by
  have := (h.quad_bounds A).1
  have h0 : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
  nlinarith

theorem cls_vanishesOnGrad {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η) :
    K.VanishesOnGrad := by
  intro φ e
  have hg : K.quad (gradFin φ) = 0 := by
    have h1 := (h.quad_bounds (gradFin φ)).2
    rw [curlSq_gradFin, mul_zero] at h1
    exact le_antisymm h1 (cls_quad_nonneg h hη _)
  have := row_zero_of_quad_zero K h.isSymm (cls_quad_nonneg h hη) (gradFin φ) hg e
  rw [tsum_eq_sum (s := (gradFin φ).support)]
  · exact this
  · intro e' he'
    simp [Finsupp.notMem_support_iff.1 he']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ}

/-- The links of the ball on which `q_i` depends. -/
abbrev XB (K : Construction N ε) : Finset (Link ℤ) := ballLinks (K.R₀ * K.b)

/-- The coordinates `c : XB → 𝔰𝔲(N)`. -/
abbrev Cc (K : Construction N ε) : Type := ↥(XB K) → Lie N

/-- `q̂_i(c)`: the entries of `q_i(exp(c))`. -/
def qhat (K : Construction N ε) (i : Dir) (c : Cc K) : Fin N → Fin N → ℂ :=
  chartSU (K.q i) (XB K) 1 c

theorem extendZero_mem {X : Finset (Link ℤ)} {M : Type} [Zero M] (a : X → M) {g : Link ℤ}
    (hg : g ∈ X) : extendZero X a g = a ⟨g, hg⟩ := by
  simp [extendZero, hg]

theorem mem_ballLinks_of_ldist {ρ : ℕ} {f : Link ℤ} {i : Dir} (h : ldist f ((0 : Pt ℤ), i) ≤ ρ) :
    f ∈ ballLinks ρ := by
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true]
  intro k
  have h1 : CoordAbs.cabs (f.1 k - (0 : Pt ℤ) k) ≤ ρ :=
    (Finset.le_sup (f := fun i => CoordAbs.cabs (f.1 i - (0 : Pt ℤ) i)) (Finset.mem_univ k)).trans h
  have h2 : (f.1 k - (0 : Pt ℤ) k).natAbs ≤ ρ := h1
  simp only [Pi.zero_apply, sub_zero] at h2
  omega

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative along a line. -/
theorem line_deriv2 {F : E → ℝ} {A : E} (hF : ContDiffAt ℝ 2 F A) (D : E) :
    ContDiffAt ℝ 2 (fun t : ℝ => F (A + t • D)) 0 ∧
      iteratedDeriv 2 (fun t : ℝ => F (A + t • D)) 0 = iteratedFDeriv ℝ 2 F A ![D, D] := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) D with hLdef
  have hL : ∀ t : ℝ, L t = t • D := fun t => rfl
  have hL0 : L 0 = 0 := by rw [hL, zero_smul]
  have hG : ContDiffAt ℝ (2 : ℕ) (fun h : E => F (A + h)) (L 0) := by
    rw [hL0]
    have h1 : ContDiffAt ℝ 2 (fun h : E => A + h) 0 := (contDiff_const.add contDiff_id).contDiffAt
    have hF' : ContDiffAt ℝ 2 F ((fun h : E => A + h) 0) := by simpa using hF
    exact hF'.comp 0 h1
  have hfun : (fun t : ℝ => F (A + t • D)) = (fun h : E => F (A + h)) ∘ L := by
    funext t; simp only [Function.comp_apply, hL]
  rw [hfun]
  refine ⟨hG.comp 0 L.contDiff.contDiffAt, ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_clm_at L hG le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0, iteratedFDeriv_comp_add_left,
    add_zero]
  congr 1
  funext i
  rw [hL, one_smul]
  fin_cases i <;> rfl

/-- `f` is `C²` at `t` gives the derivative of `deriv f` at `t`. -/
theorem hasDerivAt_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) t := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (deriv f) t := by
    have : deriv f = fun x => fderiv ℝ f x 1 := rfl
    rw [this]
    exact (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h2.hasDerivAt

theorem monotoneOn_Icc_of_hasDerivAt {g g' : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' t) : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(h t (interior_subset ht)).deriv]
  exact h0 t (interior_subset ht)

/-- Taylor's lower bound. -/
theorem taylor_lower {f : ℝ → ℝ} {m : ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f t)
    (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m ≤ iteratedDeriv 2 f t) : f 0 + deriv f 0 + m / 2 ≤ f 1 := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hf t ht).differentiableAt (by norm_num)).hasDerivAt
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := fun t ht =>
    hasDerivAt_deriv_of_contDiffAt (hf t ht)
  have hu : MonotoneOn (fun t => deriv f t - m * t) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_Icc_of_hasDerivAt (g' := fun t => iteratedDeriv 2 f t - m) (fun t ht => ?_)
      (fun t ht => by linarith [hm t ht])
    exact ((h2 t ht).sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by ring)
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hv : MonotoneOn (fun t => f t - t * deriv f 0 - m * t ^ 2 / 2) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_Icc_of_hasDerivAt (g' := fun t => deriv f t - deriv f 0 - m * t)
      (fun t ht => ?_) (fun t ht => ?_)
    · have e := ((h1 t ht).sub ((hasDerivAt_id' t).mul_const (deriv f 0))).sub
        (((hasDerivAt_pow 2 t).const_mul m).div_const 2)
      refine e.congr_deriv ?_
      push_cast
      ring
    · have := hu h01 ht ht.1
      simp only [mul_zero, sub_zero] at this
      linarith
  have := hv h01 (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_mul, sub_zero, one_mul, one_pow, mul_one] at this
  norm_num at this
  linarith

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R] [Fintype R] [CoordAbs R]

omit [CommRing R] [CoordAbs R] in
theorem continuous_of_isCk (hN : 0 < N) {c₁ : ℝ} (hc : LogRadius N c₁) {k : WithTop ℕ∞}
    {G : Field R (SU N) → ℝ} (hG : IsCk k G Finset.univ) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun U => ?_
  set a : Field R (SU N) → (↥(Finset.univ : Finset (Link R)) → Lie N) :=
    fun V f => logSU (V f.1 * (U f.1)⁻¹) with ha_def
  have h1 : ContinuousAt (logSU : SU N → Lie N) 1 :=
    (YMFlow.Lib.SUChart.continuousOn_logSU hc).continuousAt ((isOpen_lt YMFlow.Lib.Misc.continuous_absSU continuous_const).mem_nhds
      (by simp [YMFlow.Lib.SUChart.absSU_one' hN, hc.1]))
  have hm : ∀ f : Link R, Continuous fun V : Field R (SU N) => V f * (U f)⁻¹ := fun f =>
    (continuous_apply f).mul continuous_const
  have ha : ContinuousAt a U := by
    refine continuousAt_pi.2 fun f => ?_
    have h1' : ContinuousAt (logSU : SU N → Lie N) (U f.1 * (U f.1)⁻¹) := by
      rw [mul_inv_cancel]; exact h1
    exact ContinuousAt.comp (g := logSU) (f := fun V : Field R (SU N) => V f.1 * (U f.1)⁻¹) h1'
      (hm f.1).continuousAt
  have ha0 : a U = 0 := by
    funext f; simp [a, YMFlow.Lib.SUChart.logSU_one_of hc]
  have hch : ContinuousAt (chart G Finset.univ U) (a U) := by
    rw [ha0]; exact (hG U).continuousAt
  have hev : ∀ᶠ V in nhds U, ∀ f : Link R, absSU (V f * (U f)⁻¹) < c₁ := by
    refine Filter.eventually_all.2 fun f => ?_
    have hcont : ContinuousAt (fun V : Field R (SU N) => absSU (V f * (U f)⁻¹)) U :=
      (YMFlow.Lib.Misc.continuous_absSU.comp (hm f)).continuousAt
    refine hcont.eventually (gt_mem_nhds ?_)
    simp [YMFlow.Lib.SUChart.absSU_one' hN, hc.1]
  refine (hch.comp ha).congr ?_
  filter_upwards [hev] with V hV
  simp only [Function.comp, chart, a]
  congr 1
  funext f
  simp only [expMul, extendZero, Finset.mem_univ, dif_pos]
  rw [(hc.2.2.1 _ (hV f)).2.1, inv_mul_cancel_right]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem coarse_add_cellOff (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) :
    coarsePt h (cellBase b x : Pt (Torus Lc)) + (fun k => ((cellOff b x k : ℤ) : Torus Lf)) = x := by
  have hb := YMFlow.Lib.Misc.b_pos h
  funext α
  have hlt : (x α).val < (Lf : ℕ) := ZMod.val_lt _
  have h1 : ((cellBase b x : Pt (Torus Lc)) α).val = (x α).val / b := by
    simp only [cellBase]
    refine ZMod.val_natCast_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]
    exact lt_of_lt_of_eq hlt h
  simp only [Pi.add_apply, coarsePt, h1, cellOff, Int.cast_natCast]
  have := Nat.div_add_mod (x α).val b
  conv_rhs => rw [← ZMod.natCast_zmod_val (x α), ← this]
  push_cast
  ring

/-- The path product to a point of the cell. -/
def ptree (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (x : Pt (Torus Lf)) : SU N :=
  pathProd U (coarsePt h (cellBase b x : Pt (Torus Lc))) (cellOff b x)

theorem ptree_step (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (x : Pt (Torus Lf))
    (i : Dir) (hx : inTreeT b (x, i)) :
    ptree (Lc := Lc) h U (x + (unit i : Pt (Torus Lf))) = ptree (Lc := Lc) h U x * U (x, i) := by
  rw [inTreeT_iff] at hx
  obtain ⟨h1, h2⟩ := hx
  have hz : ∀ l : Dir, i < l → cellOff b x l = 0 := fun l hl => by
    simp [cellOff, h2 l hl]
  have hl := loopHol_tree U (coarsePt h (cellBase b x : Pt (Torus Lc))) (cellOff b x) i hz
  unfold loopHol at hl
  rw [coarse_add_cellOff h x, mul_inv_eq_one] at hl
  unfold ptree
  rw [cellBase_add_unit h x i h1, cellOff_add_unit h x i h1]
  exact hl.symm

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ENNReal NNReal
variable {N : ℕ}

theorem pdist_add_right (x y z : Pt ℤ) : pdist (x + z) (y + z) = pdist x y := by
  simp [pdist]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow

/-- The points of the cell of the origin. -/
def InCell (b : ℕ) (r : Pt ℤ) : Prop := ∀ l, 0 ≤ r l ∧ r l < b

theorem pathL_coord {b : ℕ} {r : Pt ℤ} (hr : InCell b r) (α : Dir) (t : ℕ)
    (ht : t < (r α).toNat) : InCell b (pathL r α t).1 := by
  intro l
  have ht' : (t : ℤ) + 1 ≤ r α := by
    have := Int.toNat_of_nonneg (hr α).1
    omega
  simp only [pathL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sPt, unit, Pi.single_apply]
  by_cases hl : l = α
  · subst hl
    simp only [lt_irrefl, if_false, if_true, mul_one, zero_add]
    have := (hr l).2
    omega
  · simp only [hl, if_false, mul_zero, add_zero]
    split_ifs
    · exact hr l
    · exact ⟨le_refl 0, by have := (hr l).2; have := (hr l).1; omega⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Matrix
open scoped ComplexOrder

theorem hvec_add_int (k : Dir → ℝ) (n : Pt ℤ) :
    hvec (k + fun α => 2 * Real.pi * (n α : ℝ)) = hvec k := by
  funext i
  simp only [hvec, Pi.add_apply]
  congr 1
  have : Complex.I * (((k i + 2 * Real.pi * (n i : ℝ)) : ℝ) : ℂ) =
      Complex.I * (k i : ℂ) + (n i : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem piK_add_int (k : Dir → ℝ) (n : Pt ℤ) :
    piK (k + fun α => 2 * Real.pi * (n α : ℝ)) = piK k := by
  rw [piK, piK, hvec_add_int]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.PB

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : W → ℝ} {C : ℝ} {q : ℕ}

omit [NormedSpace ℝ W] in
theorem apply {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ψ : W → G →L[ℝ] V} (hΨ : PB Ψ C q) (v : G) :
    PB (fun w => Ψ w v) (C * ‖v‖) q := fun w =>
  ((Ψ w).le_opNorm v).trans (by
    calc ‖Ψ w‖ * ‖v‖ ≤ (C * (1 + ‖w‖) ^ q) * ‖v‖ := by gcongr; exact hΨ w
      _ = C * ‖v‖ * (1 + ‖w‖) ^ q := by ring)

end YMFlow.Lib.Taylor.PB

namespace YMFlow.Lib.Taylor

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval
variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {h : W → ℝ} {C : ℝ} {q : ℕ}

theorem integrable_Tx (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] (hh : ContDiff ℝ 2 h)
    (h1 : PB (fderiv ℝ h) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ} (h0θ : 0 ≤ θ)
    (h1θ : θ ≤ 1) : Integrable (fun x => fderiv ℝ h (XX A J T θ x) (T x)) μ := by
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  refine integrable_of_poly μ ?_ (C * (1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q * ‖T‖) (q + 1) fun x => ?_
  · exact ((hcd.comp (continuous_XX_x A J T θ)).clm_apply T.continuous).aestronglyMeasurable
  · have h2 := PB_XX h1 h0θ h1θ (le_refl (‖A‖ + ‖J‖ + ‖T‖)) x
    have h3 : ‖T x‖ ≤ ‖T‖ * (1 + ‖x‖) := by
      have := T.le_opNorm x
      nlinarith [norm_nonneg T, norm_nonneg x]
    calc ‖fderiv ℝ h (XX A J T θ x) (T x)‖
        ≤ ‖fderiv ℝ h (XX A J T θ x)‖ * ‖T x‖ := (fderiv ℝ h _).le_opNorm _
      _ ≤ (C * ((1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q * (1 + ‖x‖) ^ q)) * (‖T‖ * (1 + ‖x‖)) :=
          mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
      _ = C * (1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q * ‖T‖ * (1 + ‖x‖) ^ (q + 1) := by ring

omit [Fintype ι] in
theorem XX_one (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (x : EuclideanSpace ℝ ι) :
    XX A J T 1 x = A := by simp [XX]

omit [Fintype ι] in
theorem XX_zero (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (x : EuclideanSpace ℝ ι) :
    XX A J T 0 x = J + T x := by simp [XX]

/-- The derivative formula on `(0,1)`. -/
theorem deriv_phi_eq [DecidableEq ι] (hIbp : YMFlow.Facts.Gauss.IbpStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hh : ContDiff ℝ 2 h) (h0 : PB h C q) (h1 : PB (fderiv ℝ h) C q)
    (h2 : PB (fderiv ℝ (fderiv ℝ h)) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun θ => ∫ x, h (XX A J T θ x) ∂(multivariateGaussian 0 S))
      ((∫ x, fderiv ℝ h (XX A J T θ x) (A - J) ∂(multivariateGaussian 0 S)) - θ * ∑ i, ∑ j,
        S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x) (T (EuclideanSpace.single j 1))
          (T (EuclideanSpace.single i 1)) ∂(multivariateGaussian 0 S)) θ := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hd := hasDerivAt_phi μ hh h0 h1 A J T hθ
  refine hd.congr_deriv ?_
  have hlt : θ ^ 2 < 1 := by nlinarith [hθ.1, hθ.2]
  have hs : Real.sqrt (1 - θ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hI1 := integrable_PB μ (Ψ := fun w => fderiv ℝ h w (A - J))
    (hcd.clm_apply continuous_const) (h1.apply (A - J)) A J T hθ.1.le hθ.2.le
  have hI2 := integrable_Tx μ hh h1 A J T hθ.1.le hθ.2.le
  have e1 : ∀ x, fderiv ℝ h (XX A J T θ x) (A - J - (θ / Real.sqrt (1 - θ ^ 2)) • T x) =
      fderiv ℝ h (XX A J T θ x) (A - J) -
        (θ / Real.sqrt (1 - θ ^ 2)) * fderiv ℝ h (XX A J T θ x) (T x) := by
    intro x; simp [map_sub, map_smul]
  simp_rw [e1]
  rw [integral_sub hI1 (hI2.const_mul _), integral_const_mul,
    ibp_step hIbp hS hh h1 h2 A J T hθ.1.le hθ.2.le]
  congr 1
  field_simp
  rfl

theorem continuousOn_second [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    (hh : ContDiff ℝ 2 h) (h2 : PB (fderiv ℝ (fderiv ℝ h)) C q) (A J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (u v : W) :
    ContinuousOn (fun θ : ℝ => ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x) u v ∂μ) (Icc 0 1) := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ h)) :=
    (hh.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact continuousOn_gint μ (Ψ := fun w => fderiv ℝ (fderiv ℝ h) w u v)
    ((hc.clm_apply continuous_const).clm_apply continuous_const) ((h2.apply u).apply v) A J T

/-- The interpolation formula for `h` (note:1597, after the Gaussian integration by parts). -/
theorem interp_core [DecidableEq ι] (hIbp : YMFlow.Facts.Gauss.IbpStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hh : ContDiff ℝ 2 h) (h0 : PB h C q) (h1 : PB (fderiv ℝ h) C q)
    (h2 : PB (fderiv ℝ (fderiv ℝ h)) C q) (A J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    h A - ∫ x, h (J + T x) ∂(multivariateGaussian 0 S) =
      ∫ θ in (0 : ℝ)..1, ((∫ x, fderiv ℝ h (XX A J T θ x) (A - J) ∂(multivariateGaussian 0 S)) -
        θ * ∑ i, ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
          (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1))
            ∂(multivariateGaussian 0 S)) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hμ
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by norm_num)
  have hgc : ContinuousOn (fun θ : ℝ => (∫ x, fderiv ℝ h (XX A J T θ x) (A - J) ∂μ) -
      θ * ∑ i, ∑ j, S i j * ∫ x, fderiv ℝ (fderiv ℝ h) (XX A J T θ x)
        (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) ∂μ) (Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.mul ?_)
    · exact continuousOn_gint μ (Ψ := fun w => fderiv ℝ h w (A - J))
        (hcd.clm_apply continuous_const) (h1.apply (A - J)) A J T
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact continuousOn_const.mul (continuousOn_second μ hh h2 A J T _ _)
  have hφc : ContinuousOn (fun θ : ℝ => ∫ x, h (XX A J T θ x) ∂μ) (Icc 0 1) :=
    continuousOn_gint μ hh.continuous h0 A J T
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφc
    (fun θ hθ => deriv_phi_eq hIbp hS hh h0 h1 h2 A J T hθ)
    (hgc.intervalIntegrable_of_Icc zero_le_one)
  rw [this]
  simp only [XX_one, XX_zero, integral_const, probReal_univ, one_smul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {ε : ℝ} {b : ℕ} {L : ℕ+}

/-- `zeroTree` as a continuous linear map. -/
def ztCLM (N : ℕ) (b : ℕ) (L : ℕ+) :
    Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  ContinuousLinearMap.pi fun e => if inTreeT b e then 0 else ContinuousLinearMap.proj e

theorem ztCLM_apply (A : Field (Torus L) (Lie N)) : ztCLM N b L A = zeroTree b A := by
  funext e
  by_cases h : inTreeT b e <;> simp [ztCLM, zeroTree, h]

theorem zeroTree_apply_of_free (A : Field (Torus L) (Lie N)) {e : Link (Torus L)}
    (he : ¬ inTreeT b e) : zeroTree b A e = A e := by simp [zeroTree, he]

theorem norm_zeroTree_le (A : Field (Torus L) (Lie N)) : ‖zeroTree b A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => ?_
  by_cases h : inTreeT b e
  · rw [YMFlow.Lib.Graphs.zeroTree_apply_of_tree A h, norm_zero]; exact norm_nonneg _
  · rw [zeroTree_apply_of_free A h]; exact norm_le_pi_norm A e

end YMFlow.Lib.Taylor
