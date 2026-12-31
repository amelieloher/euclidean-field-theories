module

public import YMFlow.M3.Proofs.Kernels.ExtB
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import YMFlow.Lib.Misc.PE1

/-!
# l.kernels, helper: multiplication of the lattice extension by a coordinate (E3)

`d_b ext_n(σ)(d) = i ext_{n+1}(∂_bσ)(d) + (polynomial of degree n+1 in d)` when the boundary terms at the faces
`k_b = ±π` of the box cancel (`Face`): integrate `∂_b(σ(k)(e^{ik·d} - χ̃T_{n+1}(ik·d)))` over the box, by Fubini with
the coordinate `k_b` inside (`piFinSuccAbove`), on every line with the other coordinates `≠ 0` by the fundamental
theorem of calculus; `χ̃ = 0` on the faces.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The partial derivative `∂_bσ`. -/
def pd (b : Dir) (σ : (Dir → ℝ) → ℂ) (k : Dir → ℝ) : ℂ := fderiv ℝ σ k (Pi.single b 1)

/-- `∂_bχ̃(k) = χ'(4|k|²)·8k_b`. -/
def cchi (χ : ℝ → ℝ) (b : Dir) (k : Dir → ℝ) : ℂ := ((deriv χ (4 * esq k) * (8 * k b) : ℝ) : ℂ)

/-- The line `x ↦ (k_b = x, the other coordinates y)`. -/
def lineB (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) : Dir → ℝ := Fin.insertNth b x y

/-- The boundary terms cancel: `σ(π,y)e^{2πid_b} = σ(-π,y)`. -/
def Face (σ : (Dir → ℝ) → ℂ) (b : Dir) (d : Dir → ℝ) : Prop :=
  ∀ y : Fin 3 → ℝ, σ (lineB b y π) * Complex.exp (2 * π * I * (d b : ℂ)) = σ (lineB b y (-π))

/-- The derivative of the integrand of `ext_{n+1}` in `k_b`. -/
def gIBP (χ : ℝ → ℝ) (n : ℕ) (σ : (Dir → ℝ) → ℂ) (b : Dir) (d k : Dir → ℝ) : ℂ :=
  pd b σ k * bk χ (n + 1) k d + σ k * (I * (d b : ℂ) * bk χ n k d - cchi χ b k * tT (n + 1) k d)

lemma lineB_apply_same (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) : lineB b y x b = x := by
  simp [lineB]

lemma lineB_apply_succAbove (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) (j : Fin 3) :
    lineB b y x (b.succAbove j) = y j := by
  simp [lineB]

lemma lineB_mem_Box (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) :
    lineB b y x ∈ Box ↔ |x| ≤ π ∧ ∀ j, |y j| ≤ π := by
  rw [mem_Box, pi_norm_le_iff_of_nonneg Real.pi_pos.le, Fin.forall_iff_succAbove b]
  simp only [Real.norm_eq_abs, lineB_apply_same, lineB_apply_succAbove]

lemma lineB_ne_zero {b : Dir} {y : Fin 3 → ℝ} (hy : y ≠ 0) (x : ℝ) : lineB b y x ≠ 0 := by
  intro h
  apply hy
  funext j
  have := congrFun h (b.succAbove j)
  rwa [lineB_apply_succAbove] at this

/-- The other coordinates' part of `k·d`. -/
def cK (b : Dir) (y : Fin 3 → ℝ) (d : Dir → ℝ) : ℝ := ∑ j, y j * d (b.succAbove j)

/-- The other coordinates' part of `|k|²`. -/
def cE (y : Fin 3 → ℝ) : ℝ := ∑ j, y j ^ 2

lemma kdot_lineB (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) (d : Dir → ℝ) :
    M3.Extension.kdot (lineB b y x) d = x * d b + cK b y d := by
  unfold M3.Extension.kdot cK
  rw [Fin.sum_univ_succAbove _ b]
  simp only [lineB_apply_same, lineB_apply_succAbove]

lemma esq_lineB (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) : esq (lineB b y x) = x ^ 2 + cE y := by
  unfold esq cE
  rw [Fin.sum_univ_succAbove _ b]
  simp only [lineB_apply_same, lineB_apply_succAbove]

lemma hasDerivAt_lineB (b : Dir) (y : Fin 3 → ℝ) (x : ℝ) :
    HasDerivAt (lineB b y) (Pi.single b 1) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove b i with h | ⟨j, h⟩
  · subst h
    simp only [lineB_apply_same, Pi.single_eq_same]
    exact hasDerivAt_id x
  · subst h
    simp only [lineB_apply_succAbove, Pi.single_apply, Fin.succAbove_ne, if_false]
    exact hasDerivAt_const x _

lemma differentiable_cutoff {χ : ℝ → ℝ} (hχ : IsCutoff χ) : Differentiable ℝ χ :=
  hχ.1.differentiable (by simp)

/-- The derivative of `x ↦ T_m(ik·d)` and of the bracket along the line. -/
lemma hasDerivAt_bk_line {χ : ℝ → ℝ} (hχ : IsCutoff χ) (n : ℕ) (b : Dir) (y : Fin 3 → ℝ) (d : Dir → ℝ)
    (x : ℝ) : HasDerivAt (fun x => bk χ (n + 1) (lineB b y x) d)
      (I * (d b : ℂ) * bk χ n (lineB b y x) d - cchi χ b (lineB b y x) * tT (n + 1) (lineB b y x) d) x := by
  have e : (fun x => bk χ (n + 1) (lineB b y x) d) = fun x =>
      Complex.exp (I * ((x * d b + cK b y d : ℝ) : ℂ)) - (χ (4 * (x ^ 2 + cE y)) : ℂ) *
        Lib.Taylor.texp (n + 1) (I * ((x * d b + cK b y d : ℝ) : ℂ)) := by
    funext x; rw [bk_eq, kdot_lineB, esq_lineB]
  rw [e]
  have ht : HasDerivAt (fun x : ℝ => I * ((x * d b + cK b y d : ℝ) : ℂ)) (I * (d b : ℂ)) x := by
    have h0 : HasDerivAt (fun x : ℝ => x * d b + cK b y d) (d b) x := by
      simpa using ((hasDerivAt_id x).mul_const (d b)).add_const (cK b y d)
    exact h0.ofReal_comp.const_mul I
  have hexp := ht.cexp
  have htexp := (Lib.Taylor.hasDerivAt_texp_succ n (I * ((x * d b + cK b y d : ℝ) : ℂ))).comp x ht
  have hq : HasDerivAt (fun x : ℝ => 4 * (x ^ 2 + cE y)) (4 * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).add_const (cE y)).const_mul 4
    simpa using this
  have hchi : HasDerivAt (fun x : ℝ => ((χ (4 * (x ^ 2 + cE y)) : ℝ) : ℂ))
      ((deriv χ (4 * (x ^ 2 + cE y)) * (4 * (2 * x)) : ℝ) : ℂ) x :=
    (((differentiable_cutoff hχ) _).hasDerivAt.comp x hq).ofReal_comp
  have := hexp.sub (hchi.mul htexp)
  refine this.congr_deriv ?_
  simp only [bk_eq, tT, cchi, kdot_lineB, esq_lineB, lineB_apply_same, Function.comp_apply]
  push_cast
  ring

/-- The derivative of `σ(k)·(bracket)` along a line inside `Om`. -/
lemma hasDerivAt_phi_line {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om)
    (n : ℕ) (b : Dir) (y : Fin 3 → ℝ) (d : Dir → ℝ) (x : ℝ) (hk : lineB b y x ∈ Om) :
    HasDerivAt (fun x => σ (lineB b y x) * bk χ (n + 1) (lineB b y x) d) (gIBP χ n σ b d (lineB b y x)) x := by
  have hσd : HasFDerivAt σ (fderiv ℝ σ (lineB b y x)) (lineB b y x) :=
    ((hσ.differentiableOn (by simp) _ hk).differentiableAt (isOpen_Om.mem_nhds hk)).hasFDerivAt
  have h1 := hσd.comp_hasDerivAt x (hasDerivAt_lineB b y x)
  have := h1.mul (hasDerivAt_bk_line hχ n b y d x)
  refine this.congr_deriv ?_
  simp only [gIBP, pd, Function.comp]

lemma continuous_cchi {χ : ℝ → ℝ} (hχ : IsCutoff χ) (b : Dir) : Continuous (cchi χ b) := by
  have := hχ.1.continuous_deriv (by simp)
  unfold cchi esq; fun_prop

lemma continuousOn_gIBP {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} {b : Dir} (hσ : ContinuousOn σ Om)
    (hpd : ContinuousOn (pd b σ) Om) (n : ℕ) (d : Dir → ℝ) : ContinuousOn (gIBP χ n σ b d) Om := by
  unfold gIBP
  exact (hpd.mul (continuous_bk hχ.1.continuous _ d).continuousOn).add (hσ.mul
    ((continuous_const.mul (continuous_bk hχ.1.continuous _ d)).sub
      ((continuous_cchi hχ b).mul (continuous_tT _ d))).continuousOn)

lemma chi_face {χ : ℝ → ℝ} (hχ : IsCutoff χ) (b : Dir) (y : Fin 3 → ℝ) {x : ℝ} (hx : |x| = π) :
    χ (4 * esq (lineB b y x)) = 0 := by
  refine hχ.2.2.2 _ ?_
  rw [esq_lineB]
  have h1 : x ^ 2 = π ^ 2 := by rw [← sq_abs, hx]
  have h2 : 0 ≤ cE y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- **The line integral of the derivative vanishes** (fundamental theorem of calculus and `Face`). -/
lemma line_integral_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om)
    {b : Dir} (hpd : ContinuousOn (pd b σ) Om) (n : ℕ) {d : Dir → ℝ} (hface : Face σ b d)
    {y : Fin 3 → ℝ} (hy : y ≠ 0) (hyB : ∀ j, |y j| ≤ π) :
    ∫ x in (-π)..π, gIBP χ n σ b d (lineB b y x) = 0 := by
  have hmem : ∀ x ∈ uIcc (-π) π, lineB b y x ∈ Om := fun x hx => by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact mem_Om_of_Box ((lineB_mem_Box b y x).2 ⟨abs_le.2 hx, hyB⟩) (lineB_ne_zero hy x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => σ (lineB b y x) *
    bk χ (n + 1) (lineB b y x) d) (fun x hx => hasDerivAt_phi_line hχ hσ n b y d x (hmem x hx))]
  · simp only [bk_eq, chi_face hχ b y (abs_neg π ▸ abs_of_pos Real.pi_pos),
      chi_face hχ b y (abs_of_pos Real.pi_pos), Complex.ofReal_zero, zero_mul, sub_zero, kdot_lineB]
    rw [← hface y, mul_assoc, ← Complex.exp_add, sub_eq_zero]
    congr 2
    push_cast; ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_gIBP hχ hσ.continuousOn hpd n d).comp
      (continuous_pi fun i => ?_).continuousOn hmem
    rcases Fin.eq_self_or_eq_succAbove b i with h | ⟨j, h⟩
    · subst h; simp only [lineB_apply_same]; exact continuous_id
    · subst h; simp only [lineB_apply_succAbove]; exact continuous_const

/-- **The integral of the derivative over the box vanishes.** -/
lemma integral_gIBP_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om)
    {b : Dir} (hpd : ContinuousOn (pd b σ) Om) (n : ℕ) {d : Dir → ℝ} (hface : Face σ b d)
    (hint : IntegrableOn (gIBP χ n σ b d) Box) : ∫ k in Box, gIBP χ n σ b d k = 0 := by
  set H := Box.indicator (gIBP χ n σ b d)
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Dir => ℝ) b
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Dir => ℝ) b
  rw [← integral_indicator measurableSet_Box, ← hmp.symm.integral_comp' H]
  have hHi : Integrable (fun p => H (e.symm p)) (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (hint.integrable_indicator measurableSet_Box)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hHi]
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ y : Fin 3 → ℝ, y ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0] with y hy
  show ∫ x, H (lineB b y x) = 0
  by_cases hyB : ∀ j, |y j| ≤ π
  · have e1 : (fun x => H (lineB b y x)) = (Icc (-π) π).indicator fun x => gIBP χ n σ b d (lineB b y x) := by
      funext x
      simp only [H, Set.indicator, lineB_mem_Box, mem_Icc, ← abs_le]
      by_cases hx : |x| ≤ π
      · simp [hx, hyB]
      · simp [hx]
    rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact line_integral_zero hχ hσ hpd n hface hy hyB
  · have e1 : (fun x => H (lineB b y x)) = fun _ => 0 := by
      funext x
      simp only [H, Set.indicator, lineB_mem_Box]
      rw [if_neg (fun h => hyB h.2)]
    rw [e1, integral_zero]

lemma cchi_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) (b : Dir) {k : Dir → ℝ} (hk : k ≠ 0) (hk1 : ‖k‖ < 1 / 4) :
    cchi χ b k = 0 := by
  have h1 := Lib.Misc.esq_pos hk
  have h2 := Lib.Poly.esq_le k
  have h3 : 0 ≤ ‖k‖ := norm_nonneg _
  rw [cchi, Lib.Misc.deriv_cutoff_eq_zero hχ (by linarith) (by nlinarith)]
  simp

/-- Integrability of `σh` for `h` continuous, vanishing near `0`. -/
lemma integrableOn_mul_vanish {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om) {h : (Dir → ℝ) → ℂ}
    (hh : Continuous h) (h0 : ∀ k, k ≠ 0 → ‖k‖ < 1 / 4 → h k = 0) : IntegrableOn (fun k => σ k * h k) Box := by
  have hcpt : IsCompact (Box ∩ {k | 1 / 4 ≤ ‖k‖}) :=
    (isCompact_closedBall 0 π).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : Box ∩ {k | 1 / 4 ≤ ‖k‖} ⊆ Om := fun k hk => by
    refine mem_Om_of_Box hk.1 ?_
    intro h; have := hk.2; simp only [h, Set.mem_setOf_eq, norm_zero] at this; norm_num at this
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn ((hσ.mono hsub).mul hh.continuousOn)
  refine integrableOn_of_bound ((continuousOn_Box_diff hσ).mul hh.continuousOn) (s := 0) (K := max M 0)
    (by norm_num) fun k hkB hk0 => ?_
  rw [Real.rpow_zero]
  rcases lt_or_ge ‖k‖ (1 / 4) with hk | hk
  · rw [h0 k hk0 hk, mul_zero, norm_zero]; have := le_max_right M 0; linarith
  · have := hM k ⟨hkB, hk⟩
    rw [Pi.mul_apply] at this
    have := le_max_left M 0
    have := le_max_right M 0
    nlinarith

lemma integrableOn_cchi {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om)
    (b : Dir) (m : ℕ) (d : Dir → ℝ) : IntegrableOn (fun k => σ k * (cchi χ b k * tT m k d)) Box :=
  integrableOn_mul_vanish hσ ((continuous_cchi hχ b).mul (continuous_tT m d))
    fun k hk hk1 => by rw [cchi_eq_zero hχ b hk hk1, zero_mul]

/-- **(E3)**: `d_b ext_n(σ)(d) = i ext_{n+1}(∂_bσ)(d) + P(d)`, `P` a polynomial of degree `n+1`, when the boundary
terms cancel. -/
theorem coord_ext {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om) {a : ℤ}
    (ha : SymBd a σ) {b : Dir} (hpa : SymBd (a - 1) (pd b σ)) {n : ℕ} (han : 0 < a + n + 4) :
    IsPolyD (n + 1) (fun d => -I * ∫ k in Box, σ k * (cchi χ b k * tT (n + 1) k d)) ∧
    ∀ d, Face σ b d → (d b : ℂ) * ext χ n σ d =
      I * ext χ (n + 1) (pd b σ) d + -I * ∫ k in Box, σ k * (cchi χ b k * tT (n + 1) k d) := by
  refine ⟨(isPolyD_integral (fun k => ?_) (integrableOn_cchi hχ ha.1 b (n + 1))).const_mul _, fun d hface => ?_⟩
  · have := (isPolyD_texp k (n + 1)).const_mul (σ k * cchi χ b k)
    simpa [tT, mul_assoc] using this
  have h1 := integrableOn_ext hχ hpa (show 0 < a - 1 + ((n + 1 : ℕ) : ℤ) + 4 by push_cast; omega) d
  have h2 := (integrableOn_ext hχ ha han d).const_mul (I * (d b : ℂ))
  have h3 := integrableOn_cchi hχ ha.1 b (n + 1) d
  have hint : IntegrableOn (gIBP χ n σ b d) Box := by
    refine ((h1.add h2).sub h3).congr_fun (fun k _ => ?_) measurableSet_Box
    simp only [gIBP, Pi.add_apply, Pi.sub_apply]; ring
  have h0 := integral_gIBP_zero hχ hσ hpa.1 n hface hint
  have h12 : IntegrableOn (fun x => pd b σ x * bk χ (n + 1) x d + I * (d b : ℂ) * (σ x * bk χ n x d)) Box :=
    h1.add h2
  have e : ∫ k in Box, gIBP χ n σ b d k = ext χ (n + 1) (pd b σ) d + I * (d b : ℂ) * ext χ n σ d -
      ∫ k in Box, σ k * (cchi χ b k * tT (n + 1) k d) := by
    rw [setIntegral_congr_fun measurableSet_Box (fun k _ => (show gIBP χ n σ b d k =
      (pd b σ k * bk χ (n + 1) k d + I * (d b : ℂ) * (σ k * bk χ n k d)) -
        σ k * (cchi χ b k * tT (n + 1) k d) by simp only [gIBP]; ring)),
      integral_sub h12 h3, integral_add h1 h2, integral_const_mul]
    rfl
  rw [e] at h0
  linear_combination (-I) * h0 + ((d b : ℂ) * ext χ n σ d) * Complex.I_mul_I

end YMFlow.M3.Proofs.Kernels
