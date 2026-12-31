module

public import Phi44.Proofs.P1.DynExist.PairBound
public import Phi44.Proofs.P1.DynExist.Boundary
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The pathwise bound is small for large tori

If the initial fields converge in the sense `𝔼|ψ_M(y) − ψ_{M'}(y)|² → 0` for every `y`, the masses converge and the sides tend to
infinity, then `𝔼 Rpath² → 0` as `(M, M') → ∞`: dominated convergence for the initial difference (weights `expTail`), and the
tails of the weights for the sites near the boundary.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]

/-- The boundary sum is bounded by a tail of the weights. -/
theorem sum_w_bdry_le (L : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : Site) :
    ∑ y ∈ torusBox L, expTail T (siteDistOne x y) * bdry (torusBox L) y ≤
      8 * ∑' y : Site, (if L / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y then expTail T (siteDistOne x y) else 0) := by
  have hs : Summable fun y : Site =>
      (if L / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y then expTail T (siteDistOne x y) else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact expTail_nonneg hT _; exact le_rfl])
      (fun y => by split_ifs <;> [exact le_rfl; exact expTail_nonneg hT _]) (summable_expTail_site hT x)
  set f : Site → ℝ := fun y =>
    if L / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y then expTail T (siteDistOne x y) else 0 with hf
  have hf0 : ∀ y, 0 ≤ f y := fun y => by simp only [hf]; split_ifs <;> [exact expTail_nonneg hT _; exact le_rfl]
  calc ∑ y ∈ torusBox L, expTail T (siteDistOne x y) * bdry (torusBox L) y
      ≤ ∑ y ∈ torusBox L, 8 * f y := by
        refine Finset.sum_le_sum fun y hy => ?_
        by_cases hb : bdry (torusBox L) y = 0
        · rw [hb, mul_zero]; exact mul_nonneg (by norm_num) (hf0 y)
        · have hd := le_siteDistOne_of_bdry_ne_zero L (x := x) hb hy
          simp only [hf, hd, ite_true]
          calc expTail T (siteDistOne x y) * bdry (torusBox L) y
              ≤ expTail T (siteDistOne x y) * 8 :=
                mul_le_mul_of_nonneg_left (bdry_le _ _) (expTail_nonneg hT _)
            _ = 8 * expTail T (siteDistOne x y) := mul_comm _ _
    _ = 8 * ∑ y ∈ torusBox L, f y := by rw [Finset.mul_sum]
    _ ≤ 8 * ∑' y, f y := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun y _ => hf0 y) (by norm_num)

omit [∀ M, NeZero (L M)] in
theorem tendsto_boundary_tail (hL : Tendsto L atTop atTop) {T : ℝ} (hT : 0 ≤ T) (x : Site) :
    Tendsto (fun M => ∑' y : Site,
      if L M / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y then expTail T (siteDistOne x y) else 0)
      atTop (𝓝 0) := by
  refine (tendsto_expTail_tail hT x).comp ?_
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hL.eventually_ge_atTop (2 * (b + 1 + siteDistOne x 0))] with M hM
  omega

variable {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

theorem TorusSys.lintegral_diff_sq_le (h : TorusSys P ξ lam g φT C) (M M' : ℕ) (y : Site) :
    ∫⁻ ω, ENNReal.ofReal ((ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * C) := by
  have h1 : ∀ ω, ENNReal.ofReal ((ext (L M) (φT M) 0 ω y - ext (L M') (φT M') 0 ω y) ^ 2) ≤
      ENNReal.ofReal (2 * ext (L M) (φT M) 0 ω y ^ 2 + 2 * ext (L M') (φT M') 0 ω y ^ 2) := fun ω =>
    ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (ext (L M) (φT M) 0 ω y + ext (L M') (φT M') 0 ω y)])
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_ofReal_add (fun ω => by positivity) (fun ω => by positivity)
    (((h.aemeasurable_ext M le_rfl y).pow_const 2).const_mul 2),
    lintegral_ofReal_const_mul (by norm_num), lintegral_ofReal_const_mul (by norm_num)]
  calc ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (ext (L M) (φT M) 0 ω y ^ 2) ∂P +
        ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (ext (L M') (φT M') 0 ω y ^ 2) ∂P
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal C + ENNReal.ofReal 2 * ENNReal.ofReal C :=
        add_le_add (mul_le_mul' le_rfl (h.moment_ext M le_rfl y)) (mul_le_mul' le_rfl (h.moment_ext M' le_rfl y))
    _ = ENNReal.ofReal (4 * C) := by
        have hC := h.C_nonneg
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

omit [∀ M, NeZero (L M)] in
theorem ofReal_term {w e q T2 : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (hT2 : 0 ≤ T2) (hq : 0 ≤ q) :
    ENNReal.ofReal w * (2 * ENNReal.ofReal e + 2 * (ENNReal.ofReal T2 * ENNReal.ofReal q)) =
      ENNReal.ofReal (w * (2 * e + 2 * (T2 * q))) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [← ENNReal.ofReal_mul hT2, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hw]

theorem tendsto_fst_atTop : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact tendsto_fst

theorem tendsto_snd_atTop : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact tendsto_snd

/-- **Smallness of the pathwise bound** (proof of Lemma 13.1, line 4469). -/
theorem TorusSys.small (h : TorusSys P ξ lam g φT C) {c : ℝ} (hlam : Tendsto lam atTop (𝓝 c))
    (hL : Tendsto L atTop atTop)
    (hini : ∀ y : Site, Tendsto (fun p : ℕ × ℕ => ∫⁻ ω, ENNReal.ofReal
      ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ∂P) atTop (𝓝 0))
    (x : Site) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Rpath φT lam p.1 p.2 x T ω ^ 2) ∂P ≤ ENNReal.ofReal ε := by
  have hC := h.C_nonneg
  set w : Site → ℝ := fun y => expTail T (siteDistOne x y) with hwdef
  have hw0 : ∀ y, 0 ≤ w y := fun y => expTail_nonneg hT _
  have hws : Summable w := summable_expTail_site hT x
  set W : ℝ := ∑' y, w y with hW
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  set e : ℕ × ℕ → Site → ℝ := fun p y => (∫⁻ ω, ENNReal.ofReal
    ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ∂P).toReal with hedef
  have he0 : ∀ p y, 0 ≤ e p y := fun p y => ENNReal.toReal_nonneg
  have he4 : ∀ p y, e p y ≤ 4 * C := fun p y =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (h.lintegral_diff_sq_le p.1 p.2 y)
  have hEa : ∀ p y, ∫⁻ ω, ENNReal.ofReal
      ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ∂P = ENNReal.ofReal (e p y) := fun p y =>
    (ENNReal.ofReal_toReal ((h.lintegral_diff_sq_le p.1 p.2 y).trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hUs : ∀ p, Summable fun y => w y * e p y := fun p =>
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hw0 y) (he0 p y))
      (fun y => mul_le_mul_of_nonneg_left (he4 p y) (hw0 y)) (hws.mul_right (4 * C))
  set U : ℕ × ℕ → ℝ := fun p => ∑' y, w y * e p y with hU
  have hUt : Tendsto U atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (ℕ × ℕ)))
      (f := fun p y => w y * e p y) (g := fun _ => (0 : ℝ)) (bound := fun y => w y * (4 * C))
      (hws.mul_right _) (fun y => by
        have h0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hini y)).const_mul (w y)
        simpa [hedef] using h0)
      (Filter.Eventually.of_forall fun p y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 y) (he0 p y))]
        exact mul_le_mul_of_nonneg_left (he4 p y) (hw0 y))
    simpa using this
  have hΔ : Tendsto (fun p : ℕ × ℕ => (lam p.1 - lam p.2) ^ 2) atTop (𝓝 0) := by
    have h1 := (hlam.comp tendsto_fst_atTop).sub (hlam.comp tendsto_snd_atTop)
    simpa using (h1.pow 2)
  set Vt : ℕ → ℝ := fun M => ∑' y : Site,
    (if L M / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y then expTail T (siteDistOne x y) else 0) with hVt
  have hV : Tendsto (fun p : ℕ × ℕ => Vt p.1) atTop (𝓝 0) :=
    (tendsto_boundary_tail hL hT x).comp tendsto_fst_atTop
  set K : ℝ := Real.exp (2 * (|c| + 1) * T) * W with hK
  set Bd : ℕ × ℕ → ℝ := fun p => K * (2 * U p + 4 * T ^ 2 * C * W * (lam p.1 - lam p.2) ^ 2 +
    1024 * T ^ 2 * C * Vt p.1) with hBd
  have hBdt : Tendsto Bd atTop (𝓝 0) := by
    have := (((hUt.const_mul 2).add (hΔ.const_mul (4 * T ^ 2 * C * W))).add
      (hV.const_mul (1024 * T ^ 2 * C))).const_mul K
    simpa using this
  have hbound : ∀ᶠ p : ℕ × ℕ in atTop, |lam p.1| ≤ |c| + 1 := by
    have := hlam.eventually (Metric.ball_mem_nhds c one_pos)
    filter_upwards [tendsto_fst_atTop.eventually this] with p hp
    rw [Real.dist_eq] at hp
    have := abs_sub_abs_le_abs_sub (lam p.1) c
    linarith
  filter_upwards [hbound, hBdt.eventually (gt_mem_nhds hε)] with p hp hpε
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hpε.le)
  refine (h.lintegral_Rpath_sq_le p.1 p.2 x hT).trans ?_
  set S := torusBox (L p.1) with hS
  set Δ := lam p.1 - lam p.2 with hΔdef
  have hq0 : ∀ y, 0 ≤ 2 * Δ ^ 2 * C + 64 * C * bdry S y := fun y => by
    have := bdry_nonneg S y; positivity
  have hsum : ∑ y ∈ S, ENNReal.ofReal (w y) * (2 * ∫⁻ ω, ENNReal.ofReal
        ((ext (L p.1) (φT p.1) 0 ω y - ext (L p.2) (φT p.2) 0 ω y) ^ 2) ∂P +
      2 * (ENNReal.ofReal (T ^ 2) * ENNReal.ofReal (2 * Δ ^ 2 * C + 64 * C * bdry S y))) =
      ENNReal.ofReal (∑ y ∈ S, w y * (2 * e p y + 2 * (T ^ 2 * (2 * Δ ^ 2 * C + 64 * C * bdry S y)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hw0 y)
      (by have := he0 p y; have := hq0 y; positivity))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hEa p y]
    exact ofReal_term (hw0 y) (he0 p y) (by positivity) (hq0 y)
  rw [hsum]
  have hSw : ∑ y ∈ S, w y ≤ W := hws.sum_le_tsum _ fun y _ => hw0 y
  have hSe : ∑ y ∈ S, w y * e p y ≤ U p := (hUs p).sum_le_tsum _ fun y _ => mul_nonneg (hw0 y) (he0 p y)
  have hSb : ∑ y ∈ S, w y * bdry S y ≤ 8 * Vt p.1 := sum_w_bdry_le (L p.1) hT x
  have hreal : ∑ y ∈ S, w y * (2 * e p y + 2 * (T ^ 2 * (2 * Δ ^ 2 * C + 64 * C * bdry S y))) ≤
      2 * U p + 4 * T ^ 2 * C * W * Δ ^ 2 + 1024 * T ^ 2 * C * Vt p.1 := by
    have e1 : ∑ y ∈ S, w y * (2 * e p y + 2 * (T ^ 2 * (2 * Δ ^ 2 * C + 64 * C * bdry S y))) =
        2 * ∑ y ∈ S, w y * e p y + 4 * T ^ 2 * C * Δ ^ 2 * ∑ y ∈ S, w y +
          128 * T ^ 2 * C * ∑ y ∈ S, w y * bdry S y := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e1]
    have hT2C : 0 ≤ 4 * T ^ 2 * C * Δ ^ 2 := by positivity
    have hT2C' : 0 ≤ 128 * T ^ 2 * C := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hSw hT2C, mul_le_mul_of_nonneg_left hSb hT2C']
  have hfirst : Real.exp (|lam p.1| * T) ^ 2 * ∑ y ∈ S, w y ≤ K := by
    have : Real.exp (|lam p.1| * T) ^ 2 ≤ Real.exp (2 * (|c| + 1) * T) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hp hT]
    exact mul_le_mul this hSw (Finset.sum_nonneg fun y _ => hw0 y) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _ => hw0 y))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ K * (2 * U p + 4 * T ^ 2 * C * W * Δ ^ 2 + 1024 * T ^ 2 * C * Vt p.1) := by
        refine mul_le_mul hfirst (hreal.trans_eq (by ring)) ?_ ?_
        · exact Finset.sum_nonneg fun y _ => mul_nonneg (hw0 y) (by have := he0 p y; have := hq0 y; positivity)
        · rw [hK]; exact mul_nonneg (Real.exp_pos _).le hW0
    _ = Bd p := rfl

end Phi44.Proofs.DynExist
