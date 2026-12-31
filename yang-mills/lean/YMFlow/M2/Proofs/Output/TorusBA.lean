module

public import YMFlow.M2.Proofs.Output.LapInt
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Misc.Misc18
import YMFlow.Lib.OneStep.PJ1
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus12

/-!
# The torus coefficients `P_j` are a block average on the torus

From l.laplace (i) (`LaplaceAsymp.Body`) at a radius `c' ≤ min(ε₀, r_F/4)` and `laplaceInt = I_{c'}`
(`LapInt`): the expansion of `IsTorusBlockAverage` holds with the coefficients `torusPj`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Set Metric Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The integrand of `I_ε` is continuous in the exponential coordinates of small fields. -/
theorem integrand_contOn (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) {rF ρ : ℝ}
    (h1 : ∀ (h : Fin (q + 1)) (A : Field (Torus (K.fineSide Lc)) (Lie N)),
      ‖A‖ < rF → ContinuousAt (fun A => (W h).onTorus (expField A)) A)
    (h2 : ∀ w : Field (Torus (K.fineSide Lc)) (Lie N) × Field (Torus Lc) (Lie N),
      ‖w‖ < rF → ContinuousAt (Lib.Taylor.Fphi K (W 0) Lc) w)
    (β : ℝ) (Bv : Field (Torus Lc) (Lie N)) (hρ0 : 0 ≤ ρ) (hρ : ρ < rF) (hB : ‖Bv‖ < rF) :
    ContinuousOn (fun A => Lib.Critical.integrandI K W β (expField Bv) (expField A)) {A | ∀ e, ‖A e‖ ≤ ρ} := by
  intro A hA
  have hAn : ‖A‖ < rF := lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ0).2 hA) hρ
  have e : (fun A => Lib.Critical.integrandI K W β (expField Bv) (expField A)) = fun A =>
      Real.exp (-(β * Lib.Taylor.Fphi K (W 0) Lc (A, Bv)) -
        ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
          β ^ ((1 : ℝ) - h) * (W h).onTorus (expField A)) := by
    funext A
    rw [Lib.Critical.integrandI, Lib.Taylor.torusPhi_eq_Fphi]
  rw [e]
  refine ContinuousAt.continuousWithinAt ?_
  refine Real.continuous_exp.continuousAt.comp (ContinuousAt.sub ?_ ?_)
  · refine (continuousAt_const.mul ?_).neg
    have hw : ‖(A, Bv)‖ < rF := by
      rw [Prod.norm_def]; exact max_lt hAn hB
    exact (h2 _ hw).comp (f := fun A => (A, Bv)) (continuousAt_id.prodMk continuousAt_const)
  · exact tendsto_finsetSum _ fun h _ => continuousAt_const.mul (h1 h A hAn)

theorem norm_le_sum_norm {L : ℕ+} (B : Field (Torus L) (Lie N)) : ‖B‖ ≤ ∑ f, ‖B f‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun f =>
    Finset.single_le_sum (f := fun f => ‖B f‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ f)

/-- For `β ≥ (2(r+1)/ρ)²`, `β^{-1/2} r < ρ/2`. -/
theorem rpow_small {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ) {β : ℝ} (hβ : (2 * (r + 1) / ρ) ^ 2 ≤ β) :
    β ^ (-(1 : ℝ) / 2) * r < ρ / 2 := by
  set x := 2 * (r + 1) / ρ with hx
  have hx0 : 0 < x := by positivity
  have h1 : β ^ (-(1 : ℝ) / 2) ≤ (x ^ 2) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hβ (by norm_num)
  have h2 : (x ^ 2) ^ (-(1 : ℝ) / 2) = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num [Real.rpow_neg_one]
  rw [h2] at h1
  have h3 : x⁻¹ * r < ρ / 2 := by
    rw [hx, inv_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc β ^ (-(1 : ℝ) / 2) * r ≤ x⁻¹ * r := mul_le_mul_of_nonneg_right h1 hr
    _ < ρ / 2 := h3

/-- From the expansion to the order `J + 1` to the order `J`. -/
theorem expansion_drop {F : ℝ} {P : ℕ → ℝ} {J : ℕ} {C β : ℝ} (hβ : 1 ≤ β)
    (h : |F - (P 0 + ∑ j ∈ Icc 1 (J + 1), β ^ (-(j : ℝ) / 2) * P j)| ≤
      C * β ^ (-(((J + 1 : ℕ) : ℝ) + 1) / 2)) :
    |F - ∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * P j| ≤
      (|C| + |P (J + 1)|) * β ^ (-((J : ℝ) + 1) / 2) := by
  have hβ0 : 0 < β := by linarith
  have e : P 0 + ∑ j ∈ Icc 1 (J + 1), β ^ (-(j : ℝ) / 2) * P j =
      ∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * P j + β ^ (-((J : ℝ) + 1) / 2) * P (J + 1) := by
    have := Lib.Series.sum_range_Icc (fun j => β ^ (-(j : ℝ) / 2) * P j) (J + 1)
    simp only [CharP.cast_eq_zero, neg_zero, zero_div, Real.rpow_zero, one_mul] at this
    rw [← this, sum_range_succ]
    push_cast; ring_nf
  rw [e] at h
  have hmono : β ^ (-(((J + 1 : ℕ) : ℝ) + 1) / 2) ≤ β ^ (-((J : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hβ (by push_cast; linarith)
  have hp : 0 ≤ β ^ (-((J : ℝ) + 1) / 2) := (Real.rpow_pos_of_pos hβ0 _).le
  have h1 : C * β ^ (-(((J + 1 : ℕ) : ℝ) + 1) / 2) ≤ |C| * β ^ (-((J : ℝ) + 1) / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_pos_of_pos hβ0 _).le).trans
      (mul_le_mul_of_nonneg_left hmono (abs_nonneg C))
  have h2 : |β ^ (-((J : ℝ) + 1) / 2) * P (J + 1)| = β ^ (-((J : ℝ) + 1) / 2) * |P (J + 1)| := by
    rw [abs_mul, abs_of_nonneg hp]
  calc |F - ∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * P j|
      ≤ |F - (∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * P j + β ^ (-((J : ℝ) + 1) / 2) * P (J + 1))| +
        |β ^ (-((J : ℝ) + 1) / 2) * P (J + 1)| := by
        have := abs_add_le (F - (∑ j ∈ range (J + 1), β ^ (-(j : ℝ) / 2) * P j +
          β ^ (-((J : ℝ) + 1) / 2) * P (J + 1))) (β ^ (-((J : ℝ) + 1) / 2) * P (J + 1))
        ring_nf at this ⊢
        exact this
    _ ≤ (|C| + |P (J + 1)|) * β ^ (-((J : ℝ) + 1) / 2) := by rw [h2]; nlinarith

/-- **The torus block average.** -/
theorem torusBA (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) :
    IsTorusBlockAverage K W Lc (fun j B => torusPj K W H (K.fineSide Lc) j B) := by
  obtain ⟨C₂, hC₂⟩ := hW
  refine ⟨⟨max C₂ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    Lib.OneStep.secondDerivBounds_mono hC₂ (le_max_left _ _)⟩, ?_⟩
  obtain ⟨ε₀, hε₀, hε₀δ, ⟨⟨H', hH'⟩, hlog⟩, hbody, -⟩ := hL c Cj C₂
  obtain ⟨rF, hrF, hrF1, hrF2⟩ := Lib.Torus.exists_rF K
  refine ⟨min ε₀ (rF / 4), lt_min hε₀ (by linarith), (min_le_left _ _).trans hε₀δ,
    fun c' hc' hc'₀ B J => ?_⟩
  have hc'ε : c' ≤ ε₀ := hc'₀.trans (min_le_left _ _)
  have hc'F : c' ≤ rF / 4 := hc'₀.trans (min_le_right _ _)
  obtain ⟨-, -, h3⟩ := hbody q W hC₂ H Lc
  set r₀ := ∑ f, ‖B f‖ with hr₀
  have hr₀0 : 0 ≤ r₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨C, β₀, hβ₀, hb⟩ := h3 c' hc' hc'ε (J + 1) (by omega) r₀
  refine ⟨|C| + |torusPj K W H (K.fineSide Lc) (J + 1) B|, max (max β₀ 1) ((2 * (r₀ + 1) / rF) ^ 2),
    lt_max_of_lt_left (lt_max_of_lt_right one_pos), fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hββ₀ : β₀ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hsmall := rpow_small hr₀0 hrF ((le_max_right _ _).trans hβ)
  have hlog' : ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V := fun V hV =>
    (hlog c' hc' hc'ε V hV).exists
  have hδ : 4 * c' ≤ K.δ₀ := by linarith [hε₀δ]
  have hmeas : ∀ B' : Field (Torus Lc) (Lie N), ‖B'‖ ≤ r₀ → laplaceInt K W Lc c' β B' =
      Ieps K W β c' (expField (β ^ (-(1 : ℝ) / 2) • B')) := by
    intro B' hB'
    refine laplaceInt_eq_Ieps K W Lc hc'.le hδ β B' (Lib.Misc.aesm_free K Lc H' hc'.le (by linarith [hε₀])
      hlog' _ (integrand_contOn K W Lc (fun h A hA => hrF1 (W h).toLocalTerms _ A hA)
        (fun w hw => hrF2 (W 0) Lc w hw) β _ (by linarith) (by linarith) ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    calc β ^ (-(1 : ℝ) / 2) * ‖B'‖ ≤ β ^ (-(1 : ℝ) / 2) * r₀ :=
          mul_le_mul_of_nonneg_left hB' (Real.rpow_pos_of_pos (by linarith) _).le
      _ < rF := by linarith
  have hB0 : laplaceInt K W Lc c' β 0 = Ieps K W β c' (1 : Field (Torus Lc) (SU N)) := by
    rw [hmeas 0 (by simpa using hr₀0), smul_zero, Lib.Taylor.expField_zero]
  rw [hmeas B (norm_le_sum_norm B), hB0]
  obtain ⟨hp1, hp2, hb'⟩ := hb β hββ₀ B fun f =>
    Finset.single_le_sum (f := fun f => ‖B f‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ f)
  refine ⟨hp1, hp2, ?_⟩
  rw [Real.log_div hp1.ne' hp2.ne'] at hb'
  have e : -Real.log (Ieps K W β c' (expField (β ^ (-(1 : ℝ) / 2) • B))) +
      Real.log (Ieps K W β c' (1 : Field (Torus Lc) (SU N))) =
      -(Real.log (Ieps K W β c' (expField (β ^ (-(1 : ℝ) / 2) • B))) -
        Real.log (Ieps K W β c' (1 : Field (Torus Lc) (SU N)))) := by ring
  rw [e]
  exact expansion_drop (P := fun j => torusPj K W H (K.fineSide Lc) j B) hβ1 hb'

end YMFlow.M2.Proofs.Output
