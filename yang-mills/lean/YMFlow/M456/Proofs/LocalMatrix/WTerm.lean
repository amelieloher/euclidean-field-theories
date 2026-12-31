module

public import YMFlow.M456.Proofs.LocalMatrix.Hess
public import YMFlow.M456.Proofs.LocalMatrix.Transfer
public import YMFlow.Lib.Misc.Misc11

/-!
# l.localmatrix: one term `(z, X)` of the Hessian of `W` against the transported kernel

For a gauge `g` of the torus with `g(x) P = g(y)` (`x`, `y` the initial points of `e`, `f`), the difference
`D²a_X(θ_z U)[Y at e, Y' at f] - D²a_X(1)[Y at e, (Ad_P Y') at f]` is the difference of the second
derivatives of `a_X` at `θ_z(gU)` and at `1` along the same unit vectors (`term_gauge`); by `transfer` it is
at most `12 ‖a_X‖_{C³} gD³ r` if `(gU)_l = exp(A_l)` with `|A_l| ≤ r` on the links `τ_z(X)`
(`abs_term_le_transfer`). It is at most `2 ‖a_X‖_{C²}` in any case (`abs_term_le_crude`), and zero unless
`e` and `f` are links `τ_z(l)`, `l ∈ X` (`term_eq_zero_left`, `term_eq_zero_right`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow

variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `(z, X)` for the links `e`, `f`, the vectors `Y`, `Y'` and the transport `P`. -/
@[expose] def wTerm (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) (e f : Link (Torus L)) (Y Y' : Lie N) (P : SU N) : ℝ :=
  d2 (W.a X) X (thz z U) (rX X (thz z (atLink e Y))) (rX X (thz z (atLink f Y'))) -
    d2 (W.a X) X (thz z (1 : Field (Torus L) (SU N))) (rX X (thz z (atLink e Y)))
      (rX X (thz z (atLink f (adSU P Y'))))

theorem thz_gaugeAct (z : Pt (Torus L)) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    thz z (gaugeAct g U) = gaugeAct (fun p : Pt ℤ => g (proj L (p + liftPt z))) (thz z U) := by
  funext l
  simp only [thz_apply, gaugeAct, YMFlow.Lib.SUChart.tau]
  congr 3
  rw [YMFlow.Lib.Misc.projLink_tgt]
  simp only [Link.tgt]
  rw [add_right_comm]

theorem ad_thz (z : Pt (Torus L)) (g : Gauge (Torus L) N) (e : Link (Torus L)) (Y : Lie N) :
    (fun l : Link ℤ => adSU (g (proj L (l.1 + liftPt z)))⁻¹ (thz z (atLink e Y) l)) =
      thz z (atLink e (adSU (g e.1)⁻¹ Y)) := by
  funext l
  simp only [thz_apply, atLink]
  by_cases h : YMFlow.Lib.SUChart.tau L z l = e
  · rw [← h]
    simp only [Pi.single_eq_same]
    rfl
  · simp only [Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.adSU_zero]

theorem d2_hess2 (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (V : Field ℤ (SU N))
    (v w : Field ℤ (Lie N)) :
    d2 (W.a X) X V (rX X v) (rX X w) = YMFlow.Lib.Taylor.hess2 (W.a X) V v w :=
  (YMFlow.Lib.Taylor.hess2_eq (W.dep X) (W.smooth X) V v w).symm

theorem thz_one (z : Pt (Torus L)) : thz z (1 : Field (Torus L) (SU N)) = 1 := rfl

theorem gaugeAct_const_one (G : SU N) : gaugeAct (fun _ : Pt ℤ => G) (1 : Field ℤ (SU N)) = 1 := by
  funext l
  simp [gaugeAct]

/-- The gauge `g` with `g(x) P = g(y)` turns the term into a difference of second derivatives at
`θ_z(gU)` and at `1` along the same vectors. -/
theorem term_gauge (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) (g : Gauge (Torus L) N) (e f : Link (Torus L)) (Y Y' : Lie N)
    (P : SU N) (hP : g e.1 * P = g f.1) :
    wTerm W X z U e f Y Y' P =
      d2 (W.a X) X (thz z (gaugeAct g U)) (rX X (thz z (atLink e (adSU (g e.1) Y))))
          (rX X (thz z (atLink f (adSU (g f.1) Y')))) -
        d2 (W.a X) X 1 (rX X (thz z (atLink e (adSU (g e.1) Y))))
          (rX X (thz z (atLink f (adSU (g f.1) Y')))) := by
  unfold wTerm
  rw [thz_one, d2_hess2, d2_hess2, d2_hess2, d2_hess2, thz_gaugeAct,
    YMFlow.Lib.Taylor.hess2_gauge (W.gauge X), ad_thz, ad_thz, YMFlow.Lib.SUChart.adSU_inv_adSU,
    YMFlow.Lib.SUChart.adSU_inv_adSU]
  congr 1
  have h1 := YMFlow.Lib.Taylor.hess2_gauge (W.gauge X) (fun _ => g e.1) 1
    (thz z (atLink e (adSU (g e.1) Y))) (thz z (atLink f (adSU (g f.1) Y')))
  rw [gaugeAct_const_one] at h1
  rw [h1, ad_thz z (fun _ => g e.1), ad_thz z (fun _ => g e.1), YMFlow.Lib.SUChart.adSU_inv_adSU,
    ← YMFlow.Lib.SUChart.adSU_mul, ← hP, inv_mul_cancel_left]

theorem norm_rX_thz_atLink_le (X : Finset (Link ℤ)) (z : Pt (Torus L)) (e : Link (Torus L)) (Y : Lie N) :
    ‖rX X (thz z (atLink e Y))‖ ≤ ‖Y‖ := by
  refine norm_rX_le X _ (norm_nonneg _) fun l => ?_
  simp only [thz_apply, atLink]
  by_cases h : YMFlow.Lib.SUChart.tau L z l = e
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]; simp

theorem rX_thz_atLink_eq_zero {X : Finset (Link ℤ)} {z : Pt (Torus L)} {e : Link (Torus L)}
    (he : ∀ l ∈ X, YMFlow.Lib.SUChart.tau L z l ≠ e) (Y : Lie N) : rX X (thz z (atLink e Y)) = 0 := by
  funext l
  simp only [rX, thz_apply, atLink]
  exact Pi.single_eq_of_ne (he l.1 l.2) _

theorem term_eq_zero_left (W : LocalTerms N c Cj) {X : Finset (Link ℤ)} {z : Pt (Torus L)}
    (U : Field (Torus L) (SU N)) {e : Link (Torus L)} (he : ∀ l ∈ X, YMFlow.Lib.SUChart.tau L z l ≠ e)
    (f : Link (Torus L)) (Y Y' : Lie N) (P : SU N) : wTerm W X z U e f Y Y' P = 0 := by
  unfold wTerm
  rw [rX_thz_atLink_eq_zero he, d2_zero_left, d2_zero_left, sub_zero]

theorem term_eq_zero_right (W : LocalTerms N c Cj) {X : Finset (Link ℤ)} {z : Pt (Torus L)}
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) {f : Link (Torus L)}
    (hf : ∀ l ∈ X, YMFlow.Lib.SUChart.tau L z l ≠ f) (Y Y' : Lie N) (P : SU N) :
    wTerm W X z U e f Y Y' P = 0 := by
  unfold wTerm
  rw [rX_thz_atLink_eq_zero hf, rX_thz_atLink_eq_zero hf, d2_zero_right, d2_zero_right, sub_zero]

theorem abs_d2W_le (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) {p q : X → Lie N}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : |d2 (W.a X) X V p q| ≤ (cNorm (W.a X) X 2).toReal := by
  refine (abs_d2_le _ _ _ _ _).trans ?_
  have h1 := YMFlow.Lib.SUChart.norm_derivX_le_toReal (W.a X) X V le_rfl (YMFlow.Lib.Torus.cNorm_ne_top W 2 X)
  have h2 : ‖p‖ * ‖q‖ ≤ 1 := by nlinarith [norm_nonneg p, norm_nonneg q]
  rw [mul_assoc]
  nlinarith [norm_nonneg (derivX (W.a X) X V 2), mul_nonneg (norm_nonneg p) (norm_nonneg q)]

/-- The crude bound of a term. -/
theorem abs_term_le_crude (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) (e f : Link (Torus L)) {Y Y' : Lie N} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1)
    (P : SU N) : |wTerm W X z U e f Y Y' P| ≤ 2 * (cNorm (W.a X) X 2).toReal := by
  unfold wTerm
  have hP : ‖adSU P Y'‖ ≤ 1 := by rw [YMFlow.Lib.SUChart.norm_adSU]; exact hY'
  refine (abs_sub _ _).trans ?_
  have h1 := abs_d2W_le W X (thz z U) ((norm_rX_thz_atLink_le X z e Y).trans hY)
    ((norm_rX_thz_atLink_le X z f Y').trans hY')
  have h2 := abs_d2W_le W X (thz z 1) ((norm_rX_thz_atLink_le X z e Y).trans hY)
    ((norm_rX_thz_atLink_le X z f _).trans hP)
  linarith

/-- The bound of a term by `transfer`, for a gauge `g` with `g(x) P = g(y)` and `(gU)_l = exp(A_l)`,
`|A_l| ≤ r`, on the links `τ_z(X)`. -/
theorem abs_term_le_transfer (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) (g : Gauge (Torus L) N) (e f : Link (Torus L)) {Y Y' : Lie N}
    (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) (P : SU N) (hP : g e.1 * P = g f.1) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ l ∈ X, ∃ A : Lie N, gaugeAct g U (YMFlow.Lib.SUChart.tau L z l) = expSU A ∧ ‖A‖ ≤ r) :
    |wTerm W X z U e f Y Y' P| ≤ 12 * (cNorm (W.a X) X 3).toReal * gD N ^ 3 * r := by
  rw [term_gauge W X z U g e f Y Y' P hP]
  choose! A hA1 hA2 using hA
  refine transfer (W.dep X) (W.smooth X) (YMFlow.Lib.Torus.cNorm_ne_top W 3 X) (A := A) hr
    (fun l hl => hA1 l hl) (fun l hl => hA2 l hl) _ _ ?_ ?_
  · refine (norm_rX_thz_atLink_le X z e _).trans ?_
    rw [YMFlow.Lib.SUChart.norm_adSU]; exact hY
  · refine (norm_rX_thz_atLink_le X z f _).trans ?_
    rw [YMFlow.Lib.SUChart.norm_adSU]; exact hY'

end YMFlow.M456.Proofs.LocalMatrix
