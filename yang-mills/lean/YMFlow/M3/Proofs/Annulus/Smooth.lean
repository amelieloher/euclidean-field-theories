module

public import YMFlow.M3.Statements.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.Lib.Misc.XQ1

/-!
# l.annulus, helper: the continuum lines are smooth in `(t, x, y)` for `y ≠ 0`

Entrywise smoothness (`SmE`) of matrix-valued functions, closed under the matrix operations and under `D^{(1)}`,
`D^{(2)}` in the position; the continuum lines (`Scirc`, `Gcirc`, `GchiCirc`, `NchiCirc`, `Gdot`,
`GchiLine`) as functions of `p = (t, x, y)` (`x` the parameter of `G̊^χ_x`) are smooth at `y ≠ 0`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-! ## Entrywise smoothness -/

section SmE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `M` is smooth at `p`, entry by entry. -/
def SmE {ι κ : Type} (M : E → Matrix ι κ ℝ) (p : E) : Prop := ∀ a c, ContDiffAt ℝ ∞ (fun q => M q a c) p

namespace SmE

variable {ι κ μ : Type} {M M' : E → Matrix ι κ ℝ} {p : E}

lemma const (A : Matrix ι κ ℝ) : SmE (fun _ => A) p := fun _ _ => contDiffAt_const

lemma add (h : SmE M p) (h' : SmE M' p) : SmE (fun q => M q + M' q) p := fun a c => by
  simpa using (h a c).add (h' a c)

lemma sub (h : SmE M p) (h' : SmE M' p) : SmE (fun q => M q - M' q) p := fun a c => by
  simpa using (h a c).sub (h' a c)

lemma neg (h : SmE M p) : SmE (fun q => -M q) p := fun a c => by simpa using (h a c).neg

lemma smul {r : E → ℝ} (hr : ContDiffAt ℝ ∞ r p) (h : SmE M p) : SmE (fun q => r q • M q) p := fun a c => by
  simpa using hr.mul (h a c)

lemma mul [Fintype κ] {M' : E → Matrix κ μ ℝ} (h : SmE M p) (h' : SmE M' p) : SmE (fun q => M q * M' q) p :=
  fun a c => by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (h a k).mul (h' k c)

lemma transpose (h : SmE M p) : SmE (fun q => (M q).transpose) p := fun a c => h c a

lemma ite (P : Prop) [Decidable P] (h : SmE M p) (h' : SmE M' p) : SmE (fun q => if P then M q else M' q) p := by
  split_ifs
  · exact h
  · exact h'

lemma comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : E' → E} {p' : E'}
    (h : SmE M p) (hg : ContDiffAt ℝ ∞ g p') (hp : g p' = p) : SmE (fun q => M (g q)) p' := fun a c => by
  subst hp; exact (h a c).comp p' hg

end SmE

end SmE

/-! ## Scalar functions of the position -/

lemma cd_qfrak : ContDiff ℝ ∞ qfrak := by unfold qfrak; fun_prop

lemma cd_perpV (i : Dir) : ContDiff ℝ ∞ (fun y : Dir → ℝ => perpV y i) := by
  unfold perpV Matrix.mulVec dotProduct; fun_prop

lemma cd_coord (i : Dir) : ContDiff ℝ ∞ (fun y : Dir → ℝ => y i) := by fun_prop

lemma cda_inv_esq {y : Dir → ℝ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun y => (esq y)⁻¹) y :=
  Lib.Torus.contDiff_esq.contDiffAt.inv (YMFlow.Lib.Misc.esq_ne hy)

lemma cda_varsig {R : ℝ} (hR : R ≠ 0) {y : Dir → ℝ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (varsig R) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => enorm4 y) y :=
    (Real.contDiffAt_sqrt (YMFlow.Lib.Misc.esq_ne hy)).comp y Lib.Torus.contDiff_esq.contDiffAt
  have h2 : enorm4 y / R ≠ 0 := by
    refine div_ne_zero ?_ hR
    rw [enorm4, Real.sqrt_ne_zero']
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (YMFlow.Lib.Misc.esq_ne hy).symm
  exact (Real.contDiffAt_log.2 h2).comp y (h1.div_const R)

lemma cd_iteratedDeriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (q : ℕ) : ContDiff ℝ ∞ (iteratedDeriv q χ) := by
  rw [iteratedDeriv_eq_iterate]; exact hχ.iterate_deriv q

lemma cd_chiBr {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (q : ℕ) : ContDiff ℝ ∞ (chiBr χ R q) := by
  unfold chiBr
  have h := Lib.Torus.contDiff_esq.div_const (R ^ 2)
  exact (h.pow q).mul ((cd_iteratedDeriv hχ q).comp h)

lemma cd_chiR {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) : ContDiff ℝ ∞ (chiR χ R) := by
  unfold chiR; exact hχ.comp (Lib.Torus.contDiff_esq.div_const _)

/-! ## The lines as functions of `p = (t, x, y)` -/

/-- The variables `(t, x, y)`. -/
abbrev P3 : Type := ℝ × (Dir → ℝ) × (Dir → ℝ)

lemma cd_t : ContDiff ℝ ∞ (fun p : P3 => p.1) := contDiff_fst
lemma cd_x : ContDiff ℝ ∞ (fun p : P3 => p.2.1) := contDiff_fst.comp contDiff_snd
lemma cd_y : ContDiff ℝ ∞ (fun p : P3 => p.2.2) := contDiff_snd.comp contDiff_snd

/-- A function of the position, read at `y`. -/
lemma cda_y {f : (Dir → ℝ) → ℝ} {p : P3} (hf : ContDiffAt ℝ ∞ f p.2.2) :
    ContDiffAt ℝ ∞ (fun q : P3 => f q.2.2) p := hf.comp p cd_y.contDiffAt

lemma sm_zfrak (X : Lie N) (p : P3) : SmE (fun q : P3 => zfrak X q.1) p := by
  unfold zfrak; exact SmE.smul cd_t.contDiffAt (SmE.const _)

lemma sm_Scirc (X : Lie N) {R : ℝ} (hR : R ≠ 0) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => Scirc X q.1 R q.2.2) p := by
  unfold Scirc
  refine SmE.smul contDiffAt_const (SmE.sub (SmE.smul (cda_y (cda_inv_esq hp)) (SmE.const _))
    (SmE.smul ?_ ((sm_zfrak X p).mul (sm_zfrak X p))))
  exact cda_y ((Lib.Torus.contDiff_esq.contDiffAt.div_const _).add ((cd_qfrak.contDiffAt.mul (cda_varsig hR hp)).div_const _))

lemma sm_Gcirc (X : Lie N) {R : ℝ} (hR : R ≠ 0) (i j : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => Gcirc X q.1 R i j q.2.2) p := by
  unfold Gcirc
  have hv : ContDiffAt ℝ ∞ (fun y => varsig R y) p.2.2 := cda_varsig hR hp
  have h1 : ContDiffAt ℝ ∞ (fun y => -(varsig R y * OmegaM i j)) p.2.2 := (hv.mul contDiffAt_const).neg
  have h2 : ContDiffAt ℝ ∞ (fun y => (esq y * varsig R y / 4 - esq y / 6) * (OmegaM * OmegaM) i j +
      perpV y i * perpV y j / 12) p.2.2 :=
    ((((Lib.Torus.contDiff_esq.contDiffAt.mul hv).div_const _).sub (Lib.Torus.contDiff_esq.contDiffAt.div_const _)).mul contDiffAt_const).add
      (((cd_perpV i).contDiffAt.mul (cd_perpV j).contDiffAt).div_const _)
  exact SmE.add (SmE.ite _ (sm_Scirc X hR hp) (SmE.const _)) (SmE.smul contDiffAt_const (SmE.add
    (SmE.smul (cda_y h1) (sm_zfrak X p)) (SmE.smul (cda_y h2) ((sm_zfrak X p).mul (sm_zfrak X p)))))

lemma sm_GchiCirc {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (X : Lie N) (R : ℝ) (i j : Dir) {p : P3}
    (hp : p.2.2 ≠ 0) : SmE (fun q : P3 => GchiCirc χ X q.1 R i j q.2.2) p := by
  unfold GchiCirc
  have h0 : ContDiffAt ℝ ∞ (fun y => chiBr χ R 1 y / esq y) p.2.2 :=
    (cd_chiBr hχ R 1).contDiffAt.div Lib.Torus.contDiff_esq.contDiffAt (YMFlow.Lib.Misc.esq_ne hp)
  refine SmE.smul contDiffAt_const (SmE.smul (cda_y h0) (SmE.sub (SmE.smul ?_ (sm_zfrak X p))
    (SmE.smul ?_ ((sm_zfrak X p).mul (sm_zfrak X p)))))
  · exact cda_y (((cd_coord i).mul (cd_perpV j)).sub ((cd_perpV i).mul (cd_coord j))).contDiffAt
  · exact cda_y ((((Lib.Torus.contDiff_esq.mul (cd_coord i)).mul (cd_coord j)).div_const _).contDiffAt)

lemma sm_NchiCirc {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (X : Lie N) (R : ℝ) (j : Dir) {p : P3}
    (hp : p.2.2 ≠ 0) : SmE (fun q : P3 => NchiCirc χ X q.1 R j q.2.2) p := by
  unfold NchiCirc
  refine SmE.smul contDiffAt_const (SmE.smul (cda_y (cda_inv_esq hp)) (SmE.sub (SmE.smul ?_ (sm_zfrak X p))
    (SmE.smul ?_ ((sm_zfrak X p).mul (sm_zfrak X p)))))
  · exact cda_y ((((cd_chiBr hχ R 1).const_smul (6 : ℝ) |>.add ((cd_chiBr hχ R 2).const_smul (2 : ℝ))).mul
      (cd_perpV j)).contDiffAt |> fun h => by simpa [smul_eq_mul] using h)
  · exact cda_y (((((cd_chiBr hχ R 1).mul (Lib.Torus.contDiff_esq.comp (contDiff_pi.2 fun k => cd_perpV k))).mul
      (cd_coord j)).div_const _).contDiffAt)

lemma sm_Gdot (X : Lie N) (i j : Dir) (p : P3) : SmE (fun q : P3 => Gdot X q.1 i j q.2.2) p := by
  unfold Gdot
  refine SmE.smul contDiffAt_const (SmE.add (SmE.smul contDiffAt_const (sm_zfrak X p))
    (SmE.smul ?_ ((sm_zfrak X p).mul (sm_zfrak X p))))
  refine cda_y (f := fun y => (if i = j then qfrak y / 48 else 0) - esq y / 4 * (OmegaM * OmegaM) i j)
    (ContDiffAt.sub ?_ ?_)
  · split_ifs
    · exact (cd_qfrak.div_const _).contDiffAt
    · exact contDiffAt_const
  · exact ((Lib.Torus.contDiff_esq.div_const _).mul contDiff_const).contDiffAt

lemma sm_GchiLine {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (X : Lie N) (R : ℝ) (i j : Dir) {p : P3}
    (hp : p.2.2 ≠ 0) : SmE (fun q : P3 => GchiLine χ X q.1 R q.2.1 i j q.2.2) p := by
  unfold GchiLine
  refine (sm_GchiCirc hχ X R i j hp).add (SmE.smul ?_ (sm_Gdot X i j p))
  exact ((cd_chiR hχ R).comp cd_x).contDiffAt.sub ((cd_chiR hχ R).comp cd_y).contDiffAt

/-! ## `D^{(1)}`, `D^{(2)}` in the position -/

lemma sm_posDeriv {ι κ : Type} {L : P3 → Matrix ι κ ℝ} (hL : ∀ q : P3, q.2.2 ≠ 0 → SmE L q) (i : Dir)
    {p : P3} (hp : p.2.2 ≠ 0) : SmE (fun q : P3 => posDeriv (fun y => L (q.1, q.2.1, y)) i q.2.2) p := by
  intro a c
  have hg : ContDiffAt ℝ ∞ (fun z : P3 × ℝ => (z.1.1, z.1.2.1, z.1.2.2 + z.2 • Pi.single i (1 : ℝ))) (p, 0) := by
    fun_prop
  have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (q : P3) (s : ℝ) =>
      L (q.1, q.2.1, q.2.2 + s • Pi.single i 1) a c) (p, 0) :=
    ContDiffAt.comp (f := fun z : P3 × ℝ => (z.1.1, z.1.2.1, z.1.2.2 + z.2 • Pi.single i (1 : ℝ)))
      (g := fun q => L q a c) (p, 0) (by simpa using hL p hp a c) hg
  have := hf.fderiv (g := fun _ => (0 : ℝ)) contDiffAt_const (m := ∞) le_rfl
  exact this.clm_apply contDiffAt_const

lemma sm_Dop1 {κ : Type} (X : Lie N) {L : P3 → Matrix (LieIdx N) κ ℝ}
    (hL : ∀ q : P3, q.2.2 ≠ 0 → SmE L q) (i : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => Dop1 X q.1 (fun y => L (q.1, q.2.1, y)) i q.2.2) p := by
  unfold Dop1
  refine (sm_posDeriv hL i hp).sub (SmE.smul ?_ ((sm_zfrak X p).mul (hL p hp)))
  exact cda_y (contDiffAt_const.mul (cd_perpV i).contDiffAt)

lemma sm_Dop2 {κ : Type} (X : Lie N) {L : P3 → Matrix (LieIdx N) κ ℝ}
    (hL : ∀ q : P3, q.2.2 ≠ 0 → SmE L q) (i : Dir) {p : P3} (hp : p.2.2 ≠ 0) :
    SmE (fun q : P3 => Dop2 X q.1 (fun y => L (q.1, q.2.1, y)) i q.2.2) p := by
  unfold Dop2
  refine ((sm_posDeriv hL i hp).neg).sub (SmE.smul ?_ ((sm_zfrak X p).mul (hL p hp)))
  exact cda_y (contDiffAt_const.mul (cd_perpV i).contDiffAt)

end YMFlow.M3.Proofs.Annulus
