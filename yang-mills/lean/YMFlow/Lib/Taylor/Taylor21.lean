module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor19

/-!
# YMFlow.Lib.Taylor.Taylor21

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.DSm`
- `YMFlow.M3.Proofs.Ward.TrG`
- `YMFlow.M3.Proofs.Spin.Dop`
- `YMFlow.M3.Proofs.Scaling.Taylor`
- `YMFlow.M3.Proofs.Spin.KD`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The matrix of the gauge transformed coordinate as a function of `Y = Υ(x,m)A_k` and `s`. -/
def MY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (q : ℝ × Lie N) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp (q.1 • -((Pi.single x Z : Pt ℤ → Lie N) k.1).mat) *
    (NormedSpace.exp q.2.mat * ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)) *
    NormedSpace.exp (q.1 • ((Pi.single x Z : Pt ℤ → Lie N) k.tgt).mat) * star ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)

theorem Mk_val_MY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (s : ℝ) (k : Link ℤ) :
    ((Mk X t x Z A s k : SU N) : YMFlow.Lib.SUChart.Mat N) = MY X t x Z k (s, trA X t A k) := by
  rw [Mk_val]
  rfl

theorem contDiff_MY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) :
    ContDiff ℝ ⊤ (MY X t x Z k) := by
  unfold MY
  have h1 : ∀ B : YMFlow.Lib.SUChart.Mat N, ContDiff ℝ ⊤ (fun q : ℝ × Lie N => NormedSpace.exp (q.1 • B)) := fun B =>
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun q : ℝ × Lie N => NormedSpace.exp q.2.mat) :=
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_snd)
  exact (((h1 _).mul (h2.mul contDiff_const)).mul (h1 _)).mul contDiff_const

theorem MY_zero (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : MY X t x Z k (0, 0) = 1 := by
  have hu : ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N) * star ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (magField X t k).2).1
  simp [MY, YMFlow.Lib.SUChart.mat_zero, hu]

/-- The function under the derivative. -/
def FY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (q : ℝ × Lie N) : Lie N :=
  YMFlow.Lib.SUChart.skewL N (logSeries (MY X t x Z k q))

theorem contDiffAt_FY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FY X t x Z k) (0, 0) := by
  obtain ⟨O, _, h1O, hO⟩ := exists_good_nhd (N := N)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) (MY X t x Z k (0, 0)) := by
    rw [MY_zero]
    exact (hO 1 h1O).1
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _ (hl.comp _ ((contDiff_MY X t x Z k).contDiffAt.of_le le_top))

/-- The partial derivative in `s` at `s = 0` of a function smooth at `(0,0)` is smooth at `0`. -/
theorem contDiffAt_dS {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × E → F} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (0, 0)) (n : ℕ) :
    ContDiffAt ℝ n (fun Y : E => deriv (fun s => f (s, Y)) 0) 0 := by
  have h1 : ContDiffAt ℝ 1 f (0, 0) := hf.of_le (by exact_mod_cast le_top)
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : E)), DifferentiableAt ℝ f q := by
    filter_upwards [h1.eventually (by simp)] with q hq
    exact hq.differentiableAt one_ne_zero
  have hcd : ContDiff ℝ ⊤ fun Y : E => ((0 : ℝ), Y) := by fun_prop
  have hc : Continuous fun Y : E => ((0 : ℝ), Y) := hcd.continuous
  have hev' : ∀ᶠ Y in 𝓝 (0 : E), DifferentiableAt ℝ f ((0 : ℝ), Y) := hc.continuousAt.eventually hev
  have heq : (fun Y : E => deriv (fun s => f (s, Y)) 0) =ᶠ[𝓝 0]
      fun Y => fderiv ℝ f ((0 : ℝ), Y) ((1 : ℝ), (0 : E)) := by
    filter_upwards [hev'] with Y hY
    have hl : HasDerivAt (fun s : ℝ => (s, Y)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) Y)
    exact (hY.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hd : ContDiffAt ℝ n (fderiv ℝ f) (0, 0) := hf.fderiv_right (by exact_mod_cast le_top)
  have hd' : ContDiffAt ℝ n (fun Y : E => fderiv ℝ f ((0 : ℝ), Y)) 0 :=
    hd.comp (0 : E) ((hcd.of_le le_top).contDiffAt (n := n))
  exact hd'.clm_apply contDiffAt_const

theorem transDA_eq_FY (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (k : Link ℤ) :
    transDA X t A (Pi.single x Z) k =
      matAct (Upsilon X t (midpt k) (ptR k.1)) (deriv (fun s => FY X t x Z k (s, trA X t A k)) 0) := by
  rw [transDA_eq]
  congr 2
  funext s
  show skewPart (logSeries ((Mk X t x Z A s k : SU N) : YMFlow.Lib.SUChart.Mat N)) = _
  rw [Mk_val_MY]
  rfl

/-- **The slices of the entries of `𝒟(·)φ` are smooth at `0`.** -/
theorem D_SmL (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) (n : ℕ)
    (l : List (Link ℤ × Lie N)) :
    SmL n (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) k)) 0 l := by
  unfold SmL
  have hG := contDiffAt_dS (contDiffAt_FY X t x Z k) n
  have hlin : ContDiff ℝ n (fun y : Fin l.length → ℝ => ∑ i, y i • trA X t (fieldsL l i) k) := by fun_prop
  have hcomp : ContDiffAt ℝ n (fun y : Fin l.length → ℝ =>
      deriv (fun s => FY X t x Z k (s, ∑ i, y i • trA X t (fieldsL l i) k)) 0) 0 := by
    have := ContDiffAt.comp (g := fun Y : Lie N => deriv (fun s => FY X t x Z k (s, Y)) 0)
      (0 : Fin l.length → ℝ) (by simpa using hG) hlin.contDiffAt
    exact this
  have : sliceX (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) k)) 0 (fieldsL l) =
      fun y => inner ℝ (lieBasis N γ) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1))
        (deriv (fun s => FY X t x Z k (s, ∑ i, y i • trA X t (fieldsL l i) k)) 0)) := by
    funext y
    simp only [sliceX, zero_add, transDA_eq_FY, YMFlow.Lib.SUChart.matActL_apply]
    congr 4
    funext s
    congr 2
    simp only [trA, Finset.sum_apply, Pi.smul_apply, ← YMFlow.Lib.SUChart.matActL_apply, map_sum, map_smul]
  rw [this]
  exact (contDiffAt_const.inner ℝ ((YMFlow.Lib.SUChart.matActLin _).contDiff.contDiffAt.comp _ hcomp))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The phase of the magnetic translation by `u` at the position `y`. -/
def phT (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) : LieEnd N := YMFlow.Lib.SUChart.Ex X (t * ((u 0 : ℝ) * y 1))

/-- `(P_uA)_e = E(tu₀(m_e)₁)A_{e+u}`. -/
def trP (X : Lie N) (t : ℝ) (u : Pt ℤ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun e =>
  matAct (phT X t u (midpt e)) (A (YMFlow.Lib.Misc.tl u e))

theorem midpt_shL_Ward (u : Pt ℤ) (e : Link ℤ) : midpt (YMFlow.Lib.Misc.tl u e) = midpt e + ptR u := by
  funext k
  simp only [midpt, YMFlow.Lib.Misc.tl, ptR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  ring

theorem Ex_conj_Upsilon (X : Lie N) (t : ℝ) (u : Pt ℤ) (e : Link ℤ) :
    YMFlow.Lib.SUChart.Ex X (-(t * (u 0 : ℝ)) * (e.1 1 : ℝ) + 0) * Upsilon X t (ptR e.1) (midpt e) * phT X t u (midpt e) =
      Upsilon X t (ptR (YMFlow.Lib.Misc.tl u e).1) (midpt (YMFlow.Lib.Misc.tl u e)) := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex, YMFlow.Lib.SUChart.Upsilon_eq_Ex, phT, ← YMFlow.Lib.SUChart.Ex_add, ← YMFlow.Lib.SUChart.Ex_add, YMFlow.Lib.Taylor.midpt_shL_Ward]
  congr 1
  simp only [YMFlow.Lib.Misc.tl, YMFlow.Lib.Misc.ptR_add, Pi.add_apply]
  have h1 : ptR e.1 1 = (e.1 1 : ℝ) := rfl
  have h2 : ptR u 0 = (u 0 : ℝ) := rfl
  rw [h1, h2]
  ring

/-- **`θ_u(transField A) = g·transField(P_uA)`.** -/
theorem translate_transField (X : Lie N) (t : ℝ) (u : Pt ℤ) (A : Field ℤ (Lie N)) :
    translate u (transField X t A) = gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * u 0)) 0) (transField X t (trP X t u A)) := by
  funext e
  have hm : translate u (magField X t) e =
      gaugeAct (YMFlow.Lib.SUChart.gaugeG X (-(t * u 0)) 0) (magField X t) e := by
    rw [YMFlow.Lib.Misc.translate_magField, YMFlow.Lib.SUChart.gaugeAct_magField]
  simp only [translate, gaugeAct] at hm ⊢
  simp only [transField]
  rw [hm]
  have hg : YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.1 = expSU ((-(t * (u 0 : ℝ)) * (e.1 1 : ℝ) + 0) • X) := rfl
  rw [show YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.1 * (expSU (matAct (Upsilon X t (ptR e.1) (midpt e)) (trP X t u A e)) *
      magField X t e) * (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.tgt)⁻¹ =
      expSU (adSU (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.1) (matAct (Upsilon X t (ptR e.1) (midpt e)) (trP X t u A e))) *
      (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.1 * magField X t e * (YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0 e.tgt)⁻¹) by
    rw [← mul_assoc, YMFlow.Lib.SUChart.mul_expSU]; group]
  congr 2
  rw [hg, YMFlow.Lib.SUChart.adSU_expSU_eq, trP, matAct_matAct, matAct_matAct, Ex_conj_Upsilon]
  rfl

theorem translate_add (a b : Pt ℤ) {G : Type} (V : Link ℤ → G) :
    translate (a + b) V = translate a (translate b V) := by
  funext e; simp only [translate, add_assoc]

/-- The terms at the translated base point. -/
theorem tTerm_shift (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (u : Pt ℤ) (q : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) : tTerm W X t (q.1 + u, q.2) A = tTerm W X t q (trP X t u A) := by
  unfold tTerm
  rw [translate_add, translate_transField, YMFlow.Lib.Misc.translate_gaugeAct_Remainder, W.gauge]

theorem trP_add (X : Lie N) (t : ℝ) (u : Pt ℤ) (A B : Field ℤ (Lie N)) :
    trP X t u (A + B) = trP X t u A + trP X t u B := by
  funext e; simp [trP, YMFlow.Lib.SUChart.matAct_add]

theorem trP_smul (X : Lie N) (t : ℝ) (u : Pt ℤ) (r : ℝ) (A : Field ℤ (Lie N)) :
    trP X t u (r • A) = r • trP X t u A := by
  funext e; simp [trP, YMFlow.Lib.SUChart.matAct_smul]

theorem trP_zero (X : Lie N) (t : ℝ) (u : Pt ℤ) : trP X t u 0 = 0 := by
  funext e; simp [trP, YMFlow.Lib.Misc.matAct_zero]

theorem trP_atLink (X : Lie N) (t : ℝ) (u : Pt ℤ) (e : Link ℤ) (Y : Lie N) :
    trP X t u (atLink (YMFlow.Lib.Misc.tl u e) Y) = atLink e (matAct (phT X t u (midpt e)) Y) := by
  funext f
  simp only [trP, atLink, Pi.single_apply, YMFlow.Lib.Misc.shL_inj]
  split_ifs with h
  · subst h; rfl
  · exact YMFlow.Lib.Misc.matAct_zero _

theorem trP_sum (X : Lie N) (t : ℝ) (u : Pt ℤ) {k : ℕ} (y : Fin k → ℝ) (es : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) :
    trP X t u (0 + ∑ i, y i • atLink (YMFlow.Lib.Misc.tl u (es i)) (Ys i)) =
      0 + ∑ i, y i • atLink (es i) (matAct (phT X t u (midpt (es i))) (Ys i)) := by
  have hs : ∀ s : Finset (Fin k), trP X t u (∑ i ∈ s, y i • atLink (YMFlow.Lib.Misc.tl u (es i)) (Ys i)) =
      ∑ i ∈ s, y i • atLink (es i) (matAct (phT X t u (midpt (es i))) (Ys i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [trP_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, trP_add, trP_smul, trP_atLink, ih]
  rw [zero_add, zero_add, hs]

/-- **Translation covariance of the vertices**, exact in `t`. -/
theorem transDerivW_shift (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (u : Pt ℤ) {l : ℕ} [NeZero l]
    (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) :
    transDerivW W X t (fun m => YMFlow.Lib.Misc.tl u (es m)) Ys =
      transDerivW W X t es (fun m => matAct (phT X t u (midpt (es m))) (Ys m)) := by
  unfold transDerivW
  rw [← (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl (Finset (Link ℤ)))).tsum_eq]
  refine tsum_congr fun q => ?_
  simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id]
  unfold dirDeriv
  congr 2
  funext y
  have h := tTerm_shift W X t u q (0 + ∑ i, y i • atLink (YMFlow.Lib.Misc.tl u (es i)) (Ys i))
  rw [trP_sum] at h
  exact h

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- **`𝒟^{[n]}(e,x) = [tⁿ]𝒟(t)(e,x)`.** -/
theorem Dker0_eq (X : Lie N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) :
    Dker0 X n e x = tcM n (fun t => Dm X t e x) := by
  ext α β
  simp only [Dker0, Dker, tcM, YMFlow.Lib.Taylor.dirDeriv_zero', Dm_entry]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {ι κ μ : Type} [Fintype κ]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mem_Sx {x : Pt ℤ} {f : Link ℤ} (h : f.1 = x ∨ f.tgt = x) : f ∈ YMFlow.Lib.Misc.sL x := by
  rcases h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f.2, Finset.mem_univ _, by rw [← h]⟩)
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨f.2, Finset.mem_univ _, ?_⟩)
    rw [← h]
    simp [Link.tgt]

end YMFlow.Lib.Taylor
