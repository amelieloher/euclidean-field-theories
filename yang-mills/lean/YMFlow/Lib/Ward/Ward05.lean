module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic.NormNum.Prime
public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Table.Cert
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.Misc.Misc33
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04

/-!
# YMFlow.Lib.Ward.Ward05

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Cov`
- `YMFlow.M3.Proofs.Ward.DInv`
- `YMFlow.M3.Proofs.Ward.DLin`
- `YMFlow.M3.Proofs.Ward.Cell`
- `YMFlow.M3.Proofs.Ward.DTr`
- `YMFlow.M3.Proofs.TablePoint.Ghost`
- `YMFlow.M3.Proofs.Ward.DT`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward.VD.Cov

variable {F Gp : Type}
variable {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3} {U : F → F → T3} {su : F → Finset F}
  {V : Gp → Gp → T3} {sv : Gp → Finset Gp}

theorem Sig_inv (h : v.Ok) (hp : v.IsP G Nk) (hc : v.Cov U su V sv) (hcp : CovP U V G Nk) (i j : F) :
    act U su (fun i => act U su (v.Sig G Nk i) j) i = v.Sig G Nk i j := by
  have hF := h.hF
  have hG := h.hG
  have hSi := cc_dd (U := U) (su := su) hF hF h.S_dd
  have hEi := cc_dd (U := U) (su := su) hF hG h.E_dd
  have c3 : Itw U U (mm (cc U su v.S i) (mm G (cc U su v.S j))) (mm (v.S i) (mm G (v.S j))) :=
    Itw.comp1 hF hF hF hc.hU hc.hU hc.hU ((hSi i).ll hF hF) ((h.S_dd i).ll hF hF)
      ((hp.G_gg.mm_dd hF hF hF (hSi j)).gg hF hF) ((hp.G_gg.mm_dd hF hF hF (h.S_dd j)).gg hF hF) (hc.S i)
      (Itw.comp2 hF hF hF hc.hU hc.hU hc.hU hp.G_gg hp.G_gg ((hSi j).ll hF hF) ((h.S_dd j).ll hF hF) hcp.G (hc.S j))
  have c5 : Itw U V (mm (cc U su v.D1 i) (mm Nk (cc U su v.D1 j))) (mm (v.D1 i) (mm Nk (v.D1 j))) :=
    Itw.comp1 hF hG hG hc.hU hc.hV hc.hV ((hEi i).ll hF hG) ((h.E_dd i).ll hF hG)
      ((hp.N_gg.mm_dd hG hF hG (hEi j)).gg hG hG) ((hp.N_gg.mm_dd hG hF hG (h.E_dd j)).gg hG hG) (hc.E i)
      (Itw.comp2 hG hF hG hc.hV hc.hU hc.hV hp.N_gg hp.N_gg ((hEi j).ll hF hG) ((h.E_dd j).ll hF hG) hcp.N (hc.E j))
  have s1 : ∀ i, act U su (v.Sig G Nk i) j = act U su (v.W2 i) j +
      (1 / 2 : ℝ) • act U su (fun j => L G (v.V4 i j)) j -
      (1 / 2 : ℝ) • act U su (fun j => L G (mm (v.S i) (mm G (v.S j)))) j - act U su (fun j => L Nk (v.D2 i j)) j +
      act U su (fun j => L Nk (mm (v.D1 i) (mm Nk (v.D1 j)))) j := fun i => by
    show act U su (fun j => v.Sig G Nk i j) j = _
    unfold Sig
    rw [act_add, act_sub, act_sub, act_add, act_smul, act_smul]
  have s2 : (fun i => act U su (v.Sig G Nk i) j) = _ := funext s1
  rw [s2, act_add, act_sub, act_sub, act_add, act_smul, act_smul, hc.W2,
    act_L2 hF hF hp.G_gg h.V_dd, act_L2 hG hF hp.N_gg h.E2_dd, act_word hF hF hF hF hp.G_gg hp.G_gg h.S_dd h.S_dd,
    act_word hG hF hG hF hp.N_gg hp.N_gg h.E_dd h.E_dd,
    L_inv hF hF hc.hU hc.hU hp.G_gg hcp.G (cc_dd hF hF (fun i => cc_dd hF hF (h.V_dd i) j) i) (h.V_dd i j) (hc.V4 i j),
    L_inv hG hF hc.hV hc.hU hp.N_gg hcp.N (cc_dd hF hG (fun i => cc_dd hF hG (h.E2_dd i) j) i) (h.E2_dd i j)
      (hc.E2 i j),
    L_inv hF hF hc.hU hc.hU hp.G_gg hcp.G ((hSi i).sandwich hF hF hF hF hp.G_gg (hSi j))
      ((h.S_dd i).sandwich hF hF hF hF hp.G_gg (h.S_dd j)) c3,
    L_inv hG hF hc.hV hc.hU hp.N_gg hcp.N ((hEi i).sandwich hF hG hF hG hp.N_gg (hEi j))
      ((h.E_dd i).sandwich hF hG hF hG hp.N_gg (h.E_dd j)) c5]
  rfl

theorem Y_inv (h : v.Ok) (hp : v.IsP G Nk) (hc : v.Cov U su V sv) (hcp : CovP U V G Nk) (k : F) (φ : Gp) :
    act U su (fun k => act V sv (v.Y G Nk k) φ) k = v.Y G Nk k φ := by
  have hF := h.hF
  have hG := h.hG
  have hHi := cc_dd (U := U) (su := su) hF hG h.H_dd
  have hBi := cc_dd (U := V) (su := sv) hF hF h.B_dd
  have c1 : Itw U U (mm (cc U su v.H k) (mm Nk (cc V sv v.B φ))) (mm (v.H k) (mm Nk (v.B φ))) :=
    Itw.comp1 hF hG hF hc.hU hc.hV hc.hU ((hHi k).ll hF hG) ((h.H_dd k).ll hF hG)
      ((hp.N_gg.mm_dd hG hF hF (hBi φ)).gg hF hG) ((hp.N_gg.mm_dd hG hF hF (h.B_dd φ)).gg hF hG) (hc.H k)
      (Itw.comp2 hG hF hF hc.hV hc.hU hc.hU hp.N_gg hp.N_gg ((hBi φ).ll hF hF) ((h.B_dd φ).ll hF hF) hcp.N (hc.B φ))
  have s2 : (fun k => act V sv (v.Y G Nk k) φ) = fun k => act V sv (fun φ => L G (mm (v.H k) (mm Nk (v.B φ)))) φ -
      (1 / 2 : ℝ) • act V sv (fun φ => L G (v.DD2 k φ)) φ := funext fun k => by
    show act V sv (fun φ => v.Y G Nk k φ) φ = _
    unfold Y
    rw [act_sub, act_smul]
  rw [s2, act_sub, act_smul, act_L2 hF hF hp.G_gg h.DD2_dd, act_word hF hF hG hF hp.G_gg hp.N_gg h.H_dd h.B_dd,
    L_inv hF hF hc.hU hc.hU hp.G_gg hcp.G ((hHi k).sandwich hF hG hF hF hp.N_gg (hBi φ))
      ((h.H_dd k).sandwich hF hG hF hF hp.N_gg (h.B_dd φ)) c1,
    L_inv hF hF hc.hU hc.hU hp.G_gg hcp.G (cc_dd hF hF (fun k => cc_dd hF hF (h.DD2_dd k) φ) k) (h.DD2_dd k φ)
      (hc.DD2 k φ)]
  rfl

/-- `ΣU = UΣ`. -/
theorem Sig_itw (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hc : v.Cov U su V sv) (hcp : CovP U V G Nk) :
    Itw U U (v.Sig G Nk) (v.Sig G Nk) := by
  refine Itw.of_eq h.hF h.hF hc.hU hc.hU (hp.Sig_gg h hb) ?_
  funext i j
  rw [← act_act hc.hU.supp hc.hU.supp]
  exact hc.Sig_inv h hp hcp i j

/-- `𝒴V = U𝒴`. -/
theorem Y_itw (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hc : v.Cov U su V sv) (hcp : CovP U V G Nk) :
    Itw U V (v.Y G Nk) (v.Y G Nk) := by
  refine Itw.of_eq h.hF h.hG hc.hU hc.hV (hp.Y_gg h hb) ?_
  funext i j
  rw [← act_act hc.hU.supp hc.hV.supp]
  exact hc.Y_inv h hp hcp i j

end YMFlow.Lib.Ward.VD.Cov

namespace YMFlow.Lib.Ward

open Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem single_neg_apply (x y : Pt ℤ) (Z : Lie N) :
    (Pi.single (-x) Z : Pt ℤ → Lie N) y = (Pi.single x Z : Pt ℤ → Lie N) (-y) := by
  by_cases h : y = -x
  · subst h; simp
  · have h' : -y ≠ x := fun h'' => h (by rw [← h'', neg_neg])
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- **`Mk'(s) = U_e⁻¹ YMFlow.Lib.Taylor.Mk(s)⁻¹ U_e`.** -/
theorem Mk_linkInv (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (s : ℝ) (e : Link ℤ) :
    YMFlow.Lib.Taylor.Mk X t (-x) Z (YMFlow.Lib.Misc.invA A) s (YMFlow.Lib.Torus.flipLink e) = (magField X t e)⁻¹ * (YMFlow.Lib.Taylor.Mk X t x Z A s e)⁻¹ * magField X t e := by
  have hm : ∀ f, (magField X t (YMFlow.Lib.Torus.flipLink f))⁻¹ = magField X t f := fun f => by
    have := congrFun (YMFlow.Lib.Resolvent.pull_magField X t) f
    rwa [YMFlow.Lib.Resolvent.invSym_pull] at this
  have hT : expMul (YMFlow.Lib.Taylor.trA X t (YMFlow.Lib.Misc.invA A)) (magField X t) (YMFlow.Lib.Torus.flipLink e) =
      (expMul (YMFlow.Lib.Taylor.trA X t A) (magField X t) e)⁻¹ := by
    rw [← YMFlow.Lib.Taylor.transField_eq, ← YMFlow.Lib.Taylor.transField_eq, ← YMFlow.Lib.Misc.pull_transField, YMFlow.Lib.Resolvent.invSym_pull, YMFlow.Lib.Resolvent.linkInv_linkInv]
  have h1 : (YMFlow.Lib.Torus.flipLink e).1 = -e.tgt := by simp only [YMFlow.Lib.Torus.flipLink, Link.tgt]; abel
  have h2 : (YMFlow.Lib.Torus.flipLink e).tgt = -e.1 := by simp only [YMFlow.Lib.Torus.flipLink, Link.tgt]; abel
  unfold YMFlow.Lib.Taylor.Mk gaugeAct
  dsimp only
  rw [hT, h1, h2, single_neg_apply, single_neg_apply, neg_neg, neg_neg, hm e]
  group

theorem continuousAt_logSU : ContinuousAt (logSU : SU N → Lie N) 1 := by
  have h : ContinuousAt (YMFlow.Lib.Taylor.logM N) ((1 : SU N) : YMFlow.Lib.SUChart.Mat N) :=
    (YMFlow.Lib.Taylor.eventually_contDiffAt_logM (N := N)).self_of_nhds.continuousAt
  exact h.comp continuous_subtype_val.continuousAt

theorem tendsto_logSU : Tendsto (logSU : SU N → Lie N) (𝓝 1) (𝓝 0) := by
  have := continuousAt_logSU (N := N)
  rwa [ContinuousAt, YMFlow.Lib.SUChart.logSU_one] at this

theorem eventually_expSU_logSU' : ∀ᶠ V in 𝓝 (1 : SU N), expSU (logSU V) = V := by
  have h2 : Tendsto (fun V : SU N => ((V : SU N) : YMFlow.Lib.SUChart.Mat N)) (𝓝 1) (𝓝 (1 : YMFlow.Lib.SUChart.Mat N)) :=
    continuous_subtype_val.tendsto (1 : SU N)
  filter_upwards [h2.eventually YMFlow.Lib.Taylor.eventually_expSU_logSU] with V hV
  exact hV V.2

/-- `Ad(g)` as a continuous linear equivalence. -/
def adCLE (g : SU N) : Lie N ≃L[ℝ] Lie N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := adSU g
      map_add' := YMFlow.Lib.SUChart.adSU_add g
      map_smul' := YMFlow.Lib.SUChart.adSU_smul g
      invFun := adSU g⁻¹
      left_inv := fun Y => by simp only [← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel, YMFlow.Lib.SUChart.adSU_one]
      right_inv := fun Y => by simp only [← YMFlow.Lib.SUChart.adSU_mul, mul_inv_cancel, YMFlow.Lib.SUChart.adSU_one] }

theorem adCLE_apply (g : SU N) (Y : Lie N) : adCLE g Y = adSU g Y := rfl

theorem eventually_logSU_conj_inv (g : SU N) :
    ∀ᶠ V in 𝓝 (1 : SU N), logSU (g⁻¹ * V⁻¹ * g) = adSU g⁻¹ (-logSU V) := by
  have hc : Tendsto (fun V : SU N => adSU g⁻¹ (-logSU V)) (𝓝 1) (𝓝 0) := by
    have := ((adCLE g⁻¹).continuous.comp continuous_neg).tendsto 0
    simp only [Function.comp_apply, neg_zero, map_zero] at this
    exact this.comp tendsto_logSU
  filter_upwards [eventually_expSU_logSU', hc.eventually YMFlow.Lib.SUChart.eventually_logSU_expSU] with V hV h2
  have e : g⁻¹ * V⁻¹ * g = expSU (adSU g⁻¹ (-logSU V)) := by
    rw [YMFlow.Lib.SUChart.expSU_adSU, YMFlow.Lib.SUChart.expSU_neg, hV, inv_inv]
  rw [e, h2]

/-- `deriv (e ∘ f) = e (deriv f)` for a continuous linear equivalence. -/
theorem deriv_cle_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (f : ℝ → E) (x : ℝ) :
    deriv (fun s => L (f s)) x = L (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (L.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hLf : ¬DifferentiableAt ℝ (fun s => L (f s)) x := fun h => hf (by
      have := L.symm.differentiableAt.comp x h
      simpa [Function.comp_def] using this)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hLf, map_zero]

theorem Upsilon_linkInv_Ex (X : Lie N) (t : ℝ) (e : Link ℤ) :
    Upsilon X t (midpt (YMFlow.Lib.Torus.flipLink e)) (ptR (YMFlow.Lib.Torus.flipLink e).1) * YMFlow.Lib.SUChart.Ex X (-(t * YMFlow.Lib.Laplace.th1 e)) =
      Upsilon X t (midpt e) (ptR e.1) := by
  have h := congrArg Matrix.transpose (YMFlow.Lib.Misc.Ex_psiL_Upsilon X t e)
  rw [Matrix.transpose_mul, YMFlow.Lib.Misc.Upsilon_transpose, YMFlow.Lib.Misc.Upsilon_transpose, YMFlow.Lib.SUChart.Ex_transpose] at h
  exact h

theorem continuous_Mk (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (B : Field ℤ (Lie N)) (e : Link ℤ) :
    Continuous fun q : ℝ × ℝ => YMFlow.Lib.Taylor.Mk X t x Z (q.1 • B) q.2 e := by
  refine continuous_induced_rng.2 ?_
  have h : (fun q : ℝ × ℝ => ((YMFlow.Lib.Taylor.Mk X t x Z (q.1 • B) q.2 e : SU N) : YMFlow.Lib.SUChart.Mat N)) = fun q =>
      NormedSpace.exp (q.2 • -((Pi.single x Z : Pt ℤ → Lie N) e.1).mat) *
        (NormedSpace.exp (q.1 • (YMFlow.Lib.Taylor.trA X t B e).mat) * ((magField X t e : SU N) : YMFlow.Lib.SUChart.Mat N)) *
        NormedSpace.exp (q.2 • ((Pi.single x Z : Pt ℤ → Lie N) e.tgt).mat) *
          star ((magField X t e : SU N) : YMFlow.Lib.SUChart.Mat N) := by
    funext q
    rw [YMFlow.Lib.Taylor.Mk_val, YMFlow.Lib.Taylor.trA_smul]
    rfl
  show Continuous fun q : ℝ × ℝ => ((YMFlow.Lib.Taylor.Mk X t x Z (q.1 • B) q.2 e : SU N) : YMFlow.Lib.SUChart.Mat N)
  rw [h]
  have hc : ∀ B' : YMFlow.Lib.SUChart.Mat N, Continuous fun r : ℝ => NormedSpace.exp (r • B') := fun B' =>
    (YMFlow.Lib.SUChart.contDiff_exp_mat (n := 0)).continuous.comp (continuous_id.smul continuous_const)
  exact ((((hc _).comp continuous_snd).mul (((hc _).comp continuous_fst).mul continuous_const)).mul
    ((hc _).comp continuous_snd)).mul continuous_const

theorem Mk_zero_zero (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (B : Field ℤ (Lie N)) (e : Link ℤ) :
    YMFlow.Lib.Taylor.Mk X t x Z ((0 : ℝ) • B) 0 e = 1 := by
  rw [YMFlow.Lib.Taylor.Mk_zero, zero_smul]
  simp [YMFlow.Lib.Taylor.trA, YMFlow.Lib.Misc.matAct_zero, YMFlow.Lib.SUChart.expSU_zero']

/-- **`(𝒟(A^ι)φ(-·))_{ιe} = -(𝒟(A)φ)_e`** on the line `A = rB` near `r = 0`. -/
theorem transDA_linkInv (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (B : Field ℤ (Lie N)) (e : Link ℤ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), transDA X t (YMFlow.Lib.Misc.invA (r • B)) (Pi.single (-x) Z) (YMFlow.Lib.Torus.flipLink e) =
      -transDA X t (r • B) (Pi.single x Z) e := by
  set g := magField X t e
  have hP := eventually_logSU_conj_inv g
  have hcont := continuous_Mk X t x Z B e
  have h0 : YMFlow.Lib.Taylor.Mk X t x Z ((0 : ℝ) • B) 0 e = 1 := Mk_zero_zero X t x Z B e
  have hq : ∀ᶠ q : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), logSU (g⁻¹ * (YMFlow.Lib.Taylor.Mk X t x Z (q.1 • B) q.2 e)⁻¹ * g) =
      adSU g⁻¹ (-logSU (YMFlow.Lib.Taylor.Mk X t x Z (q.1 • B) q.2 e)) := by
    have ht := hcont.tendsto ((0 : ℝ), (0 : ℝ))
    rw [h0] at ht
    exact (ht.eventually hP :)
  rw [nhds_prod_eq] at hq
  filter_upwards [hq.curry] with r hr
  rw [YMFlow.Lib.Taylor.transDA_eq, YMFlow.Lib.Taylor.transDA_eq]
  have hd : deriv (fun s => logSU (YMFlow.Lib.Taylor.Mk X t (-x) Z (YMFlow.Lib.Misc.invA (r • B)) s (YMFlow.Lib.Torus.flipLink e))) 0 =
      -adSU g⁻¹ (deriv (fun s => logSU (YMFlow.Lib.Taylor.Mk X t x Z (r • B) s e)) 0) := by
    have hev : (fun s => logSU (YMFlow.Lib.Taylor.Mk X t (-x) Z (YMFlow.Lib.Misc.invA (r • B)) s (YMFlow.Lib.Torus.flipLink e))) =ᶠ[𝓝 0]
        fun s => adCLE g⁻¹ (-logSU (YMFlow.Lib.Taylor.Mk X t x Z (r • B) s e)) := by
      filter_upwards [hr] with s hs
      rw [Mk_linkInv, adCLE_apply]
      exact hs
    rw [hev.deriv_eq, deriv_cle_comp, deriv.fun_neg, adCLE_apply, YMFlow.Lib.SUChart.adSU_neg]
  rw [hd, YMFlow.Lib.SUChart.matAct_neg, show g⁻¹ = expSU ((-(t * YMFlow.Lib.Laplace.th1 e)) • X) by
    rw [show g = magField X t e from rfl, YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.SUChart.expSU_inv], YMFlow.Lib.SUChart.adSU_expSU_eq, ← YMFlow.Lib.SUChart.matAct_mul,
    Upsilon_linkInv_Ex]

theorem dirDeriv_linkInv (X : Lie N) (t : ℝ) (e' : Link ℤ) (Y : Lie N) (e : Link ℤ) (x : Pt ℤ)
    (Z : Lie N) (γ : LieIdx N) :
    dirDeriv (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single (-x) Z) (YMFlow.Lib.Torus.flipLink e))) 0
        (fun _ : Fin 1 => YMFlow.Lib.Torus.flipLink e') (fun _ => Y) =
      dirDeriv (fun A => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) e)) 0 (fun _ : Fin 1 => e') (fun _ => Y) := by
  set F := fun A : Field ℤ (Lie N) => inner ℝ (lieBasis N γ) (transDA X t A (Pi.single x Z) e)
  have hsm : YMFlow.Lib.Taylor.SmL (([] : List (Link ℤ × Lie N)).length + 1) F 0 [(e', Y)] := YMFlow.Lib.Taylor.D_SmL X t x Z e γ _ _
  have hd := YMFlow.Lib.Taylor.hasDerivAt_dD_cons F 0 (e', Y) [] hsm
  simp only [YMFlow.Lib.Taylor.dD_nil, zero_add] at hd
  change HasDerivAt (fun r : ℝ => F (r • atLink e' Y)) (YMFlow.Lib.Taylor.dD F 0 [(e', Y)]) 0 at hd
  have hd2 : HasDerivAt (fun r : ℝ => -F ((-r) • atLink e' Y)) (YMFlow.Lib.Taylor.dD F 0 [(e', Y)]) 0 := by
    have h4 := (HasDerivAt.scomp_of_eq (0 : ℝ) hd (hasDerivAt_neg (0 : ℝ)) (by simp)).neg
    refine (h4.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp [Function.comp_def]
  have hev : (fun r : ℝ => inner ℝ (lieBasis N γ) (transDA X t (0 + r • atLink (YMFlow.Lib.Torus.flipLink e') Y) (Pi.single (-x) Z) (YMFlow.Lib.Torus.flipLink e)))
      =ᶠ[𝓝 0] fun r => -F ((-r) • atLink e' Y) := by
    filter_upwards [transDA_linkInv X t x Z (atLink e' (-Y)) e] with r hr
    have h1 : YMFlow.Lib.Misc.invA (r • atLink e' (-Y)) = 0 + r • atLink (YMFlow.Lib.Torus.flipLink e') Y := by
      rw [YMFlow.Lib.Misc.invA_smul, YMFlow.Lib.Misc.invA_atLink, neg_neg, zero_add]
    have h2 : r • atLink e' (-Y) = (-r) • atLink e' Y := by
      rw [show atLink e' (-Y) = -atLink e' Y by simp [atLink, Pi.single_neg], smul_neg, neg_smul]
    rw [← h1, hr, h2, inner_neg_right]
  rw [dirDeriv_one _ _ _ _ (hd2.congr_of_eventuallyEq hev), dirDeriv_one _ _ _ _ (by simpa using hd)]

/-- **`𝒟_{ιi}(ιe,-x) = 𝒟_i(e,x)`** at every order in `t`. -/
theorem Dker_linkInv (X : Lie N) (e' : Link ℤ) (γ : LieIdx N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ)
    (α β : LieIdx N) :
    Dker X ![((YMFlow.Lib.Torus.flipLink e', γ) : FLab N)] n (YMFlow.Lib.Torus.flipLink e) (-x) α β = Dker X ![((e', γ) : FLab N)] n e x α β := by
  unfold Dker
  refine congrArg (taylorCoeff (n : ℕ)) (funext fun t => ?_)
  simp only [Matrix.cons_val_fin_one]
  exact dirDeriv_linkInv X t e' _ e x _ α

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The derivative in `s` of the matrix under the `log`. -/
def DM (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (Y : Lie N) : YMFlow.Lib.SUChart.Mat N :=
  -((Pi.single x Z : Pt ℤ → Lie N) k.1).mat * (NormedSpace.exp Y.mat * ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)) *
      star ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N) +
    NormedSpace.exp Y.mat * ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N) * ((Pi.single x Z : Pt ℤ → Lie N) k.tgt).mat *
      star ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

/-- A fundamental domain, closed under the colours, of the action `sh` of a group on the sites. -/
structure IsCell {A Fs I C : Type} (C0 : Type) [AddCommGroup A] (sh : A → Fs → Fs) (cell : C → Fs × I)
    (c0 : C0 → Fs) (e : C ≃ C0 × I) : Prop where
  cell_eq : ∀ c, cell c = (c0 (e c).1, (e c).2)
  bij : Function.Bijective fun p : A × C0 => sh p.1 (c0 p.2)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Sm

variable {A Fs Gs : Type} {C0 D0 : Type} [Fintype C0] [Fintype D0] [AddCommGroup A] {sh : A → Fs → Fs}
  {sg : A → Gs → Gs} {c0 : C0 → Fs} {d0 : D0 → Gs}

theorem tsum_fin {ι κ : Type} [Fintype κ] {f : ι → κ → T3} (h : ∀ k, Sm fun i => f i k) :
    ∑' i, ∑ k, f i k = ∑ k, ∑' i, f i k :=
  Summable.tsum_finsetSum fun k _ => (h k).summable

end YMFlow.Lib.Ward.Sm

namespace YMFlow.Lib.Ward

variable {A Fs Gs : Type} {C0 D0 : Type} [Fintype C0] [Fintype D0] [AddCommGroup A] {sh : A → Fs → Fs}
  {sg : A → Gs → Gs} {c0 : C0 → Fs} {d0 : D0 → Gs}

/-- The exchange of the cell label for an invariant density. -/
theorem cell_swap (hc : Function.Bijective fun p : A × C0 => sh p.1 (c0 p.2))
    (hd : Function.Bijective fun p : A × D0 => sg p.1 (d0 p.2)) (hsh : ∀ u s, sh (-u) (sh u s) = s)
    (hsg : ∀ u s, sg (-u) (sg u s) = s) {g : Fs → Gs → T3} (hg : ∀ u s s', g (sh u s) (sg u s') = g s s')
    (h1 : ∀ s, Sm (g s)) (h2 : ∀ s', Sm fun s => g s s') :
    ∑ c, ∑' s', g (c0 c) s' = ∑ d, ∑' s, g s (d0 d) := by
  have e1 : ∀ c, ∑' s', g (c0 c) s' = ∑ d, ∑' u, g (sh (-u) (c0 c)) (d0 d) := fun c => by
    have q := (Equiv.ofBijective _ hd).tsum_eq (g (c0 c))
    rw [← q]
    have k1 : ∀ p : A × D0, g (c0 c) (sg p.1 (d0 p.2)) = g (sh (-p.1) (c0 c)) (d0 p.2) := fun p => by
      rw [← hg (-p.1), hsg]
    have hs : Sm fun p : A × D0 => g (c0 c) (sg p.1 (d0 p.2)) := (h1 (c0 c)).comp_inj hd.1
    show ∑' p : A × D0, g (c0 c) (sg p.1 (d0 p.2)) = _
    rw [hs.tsum_prod]
    simp only [tsum_fintype]
    rw [Sm.tsum_fin fun d => hs.snd d]
    exact Finset.sum_congr rfl fun d _ => tsum_congr fun u => k1 (u, d)
  have e2 : ∀ d, ∑' s, g s (d0 d) = ∑ c, ∑' u, g (sh u (c0 c)) (d0 d) := fun d => by
    have q := (Equiv.ofBijective _ hc).tsum_eq fun s => g s (d0 d)
    rw [← q]
    have hs : Sm fun p : A × C0 => g (sh p.1 (c0 p.2)) (d0 d) := (h2 (d0 d)).comp_inj hc.1
    show ∑' p : A × C0, g (sh p.1 (c0 p.2)) (d0 d) = _
    rw [hs.tsum_prod]
    simp only [tsum_fintype]
    exact Sm.tsum_fin fun c => hs.snd c
  simp only [e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  have := hsh
  exact (Equiv.neg A).tsum_eq fun u => g (sh u (c0 c)) (d0 d)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {Fs I : Type} [Fintype I]

open Classical in
/-- The translation matrix: the block `R_s` from the site `s` to the site `sh s`. -/
def Um (sh : Fs → Fs) (R : Fs → Matrix I I T3) : Fs × I → Fs × I → T3 := fun p q =>
  if p.1 = sh q.1 then R q.1 p.2 q.2 else 0

open Classical in
/-- The support of a column of `Um`. -/
def Us (sh : Fs → Fs) (q : Fs × I) : Finset (Fs × I) := Finset.univ.image fun a : I => (sh q.1, a)

theorem Um_supp (sh : Fs → Fs) (R : Fs → Matrix I I T3) (i i' : Fs × I) (h : i' ∉ Us sh i) : Um sh R i' i = 0 := by
  unfold Um
  rw [if_neg]
  intro h1
  refine h ?_
  classical
  unfold Us
  rw [Finset.mem_image]
  exact ⟨i'.2, Finset.mem_univ _, by rw [← h1]⟩

theorem I3_same {α : Type} {_ : DecidableEq α} (a : α) : (I3 a a : T3) = 1 := if_pos rfl

theorem I3_ne {α : Type} {_ : DecidableEq α} {a b : α} (h : a ≠ b) : (I3 a b : T3) = 0 := if_neg h

theorem Us_sum (sh : Fs → Fs) (q : Fs × I) (f : Fs × I → T3) : ∑ p ∈ Us sh q, f p = ∑ a, f (sh q.1, a) := by
  classical
  unfold Us
  rw [Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 h).2]

omit [Fintype I] in
theorem Um_same (sh : Fs → Fs) (R : Fs → Matrix I I T3) (s : Fs) (a b : I) : Um sh R (sh s, a) (s, b) = R s a b :=
  if_pos rfl

omit [Fintype I] in
theorem Um_off (sh : Fs → Fs) (R : Fs → Matrix I I T3) (p q : Fs × I) (h : p.1 ≠ sh q.1) : Um sh R p q = 0 :=
  if_neg h

theorem act_Um (sh : Fs → Fs) (R : Fs → Matrix I I T3) (f : Fs × I → T3) (q : Fs × I) :
    act (Um sh R) (Us sh) f q = ∑ a, R q.1 a q.2 * f (sh q.1, a) := by
  unfold act
  rw [Us_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [show q = (q.1, q.2) from rfl, Um_same]

theorem tsum_site {f : Fs × I → T3} (s : Fs) (h : ∀ p : Fs × I, p.1 ≠ s → f p = 0) : ∑' p, f p = ∑ a, f (s, a) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image fun a : I => (s, a)), Finset.sum_image fun a _ b _ h =>
    (Prod.ext_iff.1 h).2]
  intro p hp
  refine h p fun h1 => hp ?_
  rw [Finset.mem_image]
  exact ⟨p.2, Finset.mem_univ _, by rw [← h1]⟩

/-- `(A V)(p,(s',b)) = Σ_{b'} A(p,(sh s',b')) R_{s'}(b',b)`. -/
theorem mm_Um {α : Type} (sh : Fs → Fs) (R : Fs → Matrix I I T3) (A : α → Fs × I → T3) (p : α) (q : Fs × I) :
    mm A (Um sh R) p q = ∑ b, A p (sh q.1, b) * R q.1 b q.2 := by
  show ∑' r, A p r * Um sh R r q = _
  rw [tsum_site (sh q.1) fun r hr => by
    rw [Um_off sh R r q hr, mul_zero]]
  exact Finset.sum_congr rfl fun b _ => by rw [show q = (q.1, q.2) from rfl, Um_same]

/-- `(U A)((sh s,a),q) = Σ_{a'} R_s(a,a')A((s,a'),q)`. -/
theorem Um_mm {α : Type} {sh : Fs → Fs} (hi : Function.Injective sh) (R : Fs → Matrix I I T3)
    (A : Fs × I → α → T3) (s : Fs) (a : I) (q : α) :
    mm (Um sh R) A (sh s, a) q = ∑ a', R s a a' * A (s, a') q := by
  show ∑' r, Um sh R (sh s, a) r * A r q = _
  rw [tsum_site s fun r hr => by
    rw [Um_off sh R _ r fun h => hr (hi h).symm, zero_mul]]
  exact Finset.sum_congr rfl fun b _ => by rw [Um_same]

/-- The matrices of the translations are orthogonal. -/
theorem Um_ort [DecidableEq I] {w : Fs × I → ℝ} {sh : Fs → Fs} (hsh : Function.Bijective sh) {R : Fs → Matrix I I T3}
    (hl : ∀ s, (R s).transpose * R s = 1) {C : ℝ} {m : ℕ} (hw : IsWt w) (hC : 1 ≤ C)
    (h1 : ∀ s a b, w (sh s, a) ≤ C * w (s, b)) (h2 : ∀ s a b, w (s, b) ≤ C * w (sh s, a))
    (h3 : ∀ s a b, n3 (R s a b) ≤ C * w (s, b) ^ m) : Ort w (Um sh R) (Us sh) := by
  have hr : ∀ s, R s * (R s).transpose = 1 := fun s => mul_eq_one_comm.1 (hl s)
  have hC0 : 0 ≤ C := by linarith
  have k : ∀ p q, n3 (Um sh R p q) ≠ 0 → p.1 = sh q.1 := fun p q h => by
    by_contra h'
    exact h (by unfold Um; rw [if_neg h', n3_zero])
  have b0 : ∀ p q, p.1 = sh q.1 → n3 (Um sh R p q) ≤ C * w q ^ m ∧ w p ≤ C * w q ∧ w q ≤ C * w p := by
    rintro ⟨p, a⟩ ⟨q, b⟩ (h : p = sh q)
    subst h
    rw [Um_same]
    exact ⟨h3 q a b, h1 q a b, h2 q a b⟩
  refine ⟨⟨fun K => ⟨m + K, C ^ (m + 1) * C ^ K * 1, by positivity, fun p q => ?_⟩, fun K => ⟨m + K, C * C ^ K, by positivity,
    fun q p => ?_⟩⟩, ?_, ?_, Um_supp sh R⟩
  · show n3 (Um sh R p q) * w q ^ K ≤ C ^ (m + 1) * C ^ K * 1 * w p ^ (m + K)
    by_cases hpq : p.1 = sh q.1
    · obtain ⟨a1, a2, a3⟩ := b0 p q hpq
      have hq := (hw.pos q).le
      calc n3 (Um sh R p q) * w q ^ K ≤ C * w q ^ m * w q ^ K := mul_le_mul_of_nonneg_right a1 (hw.pow_pos q K).le
        _ = C * w q ^ (m + K) := by ring
        _ ≤ C * (C * w p) ^ (m + K) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq a3 _) hC0
        _ = _ := by ring
    · rw [Um_off sh R p q hpq, n3_zero, zero_mul]
      exact mul_nonneg (by positivity) (hw.pow_pos p _).le
  · show n3 (Um sh R p q) * w p ^ K ≤ C * C ^ K * w q ^ (m + K)
    by_cases hpq : p.1 = sh q.1
    · obtain ⟨a1, a2, a3⟩ := b0 p q hpq
      calc n3 (Um sh R p q) * w p ^ K ≤ C * w q ^ m * (C * w q) ^ K :=
            mul_le_mul a1 (pow_le_pow_left₀ (hw.pos p).le a2 _) (hw.pow_pos p K).le
              (mul_nonneg hC0 (hw.pow_pos q m).le)
        _ = _ := by ring
    · rw [Um_off sh R p q hpq, n3_zero, zero_mul]
      exact mul_nonneg (by positivity) (hw.pow_pos q _).le
  · funext q q'
    rw [mm_Um]
    show ∑ b, Um sh R (sh q'.1, b) q * R q'.1 b q'.2 = _
    by_cases h : q.1 = q'.1
    · obtain ⟨s, a⟩ := q
      obtain ⟨s', b⟩ := q'
      obtain rfl : s = s' := h
      have e := congrFun (congrFun (hl s) a) b
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      refine ((Finset.sum_congr rfl fun c _ => by rw [Um_same]; rfl).trans e).trans ?_
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, I3_same]
      · rw [if_neg hab, I3_ne fun h => hab (Prod.ext_iff.1 h).2]
    · rw [I3_ne fun h' => h (by rw [h'])]
      exact Finset.sum_eq_zero fun c _ => by rw [Um_off sh R _ _ fun h' => h (hsh.1 h'.symm), zero_mul]
  · funext p p'
    obtain ⟨p, a⟩ := p
    obtain ⟨p', b⟩ := p'
    obtain ⟨s, rfl⟩ := hsh.2 p
    obtain ⟨s', rfl⟩ := hsh.2 p'
    rw [Um_mm hsh.1]
    show ∑ c, R s a c * Um sh R (sh s', b) (s, c) = _
    by_cases h : s = s'
    · subst h
      have e := congrFun (congrFun (hr s) a) b
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      refine ((Finset.sum_congr rfl fun c _ => by rw [Um_same]; rfl).trans e).trans ?_
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, I3_same]
      · rw [if_neg hab, I3_ne fun h => hab (Prod.ext_iff.1 h).2]
    · rw [I3_ne fun h' => h (hsh.1 (Prod.ext_iff.1 h').1)]
      exact Finset.sum_eq_zero fun c _ => by rw [Um_off sh R _ _ fun h' => h (hsh.1 h'.symm), mul_zero]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {Fs Gs I : Type} [Fintype I] [DecidableEq I]

/-- The block of a kernel at two sites. -/
def blk (A : Fs × I → Gs × I → T3) (s : Fs) (s' : Gs) : Matrix I I T3 := fun a b => A (s, a) (s', b)

/-- The colour-traced density of `AB`. -/
def dens (A : Fs × I → Gs × I → T3) (B : Gs × I → Fs × I → T3) (s : Fs) (s' : Gs) : T3 :=
  ∑ a, ∑ b, A (s, a) (s', b) * B (s', b) (s, a)

omit [DecidableEq I] in
theorem dens_eq (A : Fs × I → Gs × I → T3) (B : Gs × I → Fs × I → T3) (s : Fs) (s' : Gs) :
    dens A B s s' = (blk A s s' * blk B s' s).trace := rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Itw

variable {Fs Gs I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The block form of the covariance. -/
theorem blk {sh : Fs → Fs} {sg : Gs → Gs} (hsh : Function.Injective sh) {R : Fs → Matrix I I T3}
    {R' : Gs → Matrix I I T3} {A' A : Fs × I → Gs × I → T3} (h : Itw (Um sh R) (Um sg R') A' A) (s : Fs) (s' : Gs) :
    YMFlow.Lib.Ward.blk A' (sh s) (sg s') * R' s' = R s * YMFlow.Lib.Ward.blk A s s' := by
  funext a b
  have h1 := congrFun (congrFun h (sh s, a)) (s', b)
  rw [mm_Um, Um_mm hsh] at h1
  exact h1

end YMFlow.Lib.Ward.Itw

namespace YMFlow.Lib.Ward

variable {Fs Gs I : Type} [Fintype I] [DecidableEq I]

/-- **The density of a product of covariant kernels is invariant.** -/
theorem dens_inv {sh : Fs → Fs} {sg : Gs → Gs} (hsh : Function.Injective sh) (hsg : Function.Injective sg)
    {R : Fs → Matrix I I T3} {R' : Gs → Matrix I I T3} (hl : ∀ s, (R s).transpose * R s = 1)
    (hl' : ∀ s, (R' s).transpose * R' s = 1) {A : Fs × I → Gs × I → T3} {B : Gs × I → Fs × I → T3}
    (h : Itw (Um sh R) (Um sg R') A A) (h' : Itw (Um sg R') (Um sh R) B B) (s : Fs) (s' : Gs) :
    dens A B (sh s) (sg s') = dens A B s s' := by
  have hr := mul_eq_one_comm.1 (hl s)
  have hr' := mul_eq_one_comm.1 (hl' s')
  have e1 : Ward.blk A (sh s) (sg s') = R s * Ward.blk A s s' * (R' s').transpose := by
    rw [← h.blk hsh, Matrix.mul_assoc, hr', Matrix.mul_one]
  have e2 : Ward.blk B (sg s') (sh s) = R' s' * Ward.blk B s' s * (R s).transpose := by
    rw [← h'.blk hsg, Matrix.mul_assoc, hr, Matrix.mul_one]
  rw [dens_eq, dens_eq, e1, e2]
  calc (R s * Ward.blk A s s' * (R' s').transpose * (R' s' * Ward.blk B s' s * (R s).transpose)).trace
      = (R s * (Ward.blk A s s' * ((R' s').transpose * R' s') * Ward.blk B s' s * (R s).transpose)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Ward.blk A s s' * Ward.blk B s' s * ((R s).transpose * R s)).trace := by
        rw [hl', Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by rw [hl, Matrix.mul_one]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The gauge transformation of the magnetic translation by `u`. -/
abbrev gU (X : Lie N) (t : ℝ) (u : Pt ℤ) : Gauge ℤ N := YMFlow.Lib.SUChart.gaugeG X (-(t * (u 0 : ℝ))) 0

theorem Upsilon_shift_Ex (X : Lie N) (t : ℝ) (u : Pt ℤ) (f : Link ℤ) :
    Upsilon X t (midpt (YMFlow.Lib.Misc.tl u f)) (ptR (YMFlow.Lib.Misc.tl u f).1) * YMFlow.Lib.SUChart.Ex X (-(t * (u 0 : ℝ)) * (f.1 1 : ℝ) + 0) =
      (YMFlow.Lib.Taylor.phT X t u (midpt f)).transpose * Upsilon X t (midpt f) (ptR f.1) := by
  rw [← YMFlow.Lib.Misc.Upsilon_transpose X t (ptR (YMFlow.Lib.Misc.tl u f).1) (midpt (YMFlow.Lib.Misc.tl u f)), ← YMFlow.Lib.Taylor.Ex_conj_Upsilon, Matrix.transpose_mul,
    Matrix.transpose_mul, YMFlow.Lib.Misc.Upsilon_transpose, YMFlow.Lib.SUChart.Ex_transpose, Matrix.mul_assoc, Matrix.mul_assoc, YMFlow.Lib.SUChart.Ex_neg_mul,
    Matrix.mul_one]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open YMFlow YMFlow.M3.Table
open scoped ContDiff
variable {N : ℕ} {χ : ℝ → ℝ} {R : ℝ} {x : Dir → ℝ}

theorem esq_neg (y : Dir → ℝ) : esq (-y) = esq y := by simp [esq]

theorem perpV_neg (y : Dir → ℝ) : perpV (-y) = -perpV y := by simp [perpV, Matrix.mulVec_neg]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The derivatives in the second variable at `0` of a function smooth at `(0,0)` are smooth in the first. -/
theorem contDiffAt_iter_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × E → ℝ}
    (hG : ∀ n : ℕ, ContDiffAt ℝ n G (0, 0)) (m n : ℕ) (v : Fin m → E) :
    ContDiffAt ℝ n (fun t => iteratedFDeriv ℝ m (fun y => G (t, y)) 0 v) 0 := by
  have hc : Continuous fun t : ℝ => (t, (0 : E)) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ m G (t, 0) :=
    hc.continuousAt.eventually ((hG m).eventually (by simp))
  have heq : (fun t => iteratedFDeriv ℝ m (fun y => G (t, y)) 0 v) =ᶠ[𝓝 0]
      fun t => YMFlow.Lib.Taylor.evalL (fun i => ((0 : ℝ), v i)) (iteratedFDeriv ℝ m G (t, 0)) := by
    filter_upwards [hev] with t ht
    have hfun : (fun y => G (t, y)) = fun y => G ((t, 0) + ContinuousLinearMap.inr ℝ ℝ E y) := by
      funext y; congr 1; ext <;> simp
    have ht' : ContDiffAt ℝ m G ((t, 0) + ContinuousLinearMap.inr ℝ ℝ E 0) := by simpa using ht
    rw [hfun, YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine' _ ht', YMFlow.Lib.Taylor.evalL_apply]
    simp
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hD : ContDiffAt ℝ n (iteratedFDeriv ℝ m G) (0, 0) :=
    (hG (n + m)).iteratedFDeriv_right (by push_cast; exact le_rfl)
  have hcd : ContDiff ℝ n fun t : ℝ => (t, (0 : E)) := by fun_prop
  exact (YMFlow.Lib.Taylor.evalL _).contDiff.contDiffAt.comp (0 : ℝ) (hD.comp (0 : ℝ) hcd.contDiffAt)

/-- `U^{(t)}_k` as a matrix. -/
def Mt (X : Lie N) (k : Link ℤ) (t : ℝ) : YMFlow.Lib.SUChart.Mat N := ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)

theorem contDiff_Mt (X : Lie N) (k : Link ℤ) : ContDiff ℝ ⊤ (Mt X k) := by
  by_cases hk : k.2 = 1
  · have : Mt X k = fun t => NormedSpace.exp (t • ((k.1 0 : ℝ) • X).mat) := by
      funext t
      simp only [Mt, magField, hk, if_true, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.mat_smul, smul_smul]
    rw [this]
    exact YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_id.smul contDiff_const)
  · have : Mt X k = fun _ => 1 := by
      funext t
      simp [Mt, magField, hk]
    rw [this]
    exact contDiff_const

theorem star_Mt (X : Lie N) (k : Link ℤ) (t : ℝ) : star (Mt X k t) = Mt X k (-t) := by
  unfold Mt
  rw [← YMFlow.Lib.SUChart.coe_inv_SU]
  congr 1
  unfold magField
  split_ifs
  · rw [YMFlow.Lib.SUChart.expSU_inv]; congr 2; ring
  · simp

theorem Mt_zero (X : Lie N) (k : Link ℤ) : Mt X k 0 = 1 := by
  unfold Mt magField
  split_ifs
  · rw [zero_mul, YMFlow.Lib.SUChart.expSU_smul_zero]; rfl
  · rfl

/-- The matrix under the logarithm of `𝒟(A)φ` at `k`, as a function of `(t, s, Y)`. -/
def MYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (q : ℝ × ℝ × Lie N) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp (q.2.1 • -((Pi.single x Z : Pt ℤ → Lie N) k.1).mat) * (NormedSpace.exp q.2.2.mat * Mt X k q.1) *
    NormedSpace.exp (q.2.1 • ((Pi.single x Z : Pt ℤ → Lie N) k.tgt).mat) * Mt X k (-q.1)

theorem MY_eq_MYt (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (s : ℝ) (Y : Lie N) :
    YMFlow.Lib.Taylor.MY X t x Z k (s, Y) = MYt X x Z k (t, s, Y) := by
  unfold YMFlow.Lib.Taylor.MY MYt
  rw [← star_Mt]
  rfl

theorem contDiff_MYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : ContDiff ℝ ⊤ (MYt X x Z k) := by
  unfold MYt
  have h1 : ∀ B : YMFlow.Lib.SUChart.Mat N, ContDiff ℝ ⊤ (fun q : ℝ × ℝ × Lie N => NormedSpace.exp (q.2.1 • B)) := fun B =>
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((contDiff_fst.comp contDiff_snd).smul contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × Lie N => NormedSpace.exp q.2.2.mat) :=
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp (contDiff_snd.comp contDiff_snd))
  have h3 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × Lie N => Mt X k q.1) := (contDiff_Mt X k).comp contDiff_fst
  have h4 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × Lie N => Mt X k (-q.1)) := (contDiff_Mt X k).comp contDiff_fst.neg
  exact (((h1 _).mul (h2.mul h3)).mul (h1 _)).mul h4

theorem MYt_zero (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) : MYt X x Z k (0, 0, 0) = 1 := by
  simp [MYt, YMFlow.Lib.SUChart.mat_zero, Mt_zero]

/-- The coordinate of the gauge transformed field, as a function of `(t, s, Y)`. -/
def FYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (q : ℝ × ℝ × Lie N) : Lie N :=
  YMFlow.Lib.SUChart.skewL N (logSeries (MYt X x Z k q))

theorem contDiffAt_FYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FYt X x Z k) (0, 0, 0) := by
  obtain ⟨O, _, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) (MYt X x Z k (0, 0, 0)) := by
    rw [MYt_zero]
    exact (hO 1 h1O).1
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _ (hl.comp _ ((contDiff_MYt X x Z k).contDiffAt.of_le le_top))

/-- The derivative in `s` at `0`, as a function of `(t, Y)`. -/
def DYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (q : ℝ × Lie N) : Lie N :=
  deriv (fun s => FYt X x Z k (q.1, s, q.2)) 0

theorem contDiffAt_DYt (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (n : ℕ) :
    ContDiffAt ℝ n (DYt X x Z k) 0 := by
  let f : ℝ × (ℝ × Lie N) → Lie N := fun q => FYt X x Z k (q.2.1, q.1, q.2.2)
  have hL : ContDiff ℝ ⊤ fun q : ℝ × (ℝ × Lie N) => (q.2.1, q.1, q.2.2) := by fun_prop
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (0, 0) := by
    have h0 : (fun q : ℝ × (ℝ × Lie N) => (q.2.1, q.1, q.2.2)) (0, 0) = (0, 0, 0) := rfl
    have := contDiffAt_FYt X x Z k
    rw [← h0] at this
    exact ContDiffAt.comp (g := FYt X x Z k) (f := fun q : ℝ × (ℝ × Lie N) => (q.2.1, q.1, q.2.2)) (0, 0) this
      (hL.of_le le_top).contDiffAt
  exact YMFlow.Lib.Taylor.contDiffAt_dS hf n

theorem transDA_eq_DYt (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (k : Link ℤ) :
    transDA X t A (Pi.single x Z) k = matAct (Upsilon X t (midpt k) (ptR k.1)) (DYt X x Z k (t, YMFlow.Lib.Taylor.trA X t A k)) := by
  rw [YMFlow.Lib.Taylor.transDA_eq_FY]
  congr 2
  funext s
  simp only [YMFlow.Lib.Taylor.FY, FYt, MY_eq_MYt]

/-- `(t, Y) ↦ Υ_t(x,y)Y` is smooth. -/
theorem contDiff_matAct_Upsilon (X : Lie N) (x y : Dir → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : ℝ × Lie N => matAct (Upsilon X q.1 x y) q.2) := by
  simp only [matAct, YMFlow.Lib.SUChart.Upsilon_eq]
  refine ContDiff.sum fun α _ => ?_
  have hs : ContDiff ℝ n (fun q : ℝ × Lie N =>
      ∑ β, YMFlow.Lib.SUChart.ex (adMat X) (YMFlow.Lib.Misc.kU x y * q.1) α β * inner ℝ (lieBasis N β) q.2) := by
    refine ContDiff.sum fun β _ => ?_
    exact ((YMFlow.Lib.Taylor.contDiff_ex_entry (adMat X) (YMFlow.Lib.Misc.kU x y) α β).comp contDiff_fst).mul (contDiff_const.inner ℝ contDiff_snd)
  exact hs.smul contDiff_const

end YMFlow.Lib.Ward
