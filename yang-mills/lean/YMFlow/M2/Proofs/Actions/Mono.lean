module

public import YMFlow.M2.Proofs.Actions.Log
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Taylor.Taylor04

/-!
# l.actions, helper: gauge invariance up to order `n` implies it up to every order `1 ≤ k ≤ n`

The paper uses this tacitly (08:53, "two families which are gauge invariant up to order~$l$"). The summand of
degree `l` of (e.invariant) is `(1/l!) (M_l(β(z),…,β(z)) - M_l(zA,…,zA))` with `M_l` the multilinear map of
`F_l` on the fields on `S = gaugeSupp A φ` and `β(z)` the field `(zA)^{zφ}` on `S`, smooth at `0` with
`β(0) = 0` (`Log.lean`). By Faà di Bruno and homogeneity its derivatives of the orders `u < l` vanish at `0`,
so the Taylor coefficients of order `u ≤ k` of the sums over `1, …, k` and over `1, …, n` agree.
Copied from the M2 proof of x.gaugeobs: `iteratedFDeriv_comp_congr_jet`, `contDiff_diag`, `diag_smul`,
`iteratedFDeriv_diag_of_ne` (`GaugeDiff/Calc.lean`), `evalML`, `evalOn_eq_evalML` (`GaugeDiff/Eval.lean`).
-/

public section

namespace YMFlow.M2.Proofs.Actions

variable {N : ℕ}

section Calc

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The diagonal of a continuous multilinear map is smooth. -/
private theorem contDiff_diag {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun x : E => M (fun _ => x)) :=
  M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

/-- `z ↦ M(γ z, …, γ z)` has vanishing derivatives of the orders `u < l` at `0` if `γ 0 = 0`. -/
private theorem iteratedFDeriv_diag_comp_of_lt {l u : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F) {γ : ℝ → E}
    (hγ : ContDiffAt ℝ u γ 0) (h0 : γ 0 = 0) (hu : u < l) :
    iteratedFDeriv ℝ u (fun z => M (fun _ => γ z)) 0 = 0 := by
  have h := Lib.Gaussian.iteratedFDeriv_comp_congr_jet (g₁ := fun x : E => M (fun _ => x))
    (g₂ := fun _ : E => (0 : F)) (γ := γ) (x := 0) (n := u) (contDiff_diag M).contDiffAt
    contDiffAt_const hγ (fun k hk => by
      rw [h0, Lib.Gaussian.iteratedFDeriv_diag_of_ne M (by omega), iteratedFDeriv_fun_zero]
      rfl) (le_refl u)
  have e : (fun z => M (fun _ => γ z)) = (fun x : E => M (fun _ => x)) ∘ γ := rfl
  rw [e, h]
  exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := ℝ) (F := F) (n := u)) 0

end Calc

/-! ## Forms as multilinear maps on a finite set of links -/

/-! ## The summands of (e.invariant) -/

/-- The summand of degree `l` of (e.invariant). -/
private noncomputable def invTerm (F : (l : ℕ) → Form N l) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N)
    (l : ℕ) (z : ℝ) : ℝ :=
  (l.factorial : ℝ)⁻¹ * ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
    (F l).evalOn (gaugeSupp A φ) (z • ⇑A))

/-- The field `(zA)^{zφ}` on the links of `S`. -/
private noncomputable def betaS (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (S : Finset (Link ℤ))
    (z : ℝ) : S → Lie N := fun e => gaugeLie (z • ⇑A) (z • ⇑φ) e

/-- The field `zA` on the links of `S`. -/
private noncomputable def alphaS (A : Link ℤ →₀ Lie N) (S : Finset (Link ℤ)) (z : ℝ) : S → Lie N :=
  fun e => (z • ⇑A) (e : Link ℤ)

private theorem contDiffAt_betaS (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (S : Finset (Link ℤ)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (betaS A φ S) 0 :=
  contDiffAt_pi.2 fun e => by
    have h := contDiffAt_logSU_gV (φ (e : Link ℤ).1) (A e) (φ (e : Link ℤ).tgt)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
      Lib.Taylor.gaugeLie_smul_apply (⇑A) (⇑φ) z e)

private theorem betaS_zero (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (S : Finset (Link ℤ)) :
    betaS A φ S 0 = 0 := by
  funext e
  exact (Lib.Taylor.gaugeLie_smul_apply (⇑A) (⇑φ) 0 e).trans (Lib.Taylor.logSU_gV_zero _ _ _)

private theorem contDiffAt_alphaS (A : Link ℤ →₀ Lie N) (S : Finset (Link ℤ)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (alphaS A S) 0 :=
  contDiffAt_pi.2 fun _ => (contDiff_id.smul contDiff_const).contDiffAt

private theorem alphaS_zero (A : Link ℤ →₀ Lie N) (S : Finset (Link ℤ)) : alphaS A S 0 = 0 := by
  funext e
  simp [alphaS]

private theorem invTerm_eq (F : (l : ℕ) → Form N l) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N)
    (l : ℕ) : invTerm F A φ l = fun z => (l.factorial : ℝ)⁻¹ •
      ((fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => betaS A φ (gaugeSupp A φ) z)) z -
        (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => alphaS A (gaugeSupp A φ) z)) z) := by
  funext z
  rw [invTerm, Lib.Gaussian.evalOn_eq_evalML, Lib.Gaussian.evalOn_eq_evalML, smul_eq_mul]
  rfl

private theorem contDiffAt_invTerm (F : (l : ℕ) → Form N l) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) (l u : ℕ) : ContDiffAt ℝ u (invTerm F A φ l) 0 := by
  rw [invTerm_eq]
  refine ContDiffAt.const_smul _ (ContDiffAt.sub ?_ ?_)
  · exact (contDiff_diag _).contDiffAt.comp (0 : ℝ)
      ((contDiffAt_betaS A φ _).of_le (by exact_mod_cast le_top))
  · exact (contDiff_diag _).contDiffAt.comp (0 : ℝ)
      ((contDiffAt_alphaS A _).of_le (by exact_mod_cast le_top))

private theorem iteratedFDeriv_invTerm (F : (l : ℕ) → Form N l) (A : Link ℤ →₀ Lie N)
    (φ : Pt ℤ →₀ Lie N) {l u : ℕ} (hu : u < l) : iteratedFDeriv ℝ u (invTerm F A φ l) 0 = 0 := by
  have hβ : ContDiffAt ℝ u (betaS A φ (gaugeSupp A φ)) 0 :=
    (contDiffAt_betaS A φ _).of_le (by exact_mod_cast le_top)
  have hα : ContDiffAt ℝ u (alphaS A (gaugeSupp A φ)) 0 :=
    (contDiffAt_alphaS A _).of_le (by exact_mod_cast le_top)
  have h1 := iteratedFDeriv_diag_comp_of_lt (Lib.Gaussian.evalML (F l) (gaugeSupp A φ)) hβ (betaS_zero A φ _) hu
  have h2 := iteratedFDeriv_diag_comp_of_lt (Lib.Gaussian.evalML (F l) (gaugeSupp A φ)) hα (alphaS_zero A _) hu
  have c1 : ContDiffAt ℝ u
      (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => betaS A φ (gaugeSupp A φ) z)) 0 :=
    (contDiff_diag _).contDiffAt.comp (0 : ℝ) hβ
  have c2 : ContDiffAt ℝ u
      (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => alphaS A (gaugeSupp A φ) z)) 0 :=
    (contDiff_diag _).contDiffAt.comp (0 : ℝ) hα
  rw [invTerm_eq, iteratedFDeriv_const_smul_apply' (c1.sub c2)]
  have e : (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => betaS A φ (gaugeSupp A φ) z) -
      Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => alphaS A (gaugeSupp A φ) z)) =
      (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => betaS A φ (gaugeSupp A φ) z)) -
      (fun z => Lib.Gaussian.evalML (F l) (gaugeSupp A φ) (fun _ => alphaS A (gaugeSupp A φ) z)) := rfl
  rw [e, iteratedFDeriv_sub_apply c1 c2, h1, h2, sub_zero, smul_zero]

/-- **Monotonicity.** Gauge invariance up to order `n` implies gauge invariance up to every order
`1 ≤ k ≤ n`. -/
theorem gaugeInvUpTo_mono {n k : ℕ} {F : (l : ℕ) → Form N l} (h : GaugeInvUpTo n F) (hk : 1 ≤ k)
    (hkn : k ≤ n) : GaugeInvUpTo k F := by
  obtain ⟨-, hsymm, hinv⟩ := h
  refine ⟨hk, fun l h1 h2 => hsymm l h1 (h2.trans hkn), fun A φ u hu => ?_⟩
  have hn := hinv A φ u (hu.trans hkn)
  have e : ∀ m : ℕ, (fun z : ℝ => ∑ l ∈ Finset.Icc 1 m, (l.factorial : ℝ)⁻¹ *
      ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
        (F l).evalOn (gaugeSupp A φ) (z • ⇑A))) = fun z => ∑ l ∈ Finset.Icc 1 m, invTerm F A φ l z :=
    fun m => rfl
  rw [e] at hn ⊢
  unfold taylorCoeff at hn ⊢
  rw [iteratedDeriv_eq_iteratedFDeriv] at hn ⊢
  have hs : ∀ m, iteratedFDeriv ℝ u (fun z => ∑ l ∈ Finset.Icc 1 m, invTerm F A φ l z) 0 =
      ∑ l ∈ Finset.Icc 1 m, iteratedFDeriv ℝ u (invTerm F A φ l) 0 :=
    fun m => iteratedFDeriv_fun_sum_apply (fun l _ => contDiffAt_invTerm F A φ l u)
  have hsub : ∑ l ∈ Finset.Icc 1 k, iteratedFDeriv ℝ u (invTerm F A φ l) 0 =
      ∑ l ∈ Finset.Icc 1 n, iteratedFDeriv ℝ u (invTerm F A φ l) 0 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hkn) fun l hl hlk => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hl hlk
    exact iteratedFDeriv_invTerm F A φ (by have := hlk hl.1; omega)
  rw [hs] at hn ⊢
  rw [hsub]
  exact hn

end YMFlow.M2.Proofs.Actions
