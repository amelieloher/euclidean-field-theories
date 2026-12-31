module

public import YMFlow.M3.Proofs.FieldEnergyS.SymP
public import YMFlow.M3.Proofs.FieldEnergyS.SmB

/-!
# l.fieldenergy, Part B: the vertex functions are smooth near the flat field

`vsm_near`: for `V = exp(η)`, `U = exp(B)` with small `B`, `η` the functions of the vertices have the derivatives of the orders which
occur in the graphs.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

open YMFlow.Lib.Taylor (XB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

theorem onTorus_smooth (W : LocalTerms N c Cj) (U : Field (Torus Lf) (SU N)) (d : ℕ) :
    ContDiffAt ℝ d (fun A : Field (Torus Lf) (Lie N) => W.onTorus (expMul A U)) 0 := by
  have h1 : ContDiffAt ℝ d (chart (torusSum (L := Lf) W.a) (YMFlow.Lib.Torus.UL Lf) U) (YMFlow.Lib.Misc.iotaU (N := N) Lf 0) := by
    rw [map_zero]; exact ContDiffAt.of_le (YMFlow.Lib.Torus.isCk_torusSum W U) (by exact_mod_cast le_top)
  refine (h1.comp (0 : Field (Torus Lf) (Lie N)) (YMFlow.Lib.Misc.iotaU (N := N) Lf).contDiff.contDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun A => ?_)
  show W.onTorus _ = W.onTorus (expMul (extendZero (YMFlow.Lib.Torus.UL Lf) (YMFlow.Lib.Misc.iotaU (N := N) Lf A)) U)
  congr 2
  funext e
  simp [extendZero, YMFlow.Lib.Misc.iotaU]

theorem rhoA_smooth (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (B : Field (Torus Lf) (Lie N)) (v : Lie N)
    (f : Link (Torus Lc)) {d : ℕ} (hD : ContDiffAt ℝ d (YMFlow.Lib.Critical.rhoG K f.2) (v, (0, piX (coarsePt hL f.1) (XB K) B))) :
    ContDiffAt ℝ d (fun A : Field (Torus Lf) (Lie N) => rho (expSU v * (K.qLocal (expMul A (expField B)) f)⁻¹)) 0 := by
  have e : (fun A : Field (Torus Lf) (Lie N) => rho (expSU v * (K.qLocal (expMul A (expField B)) f)⁻¹)) =
      fun A => YMFlow.Lib.Critical.rhoG K f.2 (v, (piX (coarsePt hL f.1) (XB K) A, piX (coarsePt hL f.1) (XB K) B)) :=
    funext fun A => YMFlow.Lib.Critical.rho_term_eq K hL A B v f
  rw [e]
  have h0 : ContDiffAt ℝ d (YMFlow.Lib.Critical.rhoG K f.2)
      (v, (piX (coarsePt hL f.1) (XB K) (0 : Field (Torus Lf) (Lie N)), piX (coarsePt hL f.1) (XB K) B)) := by
    rw [map_zero]; exact hD
  exact ContDiffAt.comp (g := YMFlow.Lib.Critical.rhoG K f.2) (0 : Field (Torus Lf) (Lie N)) h0
    (contDiffAt_const.prodMk ((piX (coarsePt hL f.1) (XB K)).contDiff.contDiffAt.prodMk contDiffAt_const))

theorem logh_smooth (H : HaarChart N) (d : ℕ) :
    ContDiffAt ℝ d (fun A : Field (Torus Lf) (Lie N) => ∑ e, logUpsilonNeg H (A e)) 0 := by
  refine ContDiffAt.sum fun e _ => ?_
  exact ContDiffAt.comp (g := logUpsilonNeg H) (0 : Field (Torus Lf) (Lie N)) (YMFlow.Lib.Ward.contDiffAt_logUps H d)
    (contDiff_apply ℝ (Lie N) e).contDiffAt

theorem logdet_smooth {b : ℕ} {TT : Type} {tg : GaugeTarget (Torus Lf) N TT} {G : GaugeKernels (Torus Lf) N TT}
    [Fintype {τ // tg.comp τ}] {δ a : ℝ} {C : ℕ → ℝ} (hG : IsGaugeCondOn (InCoarseT b (L := Lf)) tg δ a C G)
    {B : Field (Torus Lf) (Lie N)} (hU : ∀ p, absSU (hol (expField B) p) ≤ δ) :
    ContDiffAt ℝ 2 (negLogDetT tg G b (expField B)) 0 ∧
      ∀ᶠ A in 𝓝 (0 : Field (Torus Lf) (Lie N)), (mR tg G b (expField B) A).det ≠ 0 := by
  have hR := fun φ φ' => mR_smooth tg G b B φ φ' 2
  have h0 := mR_zero hG hU
  have hd := YMFlow.Lib.Taylor.det_ev hR h0
  refine ⟨?_, hd.mono fun A hA => hA.1⟩
  have hs : ContDiffAt ℝ 2 (fun A => Real.log (mR tg G b (expField B) A).det) 0 := YMFlow.Lib.Taylor.contDiffAt_logdet hR h0
  refine (hs.neg.add (contDiffAt_const (c := -(Real.log ((mM tg G b (expField B) 0).transpose *
    mM tg G b (expField B) 0).det / 2)))).congr_of_eventuallyEq ?_
  filter_upwards [hd] with A hA
  exact negLogDet_eq hG hU A hA.1

/-- **The vertex functions are smooth near the flat field.** -/
theorem vsm_near (K : Construction N ε) (H : HaarChart N) (hL : (Lf : ℕ) = K.b * Lc) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (W0 W1 W2 : LocalAction N c Cj) {TT : Type} (tg : GaugeTarget (Torus Lf) N TT) (G : GaugeKernels (Torus Lf) N TT)
      (_ : Finite {τ // tg.comp τ}) {δ a : ℝ} {C : ℕ → ℝ} (_ : IsGaugeCondOn (InCoarseT K.b (L := Lf)) tg δ a C G)
      (B : Field (Torus Lf) (Lie N)) (η : Field (Torus Lc) (Lie N)), ‖B‖ < ρ → ‖η‖ < ρ →
      (∀ p, absSU (hol (expField B) p) ≤ δ) → VSm K W0 W1 W2 H (expField η) (expField B) tg G := by
  choose ρ C hρ _ hR using YMFlow.Lib.Critical.rho_consts H K
  set m := (Finset.range 7).inf' ⟨0, by simp⟩ ρ
  have hm : ∀ d ≤ 6, m ≤ ρ d := fun d hd => Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  refine ⟨m, (Finset.lt_inf'_iff _).2 fun d _ => hρ d, ?_⟩
  intro W0 W1 W2 TT tg G hf δ a C' hG B η hB hη hU κ d hd hld
  haveI := Fintype.ofFinite {τ // tg.comp τ}
  cases κ with
  | phi =>
    refine (onTorus_smooth W0.toLocalTerms (expField B) d).add (ContDiffAt.sum fun f _ => ?_)
    refine rhoA_smooth K hL B (η f) f ((hR d f.2 (η f, piX (coarsePt hL f.1) (XB K) B) ?_).1)
    rw [Prod.norm_def]
    refine max_lt ((norm_le_pi_norm η f).trans_lt (hη.trans_le (hm d hd))) (lt_of_le_of_lt ?_ (hB.trans_le (hm d hd)))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun l => ?_
    exact norm_le_pi_norm B _
  | w1 => exact onTorus_smooth W1.toLocalTerms (expField B) d
  | w2 => exact onTorus_smooth W2.toLocalTerms (expField B) d
  | logh => exact logh_smooth H d
  | logdet => exact (logdet_smooth hG hU).1.of_le (by exact_mod_cast hld rfl)

end YMFlow.M3.Proofs.FieldEnergyS
