module

public import YMFlow.M2.Proofs.CritCoeff.Inst.TMain
public import YMFlow.M2.Proofs.CritCoeff.Inst.ZObs
public import YMFlow.M2.Proofs.CritCoeff.Ker.Mat
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Misc.Misc14

/-!
# The four functions on the tori
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology Matrix
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}
  {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h} {Lc Lf : ℕ+} {G cM r ρB l₀ : ℝ} {hL : (Lf : ℕ) = K.b * Lc}
  {Γ : Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LT K Lc Lf hL).Fr (Lie N)}

/-- **The four functions on a torus.** -/
theorem fam_T (P : PT K W0 D G cM r ρB Lc Lf hL Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    {Ustar : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N)} (hF : IsCritFamT K W0 r r' Ustar)
    {V : Field (Torus Lc) (SU N)} (hV : ∀ f, absSU (V f) ≤ r') :
    (∀ e α, inner ℝ (lieBasis N α) (logSU (Ustar V e)) = solA (A := AZ G cM r ρB l₀) P α e (Lib.Critical.logC V)) ∧
    ∀ p q : FreeLinkT K.b Lf N, critHessT K W0 V (Ustar V) p q = P.Hker (P.zs (Lib.Critical.logC V)) p q ∧
      CfieldT K W0 V (Ustar V) p q = Pack.Cv (A := AZ G cM r ρB l₀) P (Lib.Critical.logC V) p q ∧
      logCfieldT K W0 V (Ustar V) p q = Pack.Lv (A := AZ G cM r ρB l₀) P (Lib.Critical.logC V) p q := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have h3 := (P.crit_iff' hr0 hr hV _).1 ((Lib.Critical.isCriticalT_iff hL V _).1 (hF V hV))
  have h4 : critHessT K W0 V (Ustar V) =
      Matrix.of fun p p' : FreeLinkT K.b Lf N => P.Hker (P.zs (Lib.Critical.logC V)) p p' := by
    funext p p'
    have h5 := P.hess_at h1 p p'
    rw [h2] at h5
    rw [Lib.Critical.lcH_T hL, h3]
    exact h5
  have h6 : CfieldT K W0 V (Ustar V) =
      Matrix.of fun p p' : FreeLinkT K.b Lf N => P.Cker (P.zs (Lib.Critical.logC V)) p p' := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h4]
    ext p p''
    have h7 := (P.inv_ker (P.norm_zs h1) p p'').1.2
    have h8 := (tsum_fintype (L := .unconditional _) fun p' : FreeLinkT K.b Lf N =>
      P.Hker (P.zs (Lib.Critical.logC V)) p p' * P.Cker (P.zs (Lib.Critical.logC V)) p' p'').symm.trans h7
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h8.trans (Lib.Misc.ite_inst _ _)
  refine ⟨fun e α => ?_, fun p q => ⟨by rw [h4]; rfl, ?_, ?_⟩⟩
  · unfold solA
    rw [h3, ← P.log_crit h1 e]
    rfl
  · rw [h6]
    exact (Pack.Cv_eq (A := AZ G cM r ρB l₀) P h1 p q).symm
  · have h7 : logCfieldT K W0 V (Ustar V) p q =
        -(matHoloC Complex.log (critHessT K W0 V (Ustar V)) p q).re := rfl
    rw [h7, h4]
    exact congrArg (fun z : ℂ => -z.re) (HData.matHoloC_log (ι := FreeLinkT K.b Lf N) (P.hdata h1) p q)

end YMFlow.M2.Proofs.CritCoeff
