module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Asm
public import YMFlow.M2.Proofs.CritCoeff.Lat.Fix
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.S11
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Series.Series06
import YMFlow.Lib.Taylor.Taylor28

/-!
# The conclusions on `ℤ⁴`
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁} {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h}
  {G cM r ρB : ℝ} {Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)}

/-- The bundle of assumptions on `ℤ⁴`. -/
abbrev PZ (K : Construction N ε) (W0 : LocalAction N c Cj) (D : Lib.Critical.JetC K h) (G cM r ρB : ℝ)
    (Γ : Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N) →L[ℝ] Lib.Critical.FE (Lib.Critical.LZ K).Fr (Lie N)) : Prop :=
  Pack K W0.toLocalTerms D (Lib.Critical.LZ K) Lib.Misc.S G cM r ρB Γ (PhiDiffZ K W0)

/-- The inverse of the second derivative at the critical point, for `V = exp(B)`: the kernel `Cker`. -/
theorem isInv_Cker (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) :
    IsInvExpZ (b := K.b) (fun p p' => (P.Hker (P.zs B) p p' : ℂ)) (fun p p' => (P.Cker (P.zs B) p p' : ℂ)) := by
  have hz := P.norm_zs hB
  have hG : 0 ≤ G := P.F.G_nonneg
  refine ⟨⟨Lib.Critical.lRate K W0.toLocalTerms D G, 4 * G, (Lib.Critical.lRate_spec K W0.toLocalTerms D hG).1, fun p p' => ?_⟩, fun p p'' => ?_, fun p p'' => ?_,
    fun p p'' => ?_, fun p p'' => ?_⟩
  · rw [Complex.norm_real]
    exact P.Cker_le hz p p'
  · exact Lib.Series.cast_summable (P.inv_ker hz p p'').1.1
  · exact Lib.Series.cast_summable (P.inv_ker hz p p'').2.1
  · exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p p'').1.2
  · exact (Lib.Series.cast_tsum _ _).1 (P.inv_ker hz p p'').2.2

/-- Every inverse with a decaying kernel is `Cker`. -/
theorem inv_eq_Cker (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB)
    {C' : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hC : IsInvExpZ (b := K.b) (fun p p' => (P.Hker (P.zs B) p p' : ℂ)) (fun p p' => (C' p p' : ℂ)))
    (p p' : FreeLinkZ K.b N) : C' p p' = P.Cker (P.zs B) p p' := by
  obtain ⟨⟨c₀, C₀, hc, hd⟩, -, -, -, hi⟩ := hC
  refine P.inv_unique (P.norm_zs hB) (fun p => ?_) (fun p p'' => ?_) p p'
  · refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p' => ?_)
      ((Lib.Critical.FL_rows (N := N) (Lib.Critical.LZ K) (Lib.Critical.latZ_rows K.b (Lib.Misc.K_b_pos K)) hc p).1.mul_left C₀)
    have := hd p p'
    rw [Complex.norm_real] at this
    exact this
  · exact (Lib.Series.cast_tsum _ _).2 (hi p p'')

theorem critHessZ_zs (P : PZ K W0 D G cM r ρB Γ) {B : lp (fun _ : Link ℤ => Lie N) ∞} (hB : ‖B‖ < ρB) :
    critHessZ K W0 (fun f => expSU (B f)) ((Lib.Critical.LZ K).UZ (P.zs B)) = P.Hker (P.zs B) :=
  funext fun p => funext fun p' => P.hess_at hB p p'

/-- The first group of clauses. -/
theorem body_Z (P : PZ K W0 D G cM r ρB Γ) {r' : ℝ} (hr0 : 0 ≤ r') (hr : 4 * r' ≤ ρB)
    (V : Field ℤ (SU N)) (hV : ∀ f, absSU (V f) ≤ r') :
    (∃! U, IsCriticalZ K W0 r V U) ∧ (∀ U, IsCriticalZ K W0 r V U → ∀ e, absSU (U e) ≤ r / 2) ∧
    (∀ U, InLaplaceRegionZ K r U → HessGe (critHessZ K W0 V U) (cM / 2)) ∧
    (∀ A₀ : Field ℤ (Lie N), (∀ e, inTree K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * r) →
      HessGe (hessExpZ K W0 V A₀) (cM / 2)) ∧
    ∀ U, IsCriticalZ K W0 r V U → ∃ C, IsCfieldZ K W0 r V U C := by
  obtain ⟨h1, h2⟩ := P.coarse hr0 hr hV
  have hc : ∀ U, IsCriticalZ K W0 r V U ↔ U = (Lib.Critical.LZ K).UZ (P.zs (Lib.Critical.logC V)) := fun U =>
    (Lib.Critical.isCriticalZ_iff V U).trans (P.crit_iff' hr0 hr hV U)
  have hH : ∀ U, InLaplaceRegionZ K r U → HessGe (critHessZ K W0 V U) (cM / 2) := fun U hU =>
    Lib.Taylor.hessGe_of fun s x => P.region_form hr0 hr hV hU s x
  refine ⟨⟨_, (hc _).2 rfl, fun U hU => (hc U).1 hU⟩, fun U hU e => ?_, hH, fun A₀ h0 hA =>
    Lib.Taylor.hessGe_of fun s x => P.exp_form hr0 hr hV h0 hA s x, fun U hU => ?_⟩
  · rw [(hc U).1 hU]
    exact P.absSU_crit h1 e
  · refine ⟨P.Cker (P.zs (Lib.Critical.logC V)), hU, ⟨cM / 2, half_pos P.hcM, hH U hU.1⟩, ?_⟩
    have h3 := critHessZ_zs P h1
    rw [h2] at h3
    rw [(hc U).1 hU, h3]
    exact isInv_Cker P h1

end YMFlow.M2.Proofs.CritCoeff
