module
public import YMFlow.M2.Proofs.BypartsP.Weight
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Event
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.XU1
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep06

/-!
# BypartsP, helper (copied from M1 Byparts): the hypotheses of `weight_factor` on the slice of a link of `bY`

The coarse links `f` with `|e' - bf| ≤ R₀ b` are the near links: there `g(V)V_f = exp(sB_f)` (`f` is a
link of `Y`), and `Q_f(U_X, ω) = Q_f(exp(sA_X))` by `Q_local` (the links near `bf` are links of `bY`,
where `U_X = exp(sA_X)`) and `Q_flat` (the holonomies of `exp(sA_X)` are small). For the other coarse
links neither `Q_f(·, ω)` nor `Q_f(exp(s·))` sees the link `e'` (`Q_local`, `q_local`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- **The weight on the slice**, from the construction. -/
theorem weight_hyp {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hL : 0 < Real.log (F.βs m)) (hbig : 2 * Lib.Misc.L7 S < S.s⁻¹) (H : HaarChart N)
    (hr : 3 * (S.s * Lib.Misc.L7 S) < H.r) (hδ : 4 * (3 * (S.s * Lib.Misc.L7 S)) ≤ K.δ₀)
    (V : F.Coarse m) (hV : V ∈ S.𝒰) (U : F.Fine m) (e' : FreeT K.b (F.side m)) {Rf : ℕ}
    (he' : pdist e'.1.1 (coarsePt (F.side_succ hm1) S.o) ≤ Rf) (hR : 2 * K.R₀ + Rf + 1 ≤ S.RY)
    (hK : Lib.Graphs.K0 S U e'.1 ≠ 0) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ X ∈ ball (0 : Lie N) (3 * (S.s * Lib.Misc.L7 S)),
      Lib.Graphs.wV S V (Lib.Graphs.UX U e'.1 X) * H.J X = K₂ * Real.exp (Lam W S H U (Lib.Misc.Ahat S U) e'.1 (S.Bfld V) X) := by
  obtain ⟨h1, h2, h3, h4⟩ := Lib.Graphs.slice_near_far S hc hχ hmul hinv habs hL hbig hδ V hV U e' he' hR hK
  exact weight_factor W S H V U (Lib.Misc.Ahat S U) e' (S.Bfld V) (ball_subset_ball hr.le) (Lib.OneStep.NearSet (hm1 := hm1) e'.1) h1 h2 h3 h4

end YMFlow.M2.Proofs.BypartsP
