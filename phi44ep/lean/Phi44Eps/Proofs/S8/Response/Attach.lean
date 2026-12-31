module

public import Phi44Eps.Proofs.S8.Response.Closed
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Running.Sums
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The loops as weighted sums

Paper `paper/phi44eps.tex`, line 2302. The families `(x,a,b)` with `2n` pinned points `x` are the pinned families of `2n + 2` points. So the sum of `P(a-b) V_{n+1}(x,a,b)` is a sum over the configurations of
`2n + 2` points, with the weight `P` of the difference of the last two points. For `n = 1` and `K_R` this is the sum in `ρ_R` and in `ι_R`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionResponse

/-- The last two indices are those of the attached sites. -/
@[expose] def lastTwo (n : ℕ) : Fin (2 * (n + 1)) ≃ Option (Option (Fin (2 * n))) :=
  (finSuccEquivLast (n := 2 * n + 1)).trans (Equiv.optionCongr (finSuccEquivLast (n := 2 * n)))

theorem lastTwo_cast {n : ℕ} (i : Fin (2 * n)) : lastTwo n (Fin.castSucc (Fin.castSucc i) : Fin (2 * n + 1 + 1)) = some (some i) := by
  change (Equiv.optionCongr (finSuccEquivLast (n := 2 * n))) (finSuccEquivLast (n := 2 * n + 1) (Fin.castSucc (Fin.castSucc i))) = _
  rw [finSuccEquivLast_castSucc, Equiv.optionCongr_apply, Option.map_some, finSuccEquivLast_castSucc]

theorem lastTwo_pred (n : ℕ) : lastTwo n (Fin.castSucc (Fin.last (2 * n)) : Fin (2 * n + 1 + 1)) = some none := by
  change (Equiv.optionCongr (finSuccEquivLast (n := 2 * n))) (finSuccEquivLast (n := 2 * n + 1) (Fin.castSucc (Fin.last (2 * n)))) = _
  rw [finSuccEquivLast_castSucc, Equiv.optionCongr_apply, Option.map_some, finSuccEquivLast_last]

theorem lastTwo_last (n : ℕ) : lastTwo n (Fin.last (2 * n + 1) : Fin (2 * n + 1 + 1)) = none := by
  change (Equiv.optionCongr (finSuccEquivLast (n := 2 * n))) (finSuccEquivLast (n := 2 * n + 1) (Fin.last (2 * n + 1))) = _
  rw [finSuccEquivLast_last, Equiv.optionCongr_apply, Option.map_none]

theorem lastTwo_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * (n + 1))) (hi : i.val = 0) : lastTwo n i = some (some ⟨0, by omega⟩) := by
  have h : i = (Fin.castSucc (Fin.castSucc (⟨0, by omega⟩ : Fin (2 * n))) : Fin (2 * n + 1 + 1)) := Fin.ext hi
  rw [h, lastTwo_cast]

theorem lastTwo_symm_zero {n : ℕ} (i : Fin (2 * n)) : ((lastTwo n).symm (some (some i))).val = i.val := by
  rw [(Equiv.symm_apply_eq _).2 (lastTwo_cast i).symm]
  rfl

/-- The families `(x,a,b)` as pinned families. -/
@[expose] def attachEquiv {n : ℕ} (hn : 1 ≤ n) : PinnedFamily Site (2 * n) × Site × Site ≃ PinnedFamily Site (2 * (n + 1)) where
  toFun t := ⟨attachSite (attachSite t.1.1 t.2.1) t.2.2 ∘ lastTwo n, fun i hi => by
    rw [Function.comp_apply, lastTwo_zero hn i hi]
    exact t.1.2 _ rfl⟩
  invFun y := (⟨fun i => y.1 ((lastTwo n).symm (some (some i))), fun i hi => y.2 _ ((lastTwo_symm_zero i).trans hi)⟩,
    y.1 ((lastTwo n).symm (some none)), y.1 ((lastTwo n).symm none))
  left_inv t := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Prod.ext ?_ ?_) <;> simp [attachSite]
  right_inv y := Subtype.ext (funext fun i => by
    obtain ⟨o, rfl⟩ := (lastTwo n).symm.surjective i
    rcases o with _ | _ | o <;> simp [attachSite])

theorem signedCumulant_attach (μ : Measure Field) {n : ℕ} (hn : 1 ≤ n) (t : PinnedFamily Site (2 * n) × Site × Site) :
    signedCumulant μ (attachEquiv hn t).1 = signedCumulant μ (attachSite (attachSite t.1.1 t.2.1) t.2.2) :=
  FlowEquations.signedCumulant_comp_equiv μ (lastTwo n) (attachSite (attachSite t.1.1 t.2.1) t.2.2)

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {Q : Site → ℝ}

theorem insertedCumulant_comp_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : ι → Site) :
    insertedCumulant ε g lam R Q (x ∘ e) = insertedCumulant ε g lam R Q x := by
  simp only [insertedCumulant, FlowEquations.signedCumulant_comp_equiv]

/-- The weight `K_R(x₃ - x₄)`. -/
@[expose] noncomputable def wKer (R : ℝ) (x : Fin (2 * 2) → Site) : ℝ := smoothingKernel R (x (2 : Fin 4) - x (3 : Fin 4))

theorem wKer_nonneg (R : ℝ) (x : Fin (2 * 2) → Site) : 0 ≤ wKer R x := FlowRunning.smoothingKernel_nonneg R _

theorem isSlow_wKer (R : ℝ) : IsSlow (wKer R) := isSlow_of_le (a := 1) (wKer_nonneg R) fun _ => Kernels.heatKernel_le_one (sq_nonneg R) _

theorem wKer_attach (R : ℝ) (t : PinnedFamily Site (2 * 1) × Site × Site) : wKer R (attachEquiv le_rfl t).1 = smoothingKernel R (t.2.1 - t.2.2) := by
  have h2 : (attachEquiv le_rfl t).1 (2 : Fin 4) = t.2.1 := congrArg (attachSite (attachSite t.1.1 t.2.1) t.2.2) (lastTwo_pred 1)
  have h3 : (attachEquiv le_rfl t).1 (3 : Fin 4) = t.2.2 := congrArg (attachSite (attachSite t.1.1 t.2.1) t.2.2) (lastTwo_last 1)
  rw [wKer, h2, h3]

/-- The loop for `n = 1` as a weighted sum over configurations of four points. -/
theorem rLoop_one (μ : Measure Field) (ε R : ℝ) : rLoop μ 1 (flowKernel ε R) (wOne 1) = alphaExp ε * cutMass ε R * rSum μ 2 (wKer R) := by
  rw [rLoop, rSum, ← (attachEquiv le_rfl).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [wKer_attach, signedCumulant_attach, wOne, flowKernel]
  ring

theorem insertedMassLoop_eq (ε : ℝ) (g : ℝ≥0∞) (lam R r : ℝ) : insertedMassLoop ε g lam R r =
    alphaExp ε * cutMass ε R / (2 * insertedChi ε g lam R (flowKernel ε r)) * dSum ε g lam R (flowKernel ε r) 2 (wKer R) := by
  rw [insertedMassLoop, dSum, ← (attachEquiv le_rfl).tsum_eq]
  refine congrArg (_ * ·) (tsum_congr fun t => ?_)
  rw [wKer_attach]
  exact congrArg (_ * ·) (insertedCumulant_comp_equiv (lastTwo 1) (attachSite (attachSite t.1.1 t.2.1) t.2.2)).symm

end Phi44Eps.Proofs.InsertionResponse
