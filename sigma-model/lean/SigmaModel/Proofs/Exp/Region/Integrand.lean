module

public import SigmaModel.Proofs.Exp.Region.Marked
public import SigmaModel.Proofs.Exp.Region.LocalExp
public import SigmaModel.Proofs.Exp.Region.Polynomial

/-!
# The pointwise comparison for RegionFree (L1471, L1501–L1505)

Each retained mark or optional factor has the same value for the two states
when their spin samples coincide on the common read blocks.
-/

public section

namespace SigmaModel.ExpRegion.ReadContext

open ExpMarginals Bg.Polymer Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem expo_eq {o : G'} {P : Finset G'} {k : TermKind} {r : Fin 3}
    {δ : ℝ} {d : ℕ} (hl : StepLabel.term k o P r ∈ C)
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.expo sB k o P = X.expo sS k o P := by
  classical
  cases k with
  | loc =>
    by_cases hP : P = ∅
    · subst P
      simp only [StepOn.expo,h.locExp_eq hl]
    · simp [StepOn.expo,hP]
  | mat j =>
    have he := h.matExp_eq (j := j) (Or.inr ⟨r,hl⟩)
    simp only [StepOn.expo,he]
  | res => simp only [StepOn.expo,h.resExp_eq hl]
  | tail => simp only [StepOn.expo,h.tailIn_eq hl hu hR hradius,h.tailOut_eq hl]
  | poly j => simp only [StepOn.expo,h.polyExp_eq hl]
  | smooth => simp only [StepOn.expo,h.smoothExp_eq hl hF]

theorem factor_eq {l : StepLabel G G'} (hl : l ∈ C) {δ κ : ℝ} {d : ℕ}
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.factor sB l = X.factor sS l := by
  cases l with
  | fineMark e b => rfl
  | blockMark Y => rfl
  | outMark f => rfl
  | old P J => exact h.factor_old hl hK
  | prof a => exact h.factor_prof hl
  | chart o => exact h.factor_chart hl
  | term k o P r => simp only [StepOn.factor,h.att_eq hl,h.expo_eq hl hF hu hR hradius]

theorem integrand_eq (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
    {δ κ : ℝ} {d : ℕ}
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hu : 0 < X.u) (hR : 0 < X.S.rStar)
    (hradius : X.S.rStar * Real.log (2 / X.u) ≤ X.M / 8) :
    X.integrand B C V A q = X.integrand S C V A q' := by
  classical
  unfold StepOn.integrand
  dsimp only
  rw [h.active_same,h.marked_eq _ A hA hu hR hradius]
  congr 1
  exact Finset.prod_congr rfl fun l hl => h.factor_eq hl hF hK hu hR hradius

end SigmaModel.ExpRegion.ReadContext
