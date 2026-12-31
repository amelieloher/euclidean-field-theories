module

public import SigmaModel.Proofs.Exp.TorusWeights.Exponents
public import SigmaModel.Proofs.Exp.TorusWeights.Marked
public import SigmaModel.Proofs.Exp.TorusWeights.Measure
public import SigmaModel.Proofs.Exp.TorusWeights.Sample
public import SigmaModel.Proofs.Exp.TorusWeights.Draws

/-! The marked factor, optional factors and the entire selection integral (L1505, L1752, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer MeasureTheory

noncomputable local instance decEqIntegral : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'

include h

theorem MatchedState.factor_eq {r : ℕ} {δ κ K : ℝ}
    (hY : Y.IsRegular r K δ κ true) (hX : X.IsRegular r K δ κ true)
    (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side)
    {l : StepLabel Lattice Lattice} (hl : l ∈ C) :
    X.factor s' (f l) = Y.factor s l := by
  cases l with
  | fineMark e active => rfl
  | blockMark o => rfl
  | outMark e => rfl
  | old B E => exact h.region.old_factor_eq V q q' h.spin.toSpinAgreement hs hside hY.cover hl
  | prof a =>
    cases a with
    | inl e => exact h.region.profile_fine_eq V q q' h.spin.toSpinAgreement hl
    | inr o => exact h.region.profile_block_eq V q q' h.spin.toSpinAgreement hl
  | chart o => exact h.region.chart_eq V q q' h.spin.toSpinAgreement hl
  | term kind o B i =>
    have he := h.expo_eq hY.smooth hX.smooth hs hside hl
    have ht := h.region.att_eq V q q' h.spin.toSpinAgreement hl
    change ((X.att s' (X.place (f (.term kind o B i))) : ℝ) : 𝕜) *
      StepOn.powerPart i (X.expo s' kind (X.T'.proj o) (B.image X.T'.proj)) = _
    rw [ht, he]
    rfl

theorem MatchedState.integrand_eq {r : ℕ} {δ κ K : ℝ}
    (hY : Y.IsRegular r K δ κ true) (hX : X.IsRegular r K δ κ true)
    (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side) :
    X.integrand P' (C.image f) V A q' = Y.integrand P C (V₀ V) A₀ q := by
  unfold StepOn.integrand
  dsimp only
  rw [h.marked_eq]
  congr 1
  rw [Finset.prod_image h.region.supports.2.1]
  exact Finset.prod_congr rfl fun l hl => h.factor_eq hY hX hs hside hl

omit [AddCommGroup G] [AddCommGroup G'] h in
theorem choice_offset (σ : Y.drawn P m → Option Y.g.block)
    {o z : Lattice} (hz : Y.choice P m σ o = some z) : z ∈ Y.g.block := by
  unfold StepOn.choice at hz
  split at hz
  · rename_i ho
    cases he : σ ⟨o, ho⟩ with
    | none => simp [he] at hz
    | some a =>
      simp only [he, Option.map_some, Option.some.injEq] at hz
      exact hz ▸ a.property
  · simp at hz

variable (hr : RegionLift X Y C w₀ w)

include hr

omit h in
theorem RegionLift.selection_weight_eq (hd : IntegrationData X)
    {r : ℕ} {K δ κ : ℝ} (hY : Y.IsRegular r K δ κ true)
    (hX : X.IsRegular r K δ κ true)
    (hs : IsSmallSet w₀ P) (hside : 2 ≤ X.g.side) (hn : 0 < n)
    (V : Config G' n) :
    X.selections.weight (C.image f) V = Y.selections.weight C (V₀ V) := by
  change X.weightIn P' (C.image f) V = Y.weightIn P C (V₀ V)
  apply weightIn_reindex Y X P P' C (C.image f) (V₀ V) V hn
    hr.choiceEquiv hr.fixedEquiv hr.freeEquiv
  · symm
    exact goodOutput_iff X Y C hr.patch.positive hr.patch.long hr.folded.plane.2
      (congrArg StepData.u' hr.folded.data.symm) hr.patch.small
      (fun l hl => (hr.supports.2.2 l hl).1)
      (fun e he => place_sub he (by simp [StepOn.place])) V
  · exact hr.cov_eq hd.toKernelData.toPrecisionData
  · intro σ η Z
    dsimp only
    let η' := MeasurableEquiv.piCongrLeft (fun _ => Sph n) hr.fixedEquiv η
    let Z' := MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (hr.freeEquiv.prodCongr (Equiv.refl (Fin n))) Z
    let state : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V
        (Y.sample P m (V₀ V) η Z) (X.sample P' m' V η' Z')
        (Y.choice P m σ) (X.choice P' m' (hr.choiceEquiv σ)) :=
      ⟨hr, hd, hr.sample_agreement hd V η Z, fun _ ho => hr.choice_eq σ ho,
        fun o z hz => hr.geometry.grid_eq ▸ choice_offset σ hz⟩
    exact state.integrand_eq hY hX hs hside

end SigmaModel.TorusWeightsProof
