module

public import SigmaModel.Proofs.Mob.ProjectionGram.HistoryInputs
public import SigmaModel.Proofs.Mob.ProjectionGram.Transfer

/-! The microscopic one-step moments from the common history data, L5321. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.MobProjectionGramAux

noncomputable section

@[expose] def defectConstant (D C : ℝ) (r : ℕ) : ℝ :=
  let A := 2*(4*C)+(4*C)^2
  D*(2*A+A^2+A^4)+(4:ℝ)^r*r*(15*A^2)+r*A^2

theorem defectConstant_nonneg {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (r : ℕ) :
    0 ≤ defectConstant D C r := by unfold defectConstant; positivity

theorem defect_law {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r) (hStep : MobProjectionStep.Stmt) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {L J l h : ℕ} [NeZero L] {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
      {φ : ℝ → ℝ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
      {q : ℝ≥0} (_hq : 1 ≤ q) {C c : ℝ} {ρ : ℝ → ℝ},
      let X := rectChain t w
      let ν := X.locHistoryLaw (n := n) g b β J
      let k := l+h
      ∀ [IsProbabilityMeasure ν] (_HC : HistoryControls (n := n) (L := L) (t := t) (w := w)
          (g := g) (b := b) (B := B) (β := β) (J := J) (4*q) C),
      0 < L → k ≤ J → g = (fun _ => ordinaryGrid φ L) → X.IsCompatible g J →
      costNextLevel B k = l → 0 ≤ C → 1 ≤ B k → B k ≤ B l → 0 < β →
      L^h ≤ t l → L^h ≤ w l → L^k ≤ t 0 → L^k ≤ w 0 →
      (h : ℝ) ≤ 2 * B k ^ (2/3 : ℝ) → 1/2 ≤ B k / B l →
      1 - B k / B l ≤ C * mobEpsilon (B k) →
      (1 + Real.log (B k))^2 / B k ≤ 4 * mobEpsilon (B k)^2 →
      0 ≤ c → 3*c*mobEpsilon (B k) ≤ 1/2 → 1-2*c*mobEpsilon (B k) ≤ B k / B l →
      IsMobMollifier ρ →
      ∀ {Ag : ℕ → ℝ}, (∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) →
      ∀ a : Site (t 0) (w 0),
      eLpNorm (cellDefect (L := L) (n := n) r ρ c B k a) (q : ℝ≥0∞)
        (torusLaw β (t 0) (w 0) n) ≤
      ENNReal.ofReal (defectConstant D C r * B k ^ (-(2/3 : ℝ))) := by
  obtain ⟨D, hD, hlocal⟩ := local_moment (r := r) hn hr hStep
  refine ⟨D, hD, ?_⟩
  intro L J l h _ t w _ _ φ g b B β q hq C c ρ X ν k _ HC hL hk hg hX hnext
    hC hb hbl hβ htl hwl ht hw hshort hα hα' hlog hc hsmall hαbig hρ Ag hreg a
  have hraw := raw_history_data HC hL hn hk hg hX hC hb hbl hβ htl hwl ht hw hshort hα hα' hlog
  have hdata := hraw.normalized hn hq hρ hc hsmall hαbig
  have hloc := hlocal (X.LocHistory J n) (MobOffset (L^h)) ν q hq _ _ _ _ _ _ _ _ hdata
  have he : (fun Q : X.LocHistory J n => cellDefect (L := L) r ρ c B k 0 (Q 0)) =
      fun Q => powerDefect r (cellDir (L := L) (l+h) 0 (Q 0))
        (fun i : MobOffset (L^h) => cellDir (L := L) l (childCorner (L := L) l 0 i) (Q 0))
        (Real.sqrt (B (l+h)/B l) / mobDenom ρ c (B (l+h))
          ‖(Fintype.card (MobOffset (L^h)) : ℝ)⁻¹ • ∑ i : MobOffset (L^h),
            cellDir (L := L) l (childCorner (L := L) l 0 i) (Q 0)‖) := by
    funext Q
    exact cellDefect_radius hnext r ρ c 0 (Q 0)
  have hnorm := Tools.history_level_eLpNorm (β := β) hn hX hreg (0 : Fin (J+1))
    (q : ℝ≥0∞) (cellDefect (L := L) (n := n) r ρ c B k 0)
    (measurable_cellDefect hρ r c B k 0).aestronglyMeasurable
  change eLpNorm (fun Q : X.LocHistory J n => cellDefect (L := L) r ρ c B k 0 (Q 0))
      (q : ℝ≥0∞) ν = eLpNorm (cellDefect (L := L) (n := n) r ρ c B k 0)
      (q : ℝ≥0∞) ((rectChain t w).locMarginal g b β 0) at hnorm
  rw [LocReflectionProof.rectangular_marginal_zero t w g b β (by omega : 0 < n), he] at hnorm
  rw [defect_translation_norm hn hρ c B β (q : ℝ≥0∞) r k a, ← hnorm]
  rw [← epsilon_sq (show 0 < B k by linarith)]
  exact hloc.2

end

end SigmaModel.MobProjectionGramAux
