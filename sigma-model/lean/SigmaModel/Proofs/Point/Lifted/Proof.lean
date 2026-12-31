module

public import SigmaModel.Proofs.Point.Lifted.SmoothPrefix
public import SigmaModel.Proofs.Point.Lifted.Averages
public import SigmaModel.Proofs.Cost.LiftOne.Closed.CostLabelOneLift
public import SigmaModel.Proofs.Point.Weighted.Proof
public import SigmaModel.Proofs.FormCalc.NormDual.Proof

/-! PointProjectLifted, e.point.project (L7580–L7587).
The finite lift has square moments. Apply the Cost one-label pairing bound at radius ℓ_j,
then the weighted projection estimate and the gradient projection contraction.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open PointLifted FormCalc

private theorem history_steps {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    {K : StepRules} {A : ℝ} {σ : ℕ → ℕ → ℝ}
    (hrules : LocRegularRules K φ L Ag A σ)
    {H P D M₀ β Pper : ℝ} {s : StepScales n} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {t : ℕ → ℕ} [∀ k, NeZero (t k)] {J j : ℕ}
    (hhist : LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J j) :
    ∀ k < J, (K.grid k).IsRegular Ag ∧ 0 < b k := by
  intro k hk
  refine ⟨by rw [hrules.2.1]; exact hrules.1, ?_⟩
  obtain ⟨F, W, _, _, _, hguard, _⟩ := hhist.available k hk.le 0
    (fun z _ _ => Real.sqrt_nonneg _)
  exact hguard.strength

/-- The projected lift bound, using the conditional gradient projection contraction. -/
theorem PointProjectLifted.proof_of (hC : PointProjectContract.Stmt) :
    PointProjectLifted.Stmt := by
  have hW := PointProjectWeighted.proof_of FormCalc.NormDual.proof
  intro n hn φ Ag Fclass hφ
  obtain ⟨L₁, _, hcost⟩ := CostLabelOneLift.proof n hn φ Ag Fclass hφ
  refine ⟨max 4 L₁, le_max_left 4 L₁, ?_⟩
  intro L _ hL hdy K A σpoly hrules d c₀ C₀ hc₀ hcC Pcut Dlog H M₀ p hA hP hH hM hp
  have hL₄ : 4 ≤ L := (le_max_left 4 L₁).trans hL
  have hL₂ : 2 ≤ L := by omega
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨q₀, hq₀, hcost⟩ := hcost L ((le_max_right _ _).trans hL) hdy K A σpoly
    hrules d c₀ C₀ (fun r hr => (hrules.2.2.2.2.2 0 r hr).1)
    hc₀ hcC Pcut Dlog H M₀ p 1 hA hP hH hM (by linarith) le_rfl (p / 2)
    (by linarith) (by linarith)
  obtain ⟨C, Csupp, hC₀, hCs, hcost⟩ := hcost (max q₀ p) (le_max_left _ _)
  refine ⟨max q₀ p, C + 1, Csupp, le_max_right _ _, by linarith, hCs, ?_⟩
  intro Jorder Cjet
  obtain ⟨Pmin, hPmin, hcost⟩ := hcost Jorder Cjet
  obtain ⟨B₁, hB₁, hsmooth⟩ :=
    smooth_family hn hL₂ hrules hc₀ hcC (P := Pcut) (D := Dlog) hH hM Jorder Cjet
  refine ⟨max Pmin 31, hPmin.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bmin, hBmin, hcost⟩ := hcost Pper ((le_max_left _ _).trans hPper)
  refine ⟨max Bmin B₁, hBmin.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree Jhist t _ hκ hκ₀ hfree hβ X i j J hij hB hreg hmar hpast
    D hD o Q w inner μ ν F hF hFq hsupp U
  have ht : 3 ≤ t 0 := hreg.2.2.1
  have hihist : i ≤ Jhist := hij.trans hreg.2.2.2.2.1.le
  have hsm := hsmooth ((le_max_right _ _).trans hPper)
    ((le_max_right _ _).trans hB) hreg hmar D hD
  have hq₂ : 2 ≤ max q₀ p := hq₀.trans (le_max_left _ _)
  obtain ⟨hUm, hU₂⟩ := averaged_moments hn K.grid b Ag β (history_steps hrules hreg)
    D i hihist (fun k hk => hsm k (hk.trans_le hij)) _ hq₂ F hF.1 hFq
  have hr : (0 : ℝ) < (L : ℝ) ^ j := by
    have : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hrle : (L : ℝ) ^ i ≤ (L : ℝ) ^ j :=
    pow_le_pow_right₀ (by exact_mod_cast hL₁) hij
  have hsq : 0 ≤ Bg.MixedNorm.squareNorm ν (max q₀ p) (fun a h => F h a) :=
    Real.sqrt_nonneg _
  obtain ⟨hPm, hPle⟩ := hC n (t 0) hn ht β _ hβ hr Q U hUm
  refine ⟨hUm, hU₂, eLpNorm_mono_real hPm.aestronglyMeasurable fun η => ?_, ?_⟩
  · refine (Real.norm_of_nonneg ?_).le.trans (hPle η)
    exact norm_nonneg _
  · refine hW n (t 0) hn ht β _ p _ hβ hr hp (by positivity) Q U hUm hU₂ ?_
    intro v hv V dV hV hdV hclass hen
    let F' : LiftLabel (X.Grp i) n → X.LocHistory Jhist n → ℝ :=
      fun a h => F h (labelEquiv X n i a)
    have hF' (a : LiftLabel (X.Grp i) n) :
        X.IsLocFuture i (F' a) ∧ MemLp (F' a) (ENNReal.ofReal (max q₀ p)) ν :=
      ⟨CostCopied.future_eval F hF _, hFq _⟩
    have hsupp' (a : LiftLabel (X.Grp i) n) (h : X.LocHistory Jhist n)
        (ha : F' a h ≠ 0) :
        X.pinDescendants K.grid i {a.1} ⊆ (inner : Set (Site (t 0) (t 0))) := by
      intro x hx
      apply hsupp (labelEquiv X n i a) h ha
      simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rw [labelEquiv_fst, ← (show _ = a.1 from hx), cast_cast]
      rfl
    have hpair := hcost s β b B Y κ Cfree Jhist t hκ hκ₀ hfree J j i hij
      ((le_max_left _ _).trans hB) hreg hmar hpast D hD o _ hrle
      v hv F' hF' hsupp' V dV hV hdV hclass hen
    have hU : X.pinHatOne D K.grid b i (fun st a => F' a st) = U :=
      pinHat_eq D K.grid b i F
    have hN : Bg.MixedNorm.squareNorm ν (max q₀ p) F' =
        Bg.MixedNorm.squareNorm ν (max q₀ p) (fun a h => F h a) :=
      CostLiftOne.squareNorm_equiv ν _ (labelEquiv X n i) (fun a h => F h a)
    dsimp only at hpair
    rw [hU, hN] at hpair
    refine hpair.trans ?_
    gcongr
    linarith

end SigmaModel
