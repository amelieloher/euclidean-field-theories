module

public import SigmaModel.Proofs.Cost.PathLength.LossCore
public import SigmaModel.Proofs.Cost.Printed.Fixed
import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
import SigmaModel.Proofs.Cost.PathMoments.Closed.CostPathMoments
import SigmaModel.Proofs.Cost.Higher.Closed.CostHigherMoment
import SigmaModel.Proofs.Cost.Adjoint.Closed.CostCopiedAdjoint
import SigmaModel.Proofs.Cost.LiftOne.Closed.CostLabelOneLift
import SigmaModel.Proofs.Cost.LiftTwo.Closed.CostLabelTwoLift
import SigmaModel.Proofs.Pin.Identity.Closed.PinPrimitiveIdentity
import SigmaModel.Proofs.Pin.Inputs.Inputs
import SigmaModel.Proofs.Pin.PrimitiveBounds.Proof
import SigmaModel.Proofs.FormCalc.NormDual.Proof
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Cost.LabelTwo.Geometry

/-! `CostPathLossPrinted.Stmt` (L4928, L5044-L5089). The telescoping of
`Proofs/Cost/PathLength/LossProof.lean`, with the fixed-rotation bound for every `D₀`. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel

open CostPathLength CostPathLength.HistoryPath SpinPredictionBounds FormCalc CostTraceLow

theorem CostPrinted.pathLoss_of (moments : CostPathMoments.Stmt)
    (chords : CostAngleChord.Stmt) (fixed : CostPrinted.FixedAll)
    (higher : CostHigherMoment.Stmt) : CostPathLossPrinted.Stmt := by
  intro n hn
  have hex (p : ℝ) : ∃ P : ℝ, 2 ≤ p → 0 < P ∧ CostHigherAt n p P := by
    by_cases hp : 2 ≤ p
    · obtain ⟨P, hP⟩ := higher n hn p hp
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose Cstar hC using hex
  refine ⟨Cstar, hC, ?_⟩
  intro φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hmom⟩ := moments n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hchord⟩ := chords n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lf, hLf, hfix⟩ := fixed n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨Lm + Lc + Lf, by omega, ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨Hm, hHm, hmom⟩ := hmom L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  obtain ⟨Hc, hHc, hchord⟩ := hchord L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  obtain ⟨Hf, hHf, hfix⟩ := hfix L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL₂
  obtain ⟨R, hR, hratio⟩ := step_ratio hγ
  obtain ⟨Csum, hCsum, hsum⟩ := CostPathScaleSum.proof γ (2 / 3) hγ (by norm_num)
  refine ⟨Hm + Hc + Hf, by linarith, ?_⟩
  intro H hH p hp p₀ hp₀ m hm hmp
  obtain ⟨q, hq, hfix⟩ := hfix H (by linarith) p hp (Cstar p) (hC p hp).1 (hC p hp).2
    p₀ hp₀ m hm hmp
  obtain ⟨Cf, Pf, hCf, hPf, hfix⟩ := hfix q le_rfl
  obtain ⟨Cm, Pm, hCm, hPm, hmom⟩ := hmom H (by linarith) (4 * q) (by linarith)
  obtain ⟨Cc, Pc, hCc, hPc, hchord⟩ := hchord H (by linarith) (4 * q) (by linarith)
  let C := Cf * (2 + (4 * (Cm * Cc) + 1) * Csum)
  refine ⟨C, Pm + Pc + Pf, by dsimp [C]; positivity, by linarith, ?_⟩
  intro Pper hPper
  obtain ⟨Bm, hBm, hmom⟩ := hmom Pper (by linarith)
  obtain ⟨Bc, hBc, hchord⟩ := hchord Pper (by linarith)
  obtain ⟨Bf, hBf, hfix⟩ := hfix Pper (by linarith)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hPper' : 0 ≤ Pper := by linarith
  let Qmin := 2 * γ * Pper / Real.log L
  have hQmin : 0 ≤ Qmin := by dsimp [Qmin]; positivity
  let Bmin := 2 + Bm + Bc + Bf + R + Qmin
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro D₀ hD₀ β b B Y s setup J t _ X m₀ j hmj hBmin hadm ht hm₀ hmargin htarg hpast
    a r hr₁ hr₂ Q w inside S hS hSat u v huv E U Uhat
  have hmN : m₀ ≤ s.N := (Nat.le_of_lt hm₀).trans hadm.le
  have hjN := htarg.2.1
  have hremain (k : ℕ) (hk : k ≤ s.N) : IsRemaining n β ((L : ℝ) ^ k) (B k) :=
    (setup.strength k hk).2.1
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.N) : B j ≤ B i :=
    remaining_anti hn hL₂ (hremain i (hij.trans hj)) (hremain j hj) hij
  have hBmj := hmono m₀ j hmj.le hjN
  have hB₀ : 1 ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith
  have hbmin : Bmin ≤ B m₀ := hBmin.trans hBmj
  have hBpos (k : ℕ) (hk : k ≤ m₀) : 0 < B k := by
    linarith [hmono k m₀ hk hmN]
  have hβ : 0 < β := by linarith [setup.beta_ge, setup.h_large]
  have hgap (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m₀) :
      γ * ((j - i : ℕ) : ℝ) ≤ B i - B j ∧
      B i - B j ≤ 2 * γ * ((j - i : ℕ) : ℝ) :=
    remaining_spacing hn hL₂ (hremain i (hij.trans (hj.trans hmN)))
      (hremain j (hj.trans hmN)) hij (hB₀.trans (hmono j m₀ hj hmN))
  have hmar (k : ℕ) (hk : k ≤ m₀) : LocMargin L s.N k (t 0) (t 0) (B k) Pper := by
    refine margin_down hn hL₂ (hremain k (hk.trans hmN)) (hremain m₀ hmN) hk hB₀ hPper' ?_
      ⟨hmargin.choose, hmargin.choose_spec.2⟩
    exact (div_le_iff₀ hlogL).mp (show Qmin ≤ B m₀ by dsimp [Bmin] at hbmin; linarith)
  have hg : K.grid = fun _ => ordinaryGrid φ L := setup.grid
  have hcomp : X.IsCompatible (fun _ => ordinaryGrid φ L) J := hg ▸ hadm.compatible
  have hjdiv := htarg.2.2.1
  have hQcard : Q.card = (L ^ j) ^ 2 := (SquareGeometry.proof (t 0) (L ^ j) a
    (Nat.le_of_dvd (NeZero.pos _) hjdiv)).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQcard]; positivity)
  have hSQ : S ⊆ Q := by
    intro x hx
    exact CostLabelTwo.near_inner_mem (hS hx) (by simp [siteMaxDist])
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hreg (k : ℕ) (hk : k < J) : (K.grid k).IsRegular Ag ∧ 0 < b k :=
    ⟨by rw [hg]; exact hr.1, zero_lt_one.trans_le
      (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L))
        (by linarith : 2 ≤ H) (setup.strength k (hk.le.trans hadm.le)).1)⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hadm.compatible hreg).1
  let W : HistoryPath X n J :=
    ⟨φ, L, hLpos, hcomp, m₀, hm₀.le, B, hBpos, μ, Q, hQne, S, hSQ,
      fun k hk x y he hx => saturation hLpos hcomp hk hm₀.le S hSat he hx⟩
  let : IsProbabilityMeasure W.μ := inferInstanceAs (IsProbabilityMeasure μ)
  have hWg : W.g = K.grid := hg.symm
  have hE : E.transpose = -E := plane_skew _ _
  have hN : soNormSq E ≤ 1 := (plane_norm _ _ huv).le
  have hsum' : (W.levels.map (fun l => B l ^ (-(2 / 3 : ℝ)))).sum ≤
      Csum * B m₀ ^ (-(1 / 3 : ℝ)) := by
    convert hsum m₀ B hB₀ (fun i j hij hj => (hgap i j hij hj).1) using 1; norm_num
  have hmoment (i : ℕ) (hi : i < W.levels.length) :
      costSpatialMoment μ (4 * q) Q (W.size E i) ≤ ENNReal.ofReal Cm := by
    have h := hmom β b B Y setup J t m₀ (by dsimp [Bmin] at hbmin; linarith)
      hadm ht hm₀ hmargin j a hmj.le hjdiv S hSQ hSat E hE hN i hi
    have h' := (le_self_add (a := costSpatialMoment μ (4 * q) Q _) (b := _)).trans h
    have heq : W.size E i = fun x ω => if x ∈ S then
        let v := ((costPath (fun k => costAncestorSpin K.grid ω k x) E
          (costLevels B m₀))[i]?).getD (0, 0, 0)
        Real.sqrt (B v.1 / B m₀) * Real.sqrt (soNormSq v.2.1)
      else 0 := by
      funext x ω
      rw [W.size_path_entry E hi x ω]
      unfold HistoryPath.spin
      rw [hWg]
      by_cases hx : x ∈ S
      · have hx' : x ∈ W.S := hx
        simp only [hx, hx', ite_true]
        rfl
      · have hx' : x ∉ W.S := hx
        simp only [hx, hx', ite_false]
    rw [heq]
    exact h'
  have hfixed : FixedBounds t W E K.grid b β r (2 * m) q ((L : ℝ) ^ j) Cf := by
    constructor
    intro i hi
    let k := W.k i
    have hk : k ≤ m₀ := W.k_le hi
    have hkpos : 1 ≤ B k := hB₀.trans (hmono k m₀ hk hmN)
    let F := W.coeff E hi
    have hF (a) : X.IsLocFuture k (F a) := W.coeff_future E hi a
    have hsupp (a) (ω) (ha : F a ω ≠ 0) :
        X.liftResamplingSites K.grid k {a.1} ⊆ inside := by
      rw [← hWg]
      exact (W.coeff_support E hi a ω ha).trans hS
    have hsize (y) (ω) : Real.sqrt (∑ τ : Bg.RotPlane n, F (y, τ) ω ^ 2) ≤ B k :=
      (W.coeff_size_le_one E hE hN hi y ω).trans hkpos
    have hFfix := hfix D₀ hD₀ β b B Y setup J t j m₀ k hk hm₀.le
      (by dsimp [Bmin] at hBmin; linarith) hadm ht hm₀ hmargin htarg hpast a r hr₁ hr₂
    have hf := hFfix F hF (W.coeff_smooth E hi) hsupp hsize (W.coeff_fixes E hE hi)
    dsimp only at hf
    have he (ω : X.LocHistory J n) :
        costOneAction (X.liftCopy K.grid 0 k) (fun a => F a ω) (ω 0) = W.lossField E i ω := by
      rw [← hWg]
      exact lossField_copy t W E hE hi ω
    have heU : (fun η I => X.liftHat K.grid b
          (fun ω => costOneAction (X.liftCopy K.grid 0 k) (fun a => F a ω) (ω 0) I) η) =
        hatArray X K.grid b (W.lossField E i) := by
      funext η I
      unfold hatArray
      congr 1
      funext ω
      rw [he ω]
    rw [heU] at hf
    have hsize_eq (x : X.Grp 0) (ω : X.LocHistory J n) :
        Real.sqrt (∑ τ : Bg.RotPlane n, F (X.liftAncestor K.grid 0 k x, τ) ω ^ 2) =
          W.lossSize E i x ω := by
      rw [← hWg]
      exact W.coeff_size_read E hE hi x ω
    have hAm : ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ ω,
        ENNReal.ofReal (W.lossSize E i x ω ^ (2 * q)) ∂μ) ^ (2 * q)⁻¹ =
          costSpatialMoment μ (2 * q) Q (W.lossSize E i) := by
      have hnonneg (x : X.Grp 0) (ω : X.LocHistory J n) : 0 ≤ W.lossSize E i x ω := by
        unfold lossSize
        split_ifs <;> positivity
      unfold costSpatialMoment
      simp_rw [abs_of_nonneg (hnonneg _ _)]
    have hAm' : ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ ω,
        ENNReal.ofReal (Real.sqrt (∑ τ : Bg.RotPlane n,
          F (X.liftAncestor K.grid 0 k x, τ) ω ^ 2) ^ (2 * q)) ∂μ) ^ (2 * q)⁻¹ =
          costSpatialMoment μ (2 * q) Q (W.lossSize E i) := by
      simp_rw [hsize_eq]
      exact hAm
    rw [hAm'] at hf
    unfold lossNormAt
    dsimp only [W]
    rw [show (-(1 / 2 : ℝ)) = -1 / 2 by ring]
    exact hf
  have hfirst := first_loss_bound t W E K.grid b β r (2 * m) hE hN q ((L : ℝ) ^ j) Cf
    (by linarith) (by positivity) hCf hB₀ hβ hfixed
  have hnext (i : ℕ) (hi : i + 1 < W.levels.length) :
      lossNormAt t W E K.grid b β r (2 * m) (i + 1) ≤
        ENNReal.ofReal (Cf * (L : ℝ) ^ j * Real.sqrt (B m₀ / β) * (4 * (Cm * Cc) + 1) *
          B (W.k i) ^ (-(2 / 3 : ℝ))) := by
    let l := W.k (i + 1)
    let k := W.k i
    let h := k - l
    have hk : k ≤ m₀ := W.k_le (by omega : i < W.levels.length)
    have hl : l = costNextLevel B k := (level_succ hi).1
    have hlk : l ≤ k := level_antitone (by omega) hi
    have heq : l + h = k := by dsimp [h]; omega
    have hJ : l + h ≤ J := heq.symm ▸ hk.trans hm₀.le
    have hBk := hmono k m₀ hk hmN
    have hrat := hratio B k (by dsimp [Bmin] at hbmin; linarith)
      (fun u hu => ⟨hmono u k hu (hk.trans hmN), (hgap u k hu hk).2⟩)
    rw [← hl] at hrat
    have hdep := next_depth (hB₀.trans hBk)
    rw [← hl] at hdep
    have hshort : (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) := by rw [heq]; exact hdep
    have hch := hchord β b B Y setup J t t ht ht hadm l h hJ
      (by rw [heq]; dsimp [Bmin] at hbmin; linarith) (hmar _ (heq.symm ▸ hk)) hshort
    have hch' (y : X.Grp l) : eLpNorm (fun ω : X.LocHistory J n =>
        (ω ⟨l, by omega⟩ y : Amb n) -
          ω ⟨l + h, Nat.lt_succ_of_le hJ⟩ (X.liftAncestor W.g l h y))
        (ENNReal.ofReal (4 * q)) W.μ ≤ ENNReal.ofReal (Cc * Real.sqrt (h / B k)) := by
      rw [hWg]
      simpa only [heq] using hch y
    have hc (x : X.Grp 0) :
        eLpNorm (fun ω => (W.spin ω x l : Amb n) - (W.spin ω x k : Amb n))
          (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal (Cc * Real.sqrt (h / B k)) := by
      have hh := W.chord_micro l h hJ (4 * q) _ hch' x
      rw [heq] at hh
      exact hh
    exact next_loss_bound t W E K.grid b β r (2 * m) hE q ((L : ℝ) ^ j) Cf Cm Cc
      (by linarith) (by positivity) hCf hCm hCc hβ hB₀ hfixed i hi hBk
      (hmono l k hlk (hk.trans hmN)) hrat.2.2.2 (hmoment i (by omega)) hc
  have h := total_loss_bound t W E K.grid b β r (2 * m) Ag (by omega) (by linarith)
    hreg q ((L : ℝ) ^ j) Cf Cm Cc Csum (by positivity) hCf hCm hCc hCsum hfirst hnext hsum'
  have hs (ω : X.LocHistory J n) (x : X.Grp 0) :
      W.spin ω x = fun k => costAncestorSpin K.grid ω k x := by
    funext k
    unfold HistoryPath.spin
    rw [hWg]
  simp only [hs] at h
  dsimp only [W, hatArray] at h
  exact h

/-- l.cost.path, second display, for every admissible `D₀`. -/
theorem CostPathLossPrinted.proof : CostPathLossPrinted.Stmt :=
  CostPrinted.pathLoss_of CostPathMoments.proof CostAngleChord.proof
    (CostFixedRotation.printedAll_of
      (CostPrinted.copiedAll_of PinPrimitiveInputs.proof PinPrimitiveIdentity.proof
        PinPrimitiveBounds.proof CostCopiedAdjoint.proof CostLabelOneLift.proof
        CostLabelTwoLift.proof)
      FormCalc.NormDual.proof)
    CostHigherMoment.proof

end SigmaModel



