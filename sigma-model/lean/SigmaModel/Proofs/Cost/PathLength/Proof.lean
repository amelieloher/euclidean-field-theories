module

public import SigmaModel.Proofs.Cost.PathLength.StepMoment
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Tools.Chain.Setup

/-!
# CostPathLength.Stmt (L5049, L5074–L5079)

Control each change by the angular error and the higher spatial moment of
the retained rotation, and sum the changes over the selected stiffness levels.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel

open CostPathLength CostPathLength.HistoryPath SpinPredictionBounds

theorem CostPathLength.proof_of (moments : CostPathMoments.Stmt)
    (chords : CostAngleChord.Stmt) (tensors : CostAngleTensor.Stmt) : CostPathLength.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hmom⟩ := moments n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hchord⟩ := chords n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lt, hLt, htensor⟩ := tensors n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Cs, hCs, hspeed⟩ := mean_projection_error n hn
  refine ⟨Lm + Lc + Lt, by omega, ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨Hm, hHm, hmom⟩ := hmom L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  obtain ⟨Hc, hHc, hchord⟩ := hchord L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  obtain ⟨Ht, hHt, htensor⟩ := htensor L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL₂
  obtain ⟨R, hR, hratio⟩ := step_ratio hγ
  obtain ⟨Csum, hCsum, hsum⟩ := CostPathScaleSum.proof γ (2 / 3) hγ (by norm_num)
  refine ⟨Hm + Hc + Ht, by linarith, ?_⟩
  intro H hH p hp
  obtain ⟨Cm, Pm, hCm, hPm, hmom⟩ := hmom H (by linarith) (4 * p) (by linarith)
  obtain ⟨Cc, Pc, hCc, hPc, hchord⟩ := hchord H (by linarith) (4 * (2 * p)) (by linarith)
  obtain ⟨Ct, Pt, hCt, hPt, htensor⟩ := htensor H (by linarith) (2 * p) (by linarith)
  let Cang := 49 * Ct + (4 * γ) ^ 2 + 4 * Cc ^ 4
  let Cstep := Cm ^ 2 * (Cs * Cang)
  have hCang : 0 ≤ Cang := by dsimp [Cang]; positivity
  have hCstep : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 1 := by linarith
  let C := (planes n).card * (Cstep * Csum) / ((n : ℝ) - 1)
  refine ⟨C, Pm + Pc + Pt, by dsimp [C]; positivity, by linarith, ?_⟩
  intro Pper hPper
  obtain ⟨Bm, hBm, hmom⟩ := hmom Pper (by linarith)
  obtain ⟨Bc, hBc, hchord⟩ := hchord Pper (by linarith)
  obtain ⟨Bt, hBt, htensor⟩ := htensor Pper (by linarith)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hPper' : 0 ≤ Pper := by linarith
  let Qmin := 2 * γ * Pper / Real.log L
  have hQmin : 0 ≤ Qmin := by dsimp [Qmin]; positivity
  let Bmin := 2 + Bm + Bc + Bt + R + Qmin
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro β b B Y s setup J t _ X m₀ hBmin hadm ht hm₀ hmargin j a hmj hjdiv Q S hS hSat
  have hB₀ : 1 ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith
  have hmN : m₀ ≤ s.N := (Nat.le_of_lt hm₀).trans hadm.le
  have hremain (k : ℕ) (hk : k ≤ s.N) : IsRemaining n β ((L : ℝ) ^ k) (B k) :=
    (setup.strength k hk).2.1
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.N) : B j ≤ B i :=
    remaining_anti hn hL₂ (hremain i (hij.trans hj)) (hremain j hj) hij
  have hBpos (k : ℕ) (hk : k ≤ m₀) : 0 < B k := by
    linarith [hmono k m₀ hk hmN]
  have hgap (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m₀) :
      γ * ((j - i : ℕ) : ℝ) ≤ B i - B j ∧
      B i - B j ≤ 2 * γ * ((j - i : ℕ) : ℝ) :=
    remaining_spacing hn hL₂ (hremain i (hij.trans (hj.trans hmN)))
      (hremain j (hj.trans hmN)) hij (hB₀.trans (hmono j m₀ hj hmN))
  have hmar (k : ℕ) (hk : k ≤ m₀) : LocMargin L s.N k (t 0) (t 0) (B k) Pper := by
    apply margin_down hn hL₂ (hremain k (hk.trans hmN)) (hremain m₀ hmN)
      hk hB₀ hPper' ?_
    · exact ⟨hmargin.choose, hmargin.choose_spec.2⟩
    · have hh : Qmin ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith
      exact (div_le_iff₀ hlogL).mp hh
  have hg : K.grid = fun _ => ordinaryGrid φ L := setup.grid
  have hcomp : X.IsCompatible (fun _ => ordinaryGrid φ L) J := hg ▸ hadm.compatible
  have hQcard : Q.card = (L ^ j) ^ 2 := (SquareGeometry.proof (t 0) (L ^ j) a
    (Nat.le_of_dvd (NeZero.pos _) hjdiv)).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQcard]; positivity)
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hreg (k : ℕ) (hk : k < J) : (K.grid k).IsRegular Ag ∧ 0 < b k :=
    ⟨by rw [hg]; exact hr.1, zero_lt_one.trans_le
      (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L))
        (by linarith : 2 ≤ H) (setup.strength k (hk.le.trans hadm.le)).1)⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X hadm.compatible hreg).1
  let W : HistoryPath X n J :=
    ⟨φ, L, hLpos, hcomp, m₀, hm₀.le, B, hBpos, μ, Q, hQne, S, hS,
      fun k hk x y he hx => saturation hLpos hcomp hk hm₀.le S hSat he hx⟩
  have hsum' : (W.levels.map (fun l => B l ^ (-(2 / 3 : ℝ)))).sum ≤
      Csum * B m₀ ^ (-(1 / 3 : ℝ)) := by
    convert hsum m₀ B hB₀ (fun i j hij hj => (hgap i j hij hj).1) using 1; norm_num
  have hWg : W.g = K.grid := hg.symm
  have hmoment (E : Matrix (Fin n) (Fin n) ℝ) (he : E.transpose = -E) (hE : soNormSq E ≤ 1)
      (i : ℕ) (hi : i < W.levels.length) :
      costSpatialMoment μ (4 * p) Q (W.size E i) ≤ ENNReal.ofReal Cm := by
    have h := hmom β b B Y setup J t m₀ (by dsimp [Bmin] at hBmin; linarith)
      hadm ht hm₀ hmargin j a hmj hjdiv S hS hSat E he hE i hi
    have h' := (le_self_add (a := costSpatialMoment μ (4 * p) Q _) (b := _)).trans h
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
  let : IsProbabilityMeasure W.μ := inferInstanceAs (IsProbabilityMeasure μ)
  have hang : W.AngularBounds (2 * p) Ct Cc := by
    constructor
    · intro l h hJ hkm hshort y
      have hBk := hmono (l + h) m₀ hkm hmN
      rw [hWg]
      dsimp only [W, μ, X]
      have h := htensor β b B Y setup J t t ht ht hadm l h hJ
        (by dsimp [Bmin] at hBmin; linarith) (hmar _ hkm) hshort y
      convert h using 1
      congr 1
      funext ω
      dsimp only
      congr 6
      apply congrArg Finset.card
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · intro l h hJ hkm hshort y
      have hBk := hmono (l + h) m₀ hkm hmN
      rw [hWg]
      dsimp only [W, μ, X]
      have h := hchord β b B Y setup J t t ht ht hadm l h hJ
        (by dsimp [Bmin] at hBmin; linarith) (hmar _ hkm) hshort y
      convert h using 1
  have hstep (E : Matrix (Fin n) (Fin n) ℝ) (he : E.transpose = -E) (hE : soNormSq E ≤ 1)
      (i : ℕ) (hi : i + 1 < W.levels.length) :
      eLpNorm (fun ω => W.energy E (i + 1) ω - W.energy E i ω) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Cstep * B (W.k i) ^ (-(2 / 3 : ℝ))) := by
    have hi' : i < W.levels.length := by omega
    have hk : W.k i ≤ m₀ := W.k_le hi'
    have hBk := hmono (W.k i) m₀ hk hmN
    have hrat := hratio B (W.k i) (by dsimp [Bmin] at hBmin; linarith)
      (fun u hu => ⟨hmono u (W.k i) hu (hk.trans hmN), (hgap u (W.k i) hu hk).2⟩)
    have hl : W.k (i + 1) = costNextLevel B (W.k i) := (level_succ hi).1
    rw [← hl] at hrat
    exact W.energy_step_from_angles E he p Cm Ct Cc Cs γ hp.le hCm hCt hCc hCs hγ.le
      hang hspeed i hi (hB₀.trans hBk) ⟨hrat.1, hrat.2.1, hrat.2.2.1⟩
      (hmoment E he hE i hi')
  have htrace := W.trace_moment hn p hp.le (Cstep * Csum * B m₀ ^ (-(1 / 3 : ℝ)))
    (by positivity) (fun q hq => W.energy_total (planeGen q.1 q.2) p hp.le Cstep Csum
      hCstep hCsum (hstep _ (plane_skew _ _) (le_of_eq (plane_norm _ _
        ((Finset.mem_filter.mp hq).2)))) hsum')
  have hβ : (2 * Real.pi)⁻¹ ≤ β := (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans
    (by linarith [setup.beta_ge, setup.h_large])
  have hBzero : B 0 = β := isRemaining_unique hn (by simpa using hremain 0 (Nat.zero_le _))
    (isRemaining_one hβ)
  have hcardR : (Q.card : ℝ) = ((L : ℝ) ^ j) ^ 2 := by exact_mod_cast hQcard
  have hs (ω : X.LocHistory J n) (x : X.Grp 0) :
      W.spin ω x = fun k => costAncestorSpin K.grid ω k x := by
    funext k
    unfold HistoryPath.spin
    rw [hWg]
  simp only [W.final_trace β hBzero, hs] at htrace
  dsimp only [W] at htrace
  rw [hcardR] at htrace
  convert htrace using 1
  · congr 1
    funext ω
    simp only [div_div, mul_assoc, mul_comm]
    rfl
  · dsimp [C]
    congr 1
    ring

end SigmaModel



