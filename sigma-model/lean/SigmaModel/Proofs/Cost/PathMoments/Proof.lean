module

public import SigmaModel.Proofs.Cost.PathMoments.Inputs
public import SigmaModel.Proofs.Cost.PathMoments.Target
public import SigmaModel.Proofs.Model.Literal.SquareGeometry
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Tools.Chain.Setup

/-!
# CostPathMoments.Stmt (L5055–L5072)

Use the uniform angular speed error at a high moment, truncate its contribution
using contraction, and iterate the resulting spatial power recurrence.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel

open CostPathLength CostPathLength.HistoryPath CostPathMoments SpinPredictionBounds

theorem CostPathMoments.proof_of (chords : CostAngleChord.Stmt)
    (tensors : CostAngleTensor.Stmt) : CostPathMoments.Stmt := by
  unfold CostPathMoments.Stmt
  unfold CostAngleChord.Stmt at chords
  unfold CostAngleTensor.Stmt at tensors
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lc, hLc, hchord⟩ := chords n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lt, hLt, htensor⟩ := tensors n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨Lc + Lt, by omega, ?_⟩
  intro L _ hL hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨Hc, hHc, hchord⟩ := hchord L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  obtain ⟨Ht, hHt, htensor⟩ := htensor L (by omega) hdy K A σ hA hr κ Cfree O ε P Dlog M₀ hP hM₀
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL₂
  obtain ⟨R, hR, hratio⟩ := step_ratio hγ
  obtain ⟨Csum, hCsum, hsum⟩ := CostPathScaleSum.proof γ (1 / 2) hγ (by norm_num)
  refine ⟨Hc + Ht, by linarith, ?_⟩
  intro H hH p hp
  let m := 3 * p + 3
  obtain ⟨Cs, hCs, hspeed⟩ := power_projection n hn p hp
  obtain ⟨Cc, Pc, hCc, hPc, hchord⟩ := hchord H (by linarith) (4 * m) (by dsimp [m]; linarith)
  obtain ⟨Ct, Pt, hCt, hPt, htensor⟩ := htensor H (by linarith) m (by dsimp [m]; linarith)
  let Cang := 49 * Ct + (4 * γ) ^ 2 + 4 * Cc ^ 4
  let Cerr := Cs * Cang
  have hCang : 0 ≤ Cang := by dsimp [Cang]; positivity
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr]; positivity
  let Kpow := (1 + Cerr ^ m) * Real.exp Csum
  refine ⟨3 * Kpow ^ p⁻¹, Pc + Pt, by positivity, by linarith, ?_⟩
  intro Pper hPper
  obtain ⟨Bc, hBc, hchord⟩ := hchord Pper (by linarith)
  obtain ⟨Bt, hBt, htensor⟩ := htensor Pper (by linarith)
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hPper' : 0 ≤ Pper := by linarith
  let Qmin := 2 * γ * Pper / Real.log L
  have hQmin : 0 ≤ Qmin := by dsimp [Qmin]; positivity
  let Bmin := 2 + Bc + Bt + R + Qmin
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro β b B Y s setup J t _ X m₀ hBmin hadm ht hm₀ hmargin j a hmj hjdiv Q S hS hSat E he hE i hi
  have hB₀ : 1 ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith only [hBmin, hBc, hBt, hR, hQmin]
  have hBcB : Bc ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith only [hBmin, hBt, hR, hQmin]
  have hBtB : Bt ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith only [hBmin, hBc, hR, hQmin]
  have hRB : R ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith only [hBmin, hBc, hBt, hQmin]
  have hmN : m₀ ≤ s.N := hm₀.le.trans hadm.le
  have hremain (k : ℕ) (hk : k ≤ s.N) : IsRemaining n β ((L : ℝ) ^ k) (B k) :=
    (setup.strength k hk).2.1
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.N) : B j ≤ B i :=
    remaining_anti hn hL₂ (hremain i (hij.trans hj)) (hremain j hj) hij
  have hB (k : ℕ) (hk : k ≤ m₀) : 1 ≤ B k := hB₀.trans (hmono k m₀ hk hmN)
  have hgap (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m₀) :
      γ * ((j - i : ℕ) : ℝ) ≤ B i - B j ∧
      B i - B j ≤ 2 * γ * ((j - i : ℕ) : ℝ) :=
    remaining_spacing hn hL₂ (hremain i (hij.trans (hj.trans hmN)))
      (hremain j (hj.trans hmN)) hij (hB j hj)
  have hmar (k : ℕ) (hk : k ≤ m₀) : LocMargin L s.N k (t 0) (t 0) (B k) Pper := by
    apply margin_down hn hL₂ (hremain k (hk.trans hmN)) (hremain m₀ hmN)
      hk hB₀ hPper' ?_
    · exact ⟨hmargin.choose, hmargin.choose_spec.2⟩
    · have hh : Qmin ≤ B m₀ := by dsimp [Bmin] at hBmin; linarith only [hBmin, hBc, hBt, hR]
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
    ⟨φ, L, hLpos, hcomp, m₀, hm₀.le, B, fun k hk => zero_lt_one.trans_le (hB k hk),
      μ, Q, hQne, S, hS, fun k hk x y he hx => saturation hLpos hcomp hk hm₀.le S hSat he hx⟩
  have hsum' : (W.levels.map (fun l => B l ^ (-(1 / 2 : ℝ)))).sum ≤ Csum := by
    have hh := hsum m₀ B hB₀ (fun i j hij hj => (hgap i j hij hj).1)
    have hh' : B m₀ ^ (1 / 3 - 1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB₀
        (show (1 / 3 - 1 / 2 : ℝ) ≤ 0 by norm_num)
    exact hh.trans ((mul_le_mul_of_nonneg_left hh' hCsum).trans_eq (mul_one _))
  have hrat (k : ℕ) (hk : k ≤ m₀) :
      let l := costNextLevel B k
      1 / 2 ≤ B k / B l ∧ B k / B l ≤ 1 ∧
        1 - B k / B l ≤ 4 * γ * B k ^ (-(1 / 3 : ℝ)) ∧ B l ≤ 2 * B k :=
    hratio B k (hRB.trans (hmono k m₀ hk hmN))
      (fun u hu => ⟨hmono u k hu (hk.trans hmN), (hgap u k hu hk).2⟩)
  have input : AngularInputs (rectChain t t) K.grid B
      ((rectChain t t).locHistoryLaw (n := n) K.grid b β J) m₀ m Ct Cc := by
    apply angularInputs_rect
    · intro l h hJ hk hdepth
      have hBk := hmono (l + h) m₀ hk hmN
      exact htensor β b B Y setup J t t ht ht hadm l h hJ
        (hBtB.trans hBk) (hmar _ hk) hdepth
    · intro l h hJ hk hdepth
      have hBk := hmono (l + h) m₀ hk hmN
      exact hchord β b B Y setup J t t ht ht hadm l h hJ
        (by dsimp [Bmin] at hBmin; linarith) (hmar _ hk) hdepth
  have input' : AngularInputs X W.g W.B W.μ W.m m Ct Cc := by
    rw [show W.g = K.grid from hg.symm]
    exact input
  have data := angularSteps_of_inputs W (by dsimp [m]; linarith : 1 ≤ m)
    hCt hCc hγ.le hB hrat input'
  have hres := path_moment_bound W E he hE hp hCs hCang hCsum hspeed hsum' data i hi
  have hh := (path_pair_eq W E p i hi K.grid hg.symm).le.trans hres
  dsimp only at hh ⊢
  convert hh using 1
  congr!

end SigmaModel





