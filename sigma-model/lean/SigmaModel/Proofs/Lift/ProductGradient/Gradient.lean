module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Lift.ProductGradient.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Lift.ProductGradient.Norms

/-!
# LiftProductGradient

The lag recurrence of L4287–L4288, followed by backward Gronwall and the
reciprocal stiffness sum (L4289). Monotonicity supplies the real moments.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel

open SpinPredictionBounds

private theorem peak_bound (G : ℕ → ℝ) (i k : ℕ) (hi : i ≤ k) (hG : 0 ≤ G i) :
    G i ≤ (((Finset.Icc i k).sup (fun j => (G j).toNNReal) : ℝ≥0) : ℝ) := by
  rw [← Real.coe_toNNReal _ hG]
  exact_mod_cast Finset.le_sup (f := fun j => (G j).toNNReal)
    (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)

theorem LiftProductGradient.proof_of (hLag : LiftProductLag.Stmt) :
    LiftProductGradient.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨L₀, hLag⟩ := hLag n hn φ A F hφ
  refine ⟨L₀, ?_⟩
  intro L _ hL hL₀ hdy K C_L σpoly d c C hreg hpoly hc hcC P Dlog H M₀ hP hH hM₀ p hp _
  obtain ⟨m, hm⟩ := exists_nat_ge p
  let q : ℕ := 2 * m
  have hpq : p ≤ (q : ℝ) := by dsimp [q]; push_cast; linarith
  have hq : 2 ≤ (q : ℝ) := hp.trans hpq
  have hqeven : Even q := ⟨m, by dsimp [q]; omega⟩
  obtain ⟨a, ha, hLag⟩ := hLag L hL hL₀ hdy K C_L σpoly d c C hreg hpoly hc hcC
    P Dlog H M₀ hP hH hM₀ q hq (fun _ => ⟨q, hqeven, rfl⟩)
  obtain ⟨S, T, hS, hT, hsum⟩ :=
    LiftProductGradient.remaining_reciprocal_log_budget hn hL hM₀.le
  let W := a * S
  let Cgrowth := 1 + a * Real.exp W + W
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨Cgrowth, by dsimp [Cgrowth]; positivity, ?_⟩
  intro Jorder Cjet
  obtain ⟨P₀, hP₀, hLag⟩ := hLag Jorder Cjet
  refine ⟨P₀, hP₀, ?_⟩
  intro Pper hPper
  obtain ⟨B₀, hB₀, hLag⟩ := hLag Pper hPper
  refine ⟨max B₀ T, hB₀.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree J m₀ t w _ _ hκ hκ₀ hfree hHist hB D hFamily
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  have hsc := hHist.1
  have hmN : m₀ ≤ s.N := hHist.2.2.2.2.1.le.trans hHist.2.1.le
  have hsL : s.L = L := congrArg StepScales.L hsc.1
  have hsH : s.H = H := congrArg StepScales.H hsc.1
  have hb (j : ℕ) (hj : j ≤ s.N) : 0 < b j :=
    zero_lt_one.trans_le (Tools.one_le_strength (by rw [hsL]; exact (gamma_pos hn hL).le)
      (by rwa [hsH]) (hsc.2.2.2 j hj).1)
  have hsteps (j : ℕ) (hj : j < J) : (K.grid j).IsRegular A ∧ 0 < b j :=
    ⟨by rw [hreg.2.1]; exact hreg.1, hb j (hj.le.trans hHist.2.1.le)⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid A b β J X hHist.2.1.compatible hsteps).1
  have hscale (j : ℕ) (hj : j ≤ s.N) :=
    (hsc.2.2.2 j hj).2
  have hlarge (j : ℕ) (hj : j ≤ m₀) : T ≤ B j :=
    ((le_max_right B₀ T).trans hB).trans
      (remaining_anti hn hL (hscale j (hj.trans hmN)).1 (hscale m₀ hmN).1 hj)
  intro X' μ' k hk v
  obtain ⟨hMem, hRec⟩ := hLag s β b B Y κ Cfree J m₀ t w hκ hκ₀ hfree hHist
    ((le_max_left B₀ T).trans hB) D hFamily k hk v
  let initial := Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
    (fun x (_ : Unit) => liftAtSite v x) e ()‖ ^ 2)
  let G := fun i => liftProductGradNorm X μ q D i k v
  let Gplus := fun i => (((Finset.Icc i k).sup (fun j => (G j).toNNReal) : ℝ≥0) : ℝ)
  let wgt := fun j => a * max ((b j)⁻¹) 0
  have hwgt (j : ℕ) : 0 ≤ wgt j := mul_nonneg ha.le (le_max_right _ _)
  have hw_eq (j : ℕ) (hj : j < k) : wgt j = a * (b j)⁻¹ := by
    dsimp [wgt]
    rw [max_eq_left (inv_nonneg.mpr (hb j (hj.le.trans (hk.trans hmN))).le)]
  have hRec' (j : ℕ) (hj : j ≤ k) : Gplus j ^ 2 ≤ a * initial ^ 2 +
      ∑ l ∈ Finset.Ico j k, wgt l * Gplus (l + 1) ^ 2 := by
    have hh := hRec j hj
    change Gplus j ^ 2 ≤ a * initial ^ 2 +
      a * ∑ l ∈ Finset.Ico j k, (b l)⁻¹ * Gplus (l + 1) ^ 2 at hh
    refine hh.trans_eq ?_
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [hw_eq l (Finset.mem_Ico.mp hl).2]
    ring
  constructor
  · intro i hi e
    exact (hMem i hi e).mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  · intro i hi
    have hGmono : liftProductGradNorm X μ p D i k v ≤ G i := by
      unfold G liftProductGradNorm
      simp only [dite_eq_left hi]
      exact Bg.MixedNorm.squareNorm_mono_moment hpq (hMem i hi)
    have hG : 0 ≤ G i := by
      unfold G liftProductGradNorm
      simp only [dite_eq_left hi, Bg.MixedNorm.squareNorm]
      exact Real.sqrt_nonneg _
    have hratio : 1 ≤ B i / B k := by
      apply (one_le_div (show 0 < B k by linarith [hlarge k hk])).2
      exact remaining_anti hn hL (hscale i (hi.trans (hk.trans hmN))).1
        (hscale k (hk.trans hmN)).1 hi
    have hBudget : (∑ j ∈ Finset.Ico i k, wgt j) ≤
        W * (1 + Real.log (B i / B k)) := by
      calc
        _ = a * ∑ j ∈ Finset.Ico i k, (b j)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => hw_eq j (Finset.mem_Ico.mp hj).2
        _ ≤ a * (S * (1 + Real.log (B i / B k))) :=
          mul_le_mul_of_nonneg_left
            (hsum β b B k (hlarge k hk) (fun j hj => hscale j (hj.trans (hk.trans hmN))) i hi)
            ha.le
        _ = _ := by dsimp [W]; ring
    exact hGmono.trans ((peak_bound G i k hi hG).trans
      (LiftProductGradient.backwardGronwall_power_bound Gplus wgt k i hi ha hW
        (Real.sqrt_nonneg _) hratio hwgt hRec' hBudget))

end SigmaModel

