module

public import SigmaModel.Proofs.Bg.Lp.Square.CellSquare
public import SigmaModel.Statements.Bg.Lp.MartingaleLq
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Orthogonal increments and martingales in `L^q`

Proves `OrthogonalLq.Stmt` and `MartingaleLq.Stmt` at L4995–L5016, using the quadratic bound
at L4226.

-/

public section

open MeasureTheory Finset

namespace SigmaModel.Bg

theorem OrthogonalLq.proof : OrthogonalLq.Stmt := by
  intro Ω E _ _ _ μ S N q hq h0 hD hz
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    obtain ⟨hprev, hbound⟩ := ih (fun i hi => hD i (by omega)) (fun i hi => hz i (by omega))
    have hN := hD N (Nat.lt_succ_self N)
    have e : S (N + 1) = S N + (S (N + 1) - S N) := by abel
    refine ⟨by rw [e]; exact hprev.add hN, ?_⟩
    have hstep := LpCellSquare.proof.1 Ω E μ q (S N) (S (N + 1) - S N) hq hprev hN
    rw [← e] at hstep
    simp only [Pi.sub_apply, hz N (Nat.lt_succ_self N), mul_zero, add_zero] at hstep
    rw [sum_range_succ, mul_add]
    linarith

private theorem cancellation {Ω E : Type*} [m : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m} {S : ℕ → Ω → E} (hS : Martingale S ℱ μ)
    {q : ℝ} (hq : 2 ≤ q) (i : ℕ)
    (hi : Integrable (fun ω => ‖S i ω‖ ^ (q - 2) *
      inner ℝ (S i ω) (S (i + 1) ω - S i ω)) μ) :
    (∫ ω, ‖S i ω‖ ^ (q - 2) * inner ℝ (S i ω) (S (i + 1) ω - S i ω) ∂μ) = 0 := by
  let T : Ω → E := fun ω => ‖S i ω‖ ^ (q - 2) • S i ω
  let U : Ω → E := S (i + 1) - S i
  have hT : StronglyMeasurable[ℱ i] T :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hq)).comp_stronglyMeasurable
      (hS.stronglyMeasurable i).norm).smul (hS.stronglyMeasurable i)
  have hU : Integrable U μ := (hS.integrable (i + 1)).sub (hS.integrable i)
  have hU0 : μ[U | ℱ i] =ᵐ[μ] 0 := by
    refine (condExp_sub (hS.integrable (i + 1)) (hS.integrable i) (ℱ i)).trans ?_
    filter_upwards [hS.condExp_ae_eq (Nat.le_succ i), hS.condExp_ae_eq (le_refl i)]
      with ω hnext hcurrent
    simp only [Pi.sub_apply, Pi.zero_apply, hnext, hcurrent, sub_self]
  have hTU : Integrable (fun ω => inner ℝ (T ω) (U ω)) μ := by
    simpa only [T, U, Pi.sub_apply, real_inner_smul_left] using hi
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (m := ℱ i) (innerSL ℝ) hT hTU hU
  change μ[fun ω => inner ℝ (T ω) (U ω) | ℱ i] =ᵐ[μ]
    (fun ω => inner ℝ (T ω) (μ[U | ℱ i] ω)) at hpull
  have hzero : μ[fun ω => inner ℝ (T ω) (U ω) | ℱ i] =ᵐ[μ] 0 :=
    hpull.trans (hU0.mono fun ω hω => by simp [hω])
  have h := integral_congr_ae hzero
  rw [integral_condExp (ℱ.le i)] at h
  simp only [Pi.zero_apply, integral_zero] at h
  simpa only [T, U, Pi.sub_apply, real_inner_smul_left] using h

theorem MartingaleLq.proof : MartingaleLq.Stmt := by
  intro Ω E m _ _ _ μ _ ℱ S N q hq hS h0 hD
  have hmem (n : ℕ) (hn : n ≤ N) : MemLp (S n) (ENNReal.ofReal q) μ := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : S (n + 1) = S n + (S (n + 1) - S n) := by abel
      rw [e]
      exact (ih (Nat.le_of_succ_le hn)).add (hD n hn)
  refine OrthogonalLq.proof Ω E μ S N q hq h0 hD fun i hi => ?_
  apply cancellation hS hq i
  exact LpSquare.integrable_pairing hq (hmem i hi.le) (hD i hi)

end SigmaModel.Bg
