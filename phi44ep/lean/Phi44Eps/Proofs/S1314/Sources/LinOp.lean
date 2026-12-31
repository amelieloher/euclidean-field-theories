module

public import Phi44Eps.Proofs.S1314.Sources.PairSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The linear operator of the equation (e.therm.linear)

Paper `paper/phi44eps.tex`, line 5160. `linOp K W T` is the right side `½ tr(K ∂²T) + ⟨∂W, K ∂T⟩`, through its derivatives in the source. For an even kernel the two factors of the drift can be exchanged (`jetDrift_comm`). The operator commutes with series that have a
summable majorant (`hasSum_linOp`).
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- The right side of the linear equation, through its derivatives in the source. -/
@[expose] noncomputable def linOp (K : Site → ℝ) (W T : SourceJet) : SourceJet := fun n h q => jetTrace K T n h q / 2 + jetDrift K W T n h q

theorem driftTerm_comm {K : Site → ℝ} (hK : ∀ y, K (-y) = K y) (W T : SourceJet) {n : ℕ} (h : Field) (q : Fin n → Field) (I : Finset (Fin n)) (y : Site × Site) : driftTerm K T W I h q y = driftTerm K W T Iᶜ h q y.swap := by
  have key (J : Finset (Fin n)) (hJ : J = I) : driftTerm K T W I h q y = K (y.2 - y.1) * W (Iᶜ.card + 1) h (subfamilySnoc q Iᶜ (Pi.single y.2 1)) * T (J.card + 1) h (subfamilySnoc q J (Pi.single y.1 1)) := by
    subst hJ
    rw [driftTerm, ← hK, neg_sub]
    ring
  exact key _ (compl_compl I)

theorem jetDrift_comm {K : Site → ℝ} (hK : ∀ y, K (-y) = K y) (W T : SourceJet) {n : ℕ} (h : Field) (q : Fin n → Field) : jetDrift K T W n h q = jetDrift K W T n h q := by
  rw [jetDrift_eq, jetDrift_eq]
  refine Fintype.sum_equiv (Equiv.ofBijective _ compl_involutive.bijective) _ _ fun I => ?_
  rw [← (Equiv.prodComm Site Site).tsum_eq fun y => driftTerm K W T _ h q y]
  exact tsum_congr fun y => driftTerm_comm hK W T h q I y

variable {ι : Type*} {s : Set ι} {n : ℕ} {r : ι} {h : Field} {K : ι → Site → ℝ} {W T : ι → SourceJet} {f : ι → Site × Site → SourceJet} {p u : ℕ}

theorem decay4_le_one (x : Site) : decay4 x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))

private theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := (mul_le_mul ha hb hb0 zero_le_one).trans_eq (one_mul 1)

private theorem abs_tsum_abs (f : Site × Site → ℝ) : abs (∑' y, abs (f y)) = ∑' y, abs (f y) := abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)

theorem pairDecay_le (x : Site) (y : Site × Site) : pairDecay x y ≤ 3 := by
  have h1 := mul_le_one_of (decay4_le_one (y.1 - x)) (decay4_nonneg (y.2 - x)) (decay4_le_one (y.2 - x))
  have h2 := mul_le_one_of (decay4_le_one (y.1 - x)) (decay4_nonneg (y.1 - y.2)) (decay4_le_one (y.1 - y.2))
  have h3 := mul_le_one_of (decay4_le_one (y.2 - x)) (decay4_nonneg (y.1 - y.2)) (decay4_le_one (y.1 - y.2))
  unfold pairDecay
  linarith

/-- The terms of a family with a common majorant have bounds of every power. -/
theorem Majorized.single (hf : Majorized s f p) (y : Site × Site) : RapidFam s (fun r => f r y) p := fun n hn N => by
  obtain ⟨C, hC, H⟩ := hf n hn N
  refine ⟨C * 3, fun r hr => ⟨by positivity, fun A hA h hh x i => (H r hr A hA h hh x i y).trans ?_⟩⟩
  have h1 := mul_le_mul_of_nonneg_left (pairDecay_le (x i) y) (mul_nonneg hC (size_nonneg hA p N x i))
  exact h1.trans_eq (by unfold size; ring)

/-- Fubini for the trace. -/
private theorem hasSum_trace_comm (hK : FastFam s K) (hf : Majorized s f p) (hl : ∀ y m, IsLinearAt (f r y) (m + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasSum (fun y => jetTrace (K r) (f r y) n h q) (jetTrace (K r) (fun n h q => ∑' y, f r y n h q) n h q) := by
  have hs : Summable fun z : (Site × Site) × (Site × Site) => traceTerm (K r) (f r z.2) z.1 n h q := by
    refine (linear_tsum (F := fun (z : (Site × Site) × (Site × Site)) q => traceTerm (K r) (f r z.2) z.1 n h q) (fun z => linear_traceTerm (K r) (hl _ _) _) fun x => Summable.of_norm ?_).1 q hq
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun w => ?_, ?_⟩
    · have := hf.summable hr (n := n + 1 + 1) (by omega) hh (Fin.snoc (α := fun _ => Site) (Fin.snoc (α := fun _ => Site) x w.1) w.2)
      simp only [deltas_snoc] at this
      exact (this.mul_left (K r (w.1 - w.2))).norm
    · refine ((majorized_trace hK hf.rapid_abs).summable hr hn hh x).norm.congr fun w => ?_
      simp only [traceTerm, norm_mul, Real.norm_eq_abs, tsum_mul_left, abs_tsum_abs]
  have e : jetTrace (K r) (fun n h q => ∑' y, f r y n h q) n h q = ∑' (w : Site × Site) (y : Site × Site), traceTerm (K r) (f r y) w n h q :=
    tsum_congr fun w => (tsum_mul_left (a := K r (w.1 - w.2))).symm
  rw [e, ← hs.tsum_comm']
  · exact hs.prod_symm.prod.hasSum
  · exact fun w => hs.prod_factor w
  · exact fun y => hs.prod_symm.prod_factor y

/-- Fubini for one term of the drift. -/
private theorem hasSum_drift_comm (hK : FastFam s K) (hW : RapidFam s W u) (hf : Majorized s f p) (hlW : ∀ m, IsLinearAt (W r) (m + 1) h) (hl : ∀ y m, IsLinearAt (f r y) (m + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) (I : Finset (Fin n))
    {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : HasSum (fun y => ∑' w, driftTerm (K r) (W r) (f r y) I h q w) (∑' w, driftTerm (K r) (W r) (fun n h q => ∑' y, f r y n h q) I h q w) := by
  have hs : Summable fun z : (Site × Site) × (Site × Site) => driftTerm (K r) (W r) (f r z.2) I h q z.1 := by
    refine (linear_tsum (F := fun (z : (Site × Site) × (Site × Site)) q => driftTerm (K r) (W r) (f r z.2) I h q z.1) (fun z => linear_driftTerm (K r) (fun m _ => hlW m) (fun m _ => hl _ m) I _) fun x => Summable.of_norm ?_).1 q hq
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun w => ?_, ?_⟩
    · have := hf.summable hr (n := Iᶜ.card + 1) (by omega) hh (subSites x Iᶜ w.2)
      simp only [← subfamilySnoc_deltas] at this
      exact (this.mul_left (K r (w.1 - w.2) * W r (I.card + 1) h (subfamilySnoc (deltas x) I (Pi.single w.1 1)))).norm
    · refine (majorized_driftTerm hK hW hf.rapid_abs hn hr hh I x).norm.congr fun w => ?_
      simp only [driftTerm, norm_mul, Real.norm_eq_abs, tsum_mul_left, abs_tsum_abs]
  have e : ∑' w, driftTerm (K r) (W r) (fun n h q => ∑' y, f r y n h q) I h q w = ∑' (w : Site × Site) (y : Site × Site), driftTerm (K r) (W r) (f r y) I h q w :=
    tsum_congr fun w => (tsum_mul_left (a := K r (w.1 - w.2) * W r (I.card + 1) h (subfamilySnoc q I (Pi.single w.1 1)))).symm
  rw [e, ← hs.tsum_comm']
  · exact hs.prod_symm.prod.hasSum
  · exact fun w => hs.prod_factor w
  · exact fun y => hs.prod_symm.prod_factor y

/-- **The operator commutes with a series that has a summable majorant.** -/
theorem hasSum_linOp (hK : FastFam s K) (hW : RapidFam s W u) (hf : Majorized s f p) (hlW : ∀ m, IsLinearAt (W r) (m + 1) h) (hl : ∀ y m, IsLinearAt (f r y) (m + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasSum (fun y => linOp (K r) (W r) (f r y) n h q) (linOp (K r) (W r) (fun n h q => ∑' y, f r y n h q) n h q) :=
  ((hasSum_trace_comm hK hf hl hr hn hh hq).div_const 2).add (hasSum_sum fun I _ => hasSum_drift_comm hK hW hf hlW hl hr hn hh I hq)

theorem linOp_const_mul (Q : Site → ℝ) (V U : SourceJet) (c : ℝ) (n : ℕ) (h : Field) (q : Fin n → Field) : linOp Q V (fun n h q => c * U n h q) n h q = c * linOp Q V U n h q := by
  have h1 : jetTrace Q (fun n h q => c * U n h q) n h q = c * jetTrace Q U n h q := by
    rw [jetTrace, jetTrace, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  have h2 : jetDrift Q V (fun n h q => c * U n h q) n h q = c * jetDrift Q V U n h q := by
    rw [jetDrift, jetDrift, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  rw [linOp, linOp, h1, h2]
  ring

theorem linOp_const_kernel (Q : Site → ℝ) (V U : SourceJet) (c : ℝ) (n : ℕ) (h : Field) (q : Fin n → Field) : linOp (fun z => c * Q z) V U n h q = c * linOp Q V U n h q := by
  have h1 : jetTrace (fun z => c * Q z) U n h q = c * jetTrace Q U n h q := by
    rw [jetTrace, jetTrace, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  have h2 : jetDrift (fun z => c * Q z) V U n h q = c * jetDrift Q V U n h q := by
    rw [jetDrift, jetDrift, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  rw [linOp, linOp, h1, h2]
  ring

end Phi44Eps.Proofs.SourceFlow
