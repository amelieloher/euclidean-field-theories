module

public import Phi44Eps.Proofs.S1314.Sources.Euler
import Mathlib.Tactic.Linarith

/-!
# The equation of the mean of `⟨h,φ⟩`

Paper `paper/phi44eps.tex`, lines 5404–5418. If the laws move with the rate `K`, then `E = eulerJet W`, `W = log Z`, solves `∂_r E = ½ tr(K ∂²E) + ⟨∂W, K ∂E⟩ - 2 E_h[½⟨φ,Kφ⟩]`. The operator is applied to `∑_x h(x) ∂_xW` term by
term (`linOp_shiftJet`), and applied to the functions `n ∂ⁿW` it gives `(n+2) ∂ⁿ` of `E_h[½⟨φ,Kφ⟩]` (`linOp_degree`).
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {s : Set ℝ} {μ : ℝ → Field → Measure Field} {K : ℝ → Site → ℝ} {n : ℕ} {r : ℝ} {h : Field}

/-- One term of the drift is symmetric. -/
private theorem tsum_driftTerm_compl {Q : Site → ℝ} (hQ : ∀ y, Q (-y) = Q y) (W : SourceJet) (h : Field) (q : Fin n → Field) (I : Finset (Fin n)) :
    ∑' y, driftTerm Q W W Iᶜ h q y = ∑' y, driftTerm Q W W I h q y := by
  rw [← (Equiv.prodComm Site Site).tsum_eq fun y => driftTerm Q W W Iᶜ h q y]
  exact tsum_congr fun y => (driftTerm_comm hQ W W h q I y).symm

/-- The operator, applied to `n ∂ⁿW`. -/
theorem linOp_degree {Q : Site → ℝ} (hQ : ∀ y, Q (-y) = Q y) (W : SourceJet) (h : Field) (q : Fin n → Field) :
    linOp Q W (fun n h q => n * W n h q) n h q = (n + 2) * (jetTrace Q W n h q / 2 + jetDrift Q W W n h q / 2) := by
  have h1 : jetTrace Q (fun n h q => n * W n h q) n h q = (n + 2) * jetTrace Q W n h q := by
    rw [jetTrace, jetTrace, ← tsum_mul_left]
    exact tsum_congr fun y => by push_cast; ring
  have h2 : jetDrift Q W (fun n h q => n * W n h q) n h q = ∑ I : Finset (Fin n), (Iᶜ.card + 1 : ℝ) * ∑' y, driftTerm Q W W I h q y := by
    rw [jetDrift_eq]
    refine sum_congr rfl fun I _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by simp only [driftTerm]; push_cast; ring
  have h3 : ∑ I : Finset (Fin n), (Iᶜ.card + 1 : ℝ) * ∑' y, driftTerm Q W W I h q y = ∑ I : Finset (Fin n), (I.card + 1 : ℝ) * ∑' y, driftTerm Q W W I h q y :=
    Fintype.sum_equiv (Equiv.ofBijective _ compl_involutive.bijective) _ _ fun I => by
      change _ = (Iᶜ.card + 1 : ℝ) * ∑' y, driftTerm Q W W Iᶜ h q y
      rw [tsum_driftTerm_compl hQ]
  have h4 : ∑ I : Finset (Fin n), (Iᶜ.card + 1 : ℝ) * ∑' y, driftTerm Q W W I h q y + ∑ I : Finset (Fin n), (I.card + 1 : ℝ) * ∑' y, driftTerm Q W W I h q y = (n + 2) * jetDrift Q W W n h q := by
    rw [← sum_add_distrib, jetDrift_eq, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    have h5 : (I.card : ℝ) + Iᶜ.card = n := by exact_mod_cast (by rw [card_add_card_compl, Fintype.card_fin] : #I + #Iᶜ = n)
    rw [← h5]
    ring
  rw [linOp, h1, h2]
  linarith

/-- The operator, applied to a derivative of `log Z`. -/
theorem linOp_shiftJet (hμ : LawFam s μ) (hK : FastFam s K) (hKs : ∀ z, K r (-z) = K r z) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (x : Site) :
    linOp (K r) (logJet (μ r)) (shiftJet (logJet (μ r)) (Pi.single x 1)) n h q = pairJet (K r) (μ r) (n + 1) h (Fin.snoc (α := fun _ => Field) q (Pi.single x 1)) := by
  have hE := hμ.moments r hr h hh
  have hu := finite_support_single x
  have hlW := isLinear_logJet hμ hr hh
  have hS : RapidFam s (fun r => shiftJet (logJet (μ r)) (Pi.single x 1)) 1 := rapid_shiftJet hμ.rapid x
  have hlS (m : ℕ) : IsLinearAt (shiftJet (logJet (μ r)) (Pi.single x 1)) (m + 1) h := linear_shiftJet (hlW _) hu
  have a1 := (summable_traceTerm hK hS (hlS _) hr hn hh hq).hasSum
  have a2 (I : Finset (Fin n)) := (summable_driftTerm' hK hμ.rapid hS hlW hlS hr hn hh I hq).hasSum
  have a3 (I : Finset (Fin n)) := (summable_driftTerm' hK hS hμ.rapid hlS hlW hr hn hh I hq).hasSum
  have h3 := (a1.add ((hasSum_sum (s := univ) fun I _ => a2 I).add (hasSum_sum (s := univ) fun I _ => a3 I))).mul_left (1 / 2)
  have e1 : ∑ I, ∑' w, driftTerm (K r) (shiftJet (logJet (μ r)) (Pi.single x 1)) (logJet (μ r)) I h q w = ∑ I, ∑' w, driftTerm (K r) (logJet (μ r)) (shiftJet (logJet (μ r)) (Pi.single x 1)) I h q w :=
    jetDrift_comm hKs (logJet (μ r)) (shiftJet (logJet (μ r)) (Pi.single x 1)) h q
  have h1 := (summable_pairTerm hμ hK hr (Nat.le_add_left 1 n) hh (finite_snoc' hq hu)).hasSum.mul_left (1 / 2)
  have h4 := h1.unique (h3.congr_fun fun w => ?_)
  · rw [pairJet, h4, e1, linOp, jetDrift_eq]
    change _ = 1 / 2 * (jetTrace (K r) (shiftJet (logJet (μ r)) (Pi.single x 1)) n h q + _)
    ring
  · rw [pairTerm, pairCum_snoc_eq hE hq _ _ hu]
    simp only [traceTerm, driftTerm, shiftJet, logJet, mul_add, mul_sum, sum_add_distrib]
    refine congrArg₂ (· + ·) (by ring) (congrArg₂ (· + ·) (sum_congr rfl fun I _ => by ring) (sum_congr rfl fun I _ => by ring))

/-- The operator uses only the derivatives of order at least one at the source `h`, in directions with finite support. -/
theorem linOp_congr_finite (Q : Site → ℝ) (W : SourceJet) {T T' : SourceJet} (hT : ∀ m, 1 ≤ m → ∀ q : Fin m → Field, (∀ i, (q i).support.Finite) → T m h q = T' m h q) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    linOp Q W T n h q = linOp Q W T' n h q := by
  have h1 : jetTrace Q T n h q = jetTrace Q T' n h q := tsum_congr fun y => congrArg _ (hT _ (by omega) _ (finite_snoc' (finite_snoc' hq (finite_support_single _)) (finite_support_single _)))
  have h2 : jetDrift Q W T n h q = jetDrift Q W T' n h q := sum_congr rfl fun I _ => tsum_congr fun y => congrArg _ (hT _ (by omega) _ (finite_subfamilySnoc hq _ (finite_support_single _)))
  rw [linOp, linOp, h1, h2]

private theorem linOp_congr (Q : Site → ℝ) (W : SourceJet) {T T' : SourceJet} (hT : ∀ m (q : Fin m → Field), T m h q = T' m h q) (q : Fin n → Field) : linOp Q W T n h q = linOp Q W T' n h q := by
  simp only [linOp, jetTrace, jetDrift, hT]

theorem linOp_add (hK : FastFam s K) {W T T' : ℝ → SourceJet} {u p p' : ℕ} (hW : RapidFam s W u) (hT : RapidFam s T p) (hT' : RapidFam s T' p') (hlW : ∀ m, IsLinearAt (W r) (m + 1) h)
    (hlT : ∀ m, IsLinearAt (T r) (m + 1) h) (hlT' : ∀ m, IsLinearAt (T' r) (m + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    linOp (K r) (W r) (fun n h q => T r n h q + T' r n h q) n h q = linOp (K r) (W r) (T r) n h q + linOp (K r) (W r) (T' r) n h q := by
  have h1 : jetTrace (K r) (fun n h q => T r n h q + T' r n h q) n h q = jetTrace (K r) (T r) n h q + jetTrace (K r) (T' r) n h q := by
    refine Eq.trans ?_ ((summable_traceTerm hK hT (hlT _) hr hn hh hq).tsum_add (summable_traceTerm hK hT' (hlT' _) hr hn hh hq))
    exact tsum_congr fun y => by simp only [traceTerm]; ring
  have h2 : jetDrift (K r) (W r) (fun n h q => T r n h q + T' r n h q) n h q = jetDrift (K r) (W r) (T r) n h q + jetDrift (K r) (W r) (T' r) n h q := by
    rw [jetDrift_eq, jetDrift_eq, jetDrift_eq, ← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    rw [← (summable_driftTerm' hK hW hT hlW hlT hr hn hh I hq).tsum_add (summable_driftTerm' hK hW hT' hlW hlT' hr hn hh I hq)]
    exact tsum_congr fun y => by simp only [driftTerm]; ring
  rw [linOp, linOp, linOp, h1, h2]
  ring

private theorem linOp_sourceTerm (hμ : LawFam s μ) (hK : FastFam s K) (hKs : ∀ z, K r (-z) = K r z) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (y : Site × Site) :
    linOp (K r) (logJet (μ r)) (sourceTerm (logJet (μ r)) y) n h q = sourceTerm (pairJet (K r) (μ r)) y n h q := by
  by_cases hy : y.1 = y.2
  · have h1 := linOp_const_mul (K r) (logJet (μ r)) (shiftJet (logJet (μ r)) (Pi.single y.1 1)) (h y.1) n h q
    rw [linOp_shiftJet hμ hK hKs hr hn hh hq] at h1
    have e : ∀ m (q : Fin m → Field), sourceTerm (logJet (μ r)) y m h q = (fun n h' q => h y.1 * shiftJet (logJet (μ r)) (Pi.single y.1 1) n h' q : SourceJet) m h q := fun m q => ite_eq_left hy
    rw [linOp_congr (T' := fun n h' q => h y.1 * shiftJet (logJet (μ r)) (Pi.single y.1 1) n h' q) _ _ e, h1, sourceTerm, ite_eq_left hy]
    rfl
  · have e : ∀ m (q : Fin m → Field), sourceTerm (logJet (μ r)) y m h q = (fun n h q => 0 * logJet (μ r) n h q : SourceJet) m h q := fun m q => (ite_eq_right hy).trans (zero_mul _).symm
    rw [linOp_congr (T' := fun n h q => 0 * logJet (μ r) n h q) _ _ e, linOp_const_mul, zero_mul, sourceTerm, ite_eq_right hy]

/-- **The equation of the mean of `⟨h,φ⟩`.** -/
theorem hasDerivAt_eulerJet {a b : ℝ} (hab : Set.Ioo a b ⊆ s) (hμ : LawFam s μ) (hm : MovesWith s μ K) (hK : FastFam s K) (hKs : ∀ r ∈ s, ∀ z, K r (-z) = K r z)
    (hr : r ∈ Set.Ioo a b) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun r => eulerJet (logJet (μ r)) n h q) (linOp (K r) (logJet (μ r)) (eulerJet (logJet (μ r))) n h q - 2 * pairJet (K r) (μ r) n h q) r := by
  obtain ⟨A, hA, hg⟩ := exists_growsBy hh
  have hrs := hab hr
  have hV := rapid_pairJet hμ hK
  obtain ⟨u, hu, hb⟩ := (majorized_sourceTerm hV).exists_bound (n := n) (fun r hr h hh y => linear_sourceTerm (isLinear_pairJet hμ hK hr hh n) y) hn hq hA
  have hsum := (linear_tsum (fun y => linear_sourceTerm (isLinear_logJet hμ hrs hh n) y) fun x => (majorized_sourceTerm hμ.rapid).summable hrs hn hh x).1 q hq
  have h1 := hasDerivAt_tsum_of_bound hr hu (f := fun r y => sourceTerm (logJet (μ r)) y n h q) (f' := fun r y => sourceTerm (pairJet (K r) (μ r)) y n h q)
    (fun y t ht => by
      by_cases hy : y.1 = y.2
      · simp only [sourceTerm, hy, ite_true]
        exact (hm t (hab ht) (n + 1) (Nat.le_add_left 1 n) h hh _ (finite_snoc' hq (finite_support_single _))).const_mul _
      · simp only [sourceTerm, hy, ite_false]
        exact hasDerivAt_const _ _)
    (fun y t ht => hb t (hab ht) h hg y) hsum
  have h2 := ((hm r hrs n hn h hh q hq).const_mul (n : ℝ)).add h1
  refine h2.congr_deriv ?_
  have s2 := hasSum_linOp hK hμ.rapid (majorized_sourceTerm hμ.rapid) (isLinear_logJet hμ hrs hh) (fun y m => linear_sourceTerm (isLinear_logJet hμ hrs hh _) y) hrs hn hh hq
  simp only [linOp_sourceTerm hμ hK (hKs r hrs) hrs hn hh hq] at s2
  rw [s2.tsum_eq]
  have h3 := linOp_degree (hKs r hrs) (logJet (μ r)) h q
  rw [← pairJet_eq hμ hK hrs hn hh hq] at h3
  have h4 : linOp (K r) (logJet (μ r)) (eulerJet (logJet (μ r))) n h q = linOp (K r) (logJet (μ r)) (fun n h q => n * logJet (μ r) n h q) n h q +
      linOp (K r) (logJet (μ r)) (fun n h q => ∑' y, sourceTerm (logJet (μ r)) y n h q) n h q := by
    refine linOp_add hK hμ.rapid (T := fun r n h q => n * logJet (μ r) n h q) (T' := fun r n h q => ∑' y, sourceTerm (logJet (μ r)) y n h q) (rapid_degree hμ.rapid) (majorized_sourceTerm hμ.rapid).rapid
      (isLinear_logJet hμ hrs hh) (fun m => linearDir_const_mul (isLinear_logJet hμ hrs hh m) _) (fun m => ?_) hrs hn hh hq
    exact (linear_tsum (fun y => linear_sourceTerm (isLinear_logJet hμ hrs hh _) y) fun x => (majorized_sourceTerm hμ.rapid).summable hrs (Nat.le_add_left 1 m) hh x).2
  rw [h4, h3]
  ring

end Phi44Eps.Proofs.SourceFlow
