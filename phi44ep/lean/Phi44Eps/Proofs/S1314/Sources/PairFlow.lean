module

public import Phi44Eps.Proofs.S1314.Sources.LinOp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mean of a quadratic form solves the linear equation

Paper `paper/phi44eps.tex`, line 5158: "`T_R(h) = E_{R,h}[B]` solves (e.therm.linear)". Let the laws `μ_r` move with the rate `K_r`: the derivative of `log Z_r` in `r` is `½ ∑ K_r(a-b) E[φ(a)φ(b)]`. For a second even kernel `P_r` the function
`U_r(h) = ½ ∑ P_r(y-z) E_{r,h}[φ(y)φ(z)]` then has the derivative `½ tr(K_r ∂²U_r) + ⟨∂W_r, K_r ∂U_r⟩ + ½ ∑ P_r'(y-z) E_{r,h}[φ(y)φ(z)]` (`hasDerivAt_pairJet`). Proof: term by term the derivative is a cumulant with the two products `φ(a)φ(b)` and `φ(y)φ(z)`,
and this cumulant is symmetric in the two products.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {s : Set ℝ} {μ : ℝ → Field → Measure Field} {P K : ℝ → Site → ℝ} {n : ℕ} {r : ℝ} {h : Field}

/-- The laws move with the rate `K`: `∂_r log Z_r = ½ ∑ K_r(a-b) E_r[φ(a)φ(b)]`, for the derivatives in the source. -/
@[expose] def MovesWith (s : Set ℝ) (μ : ℝ → Field → Measure Field) (K : ℝ → Site → ℝ) : Prop :=
  ∀ r ∈ s, ∀ n, 1 ≤ n → ∀ h, IsSource h → ∀ q : Fin n → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => logJet (μ r) n h q) (pairJet (K r) (μ r) n h q) r

/-- The derivative of one term, for a fixed kernel. -/
@[expose] noncomputable def moveTerm (P : Site → ℝ) (W V : SourceJet) (y : Site × Site) : SourceJet := fun n h q =>
  traceTerm P V y n h q + ∑ I : Finset (Fin n), (driftTerm P V W I h q y + driftTerm P W V I h q y)

theorem isLinear_logJet (hμ : LawFam s μ) (hr : r ∈ s) (hh : IsSource h) (m : ℕ) : IsLinearAt (logJet (μ r)) (m + 1) h := (hμ.jet r hr).linear (m + 1) (Nat.le_add_left 1 m) h hh

theorem isLinear_pairJet (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) (hh : IsSource h) (m : ℕ) : IsLinearAt (pairJet (P r) (μ r)) (m + 1) h := linear_pairJet hμ hP hr (Nat.le_add_left 1 m) hh

private theorem hasDerivAt_pairCum (hμ : LawFam s μ) (hm : MovesWith s μ K) (hs : s ∈ 𝓝 r) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (y z : Site) :
    HasDerivAt (fun r => pairCum (μ r h) y z q)
      (pairJet (K r) (μ r) (n + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y 1)) (Pi.single z 1)) +
        ∑ I : Finset (Fin n), (pairJet (K r) (μ r) _ h (subfamilySnoc q I (Pi.single y 1)) * logJet (μ r) _ h (subfamilySnoc q Iᶜ (Pi.single z 1)) +
          logJet (μ r) _ h (subfamilySnoc q I (Pi.single y 1)) * pairJet (K r) (μ r) _ h (subfamilySnoc q Iᶜ (Pi.single z 1)))) r := by
  have hr := mem_of_mem_nhds hs
  have h1 := (hm r hr _ (Nat.le_add_left 1 (n + 1)) h hh _ (finite_snoc' (finite_snoc' hq (finite_support_single y)) (finite_support_single z))).add
    (HasDerivAt.fun_sum (u := univ) fun (I : Finset (Fin n)) _ => (hm r hr _ (Nat.le_add_left 1 I.card) h hh _ (finite_subfamilySnoc hq I (finite_support_single y))).mul (hm r hr _ (Nat.le_add_left 1 Iᶜ.card) h hh _ (finite_subfamilySnoc hq Iᶜ (finite_support_single z))))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hs] with t ht
  exact pairCum_eq (hμ.moments t ht h hh) hq y z

private theorem moveTerm_eq (Q : Site → ℝ) (W V : SourceJet) (y : Site × Site) {q : Fin n → Field} : moveTerm Q W V y n h q =
    Q (y.1 - y.2) * (V (n + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) (Pi.single y.2 1)) +
      ∑ I : Finset (Fin n), (V _ h (subfamilySnoc q I (Pi.single y.1 1)) * W _ h (subfamilySnoc q Iᶜ (Pi.single y.2 1)) + W _ h (subfamilySnoc q I (Pi.single y.1 1)) * V _ h (subfamilySnoc q Iᶜ (Pi.single y.2 1)))) := by
  simp only [moveTerm, traceTerm, driftTerm, mul_add, mul_sum, mul_assoc]

/-- The derivative of one term is the operator, applied to this term. -/
private theorem moveTerm_eq_linOp (hμ : LawFam s μ) (hP : FastFam s P) (hK : FastFam s K) (hKs : ∀ z, K r (-z) = K r z) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (y : Site × Site) :
    moveTerm (P r) (logJet (μ r)) (pairJet (K r) (μ r)) y n h q = linOp (K r) (logJet (μ r)) (pairTerm (P r) (μ r) y) n h q := by
  have hE := hμ.moments r hr h hh
  have hf1 := finite_snoc' (finite_snoc' hq (finite_support_single y.1)) (finite_support_single y.2)
  have hsum (m : ℕ) (v : Fin (m + 1) → Field) (hv : ∀ i, (v i).support.Finite) : HasSum (fun w => (1 / 2) * pairTerm (K r) (μ r) w (m + 1) h v) (pairJet (K r) (μ r) (m + 1) h v) :=
    (summable_pairTerm hμ hK hr (Nat.le_add_left 1 m) hh hv).hasSum.mul_left _
  -- the left side, as a sum over `w`
  have h1 : HasSum (fun w : Site × Site => P r (y.1 - y.2) * ((1 / 2) * (K r (w.1 - w.2) * quadCum (μ r h) w.1 w.2 y.1 y.2 q))) (moveTerm (P r) (logJet (μ r)) (pairJet (K r) (μ r)) y n h q) := by
    rw [moveTerm_eq]
    refine HasSum.mul_left _ ?_
    have h2 := (hsum _ _ hf1).add (hasSum_sum (s := univ) fun (I : Finset (Fin n)) _ =>
      ((hsum _ _ (finite_subfamilySnoc hq I (finite_support_single y.1))).mul_right (logJet (μ r) _ h (subfamilySnoc q Iᶜ (Pi.single y.2 1)))).add
        ((hsum _ _ (finite_subfamilySnoc hq Iᶜ (finite_support_single y.2))).mul_left (logJet (μ r) _ h (subfamilySnoc q I (Pi.single y.1 1)))))
    refine h2.congr_fun fun w => ?_
    rw [quadCum_comm, quadCum_eq hE hq]
    simp only [pairTerm, logJet, mul_add, mul_sum, sum_add_distrib]
    rw [add_comm (∑ I, _) (∑ I, _)]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (sum_congr rfl fun I _ => by ring) (sum_congr rfl fun I _ => by ring))
  -- the right side
  have hT : RapidFam s (fun r => pairTerm (P r) (μ r) y) 2 := (majorized_pairTerm hμ hP).single y
  have hlW := isLinear_logJet hμ hr hh
  have hlT (m : ℕ) : IsLinearAt (pairTerm (P r) (μ r) y) (m + 1) h := linear_pairTerm hμ hr hh (P r) y
  have a1 := (summable_traceTerm hK hT (hlT _) hr hn hh hq).hasSum
  have a2 (I : Finset (Fin n)) := (summable_driftTerm' hK hμ.rapid hT hlW hlT hr hn hh I hq).hasSum
  have a3 (I : Finset (Fin n)) := (summable_driftTerm' hK hT hμ.rapid hlT hlW hr hn hh I hq).hasSum
  have h3 := (a1.add ((hasSum_sum (s := univ) fun I _ => a2 I).add (hasSum_sum (s := univ) fun I _ => a3 I))).mul_left (1 / 2)
  have e1 : ∑ I, ∑' w, driftTerm (K r) (pairTerm (P r) (μ r) y) (logJet (μ r)) I h q w = ∑ I, ∑' w, driftTerm (K r) (logJet (μ r)) (pairTerm (P r) (μ r) y) I h q w :=
    jetDrift_comm hKs (logJet (μ r)) (pairTerm (P r) (μ r) y) h q
  have h4 := h1.unique (h3.congr_fun fun w => ?_)
  · rw [h4, e1, linOp, jetDrift_eq]
    change 1 / 2 * (jetTrace (K r) (pairTerm (P r) (μ r) y) n h q + _) = _
    ring
  · rw [quadCum_eq hE hq]
    simp only [traceTerm, driftTerm, pairTerm, logJet, mul_add, mul_sum, sum_add_distrib]
    refine congrArg₂ (· + ·) (by ring) (congrArg₂ (· + ·) (sum_congr rfl fun I _ => by ring) (sum_congr rfl fun I _ => by ring))

/-- The derivatives of the terms have a common summable majorant. -/
private theorem majorized_moveTerm (hP : FastFam s P) {W V : ℝ → SourceJet} {u p : ℕ} (hW : RapidFam s W u) (hV : RapidFam s V p) : Majorized s (fun r y => moveTerm (P r) (W r) (V r) y) (u + p) := by
  have h1 := (majorized_trace hP hV).mono (Nat.le_add_left p u)
  have h2 := majorized_drift hP hW hV
  have h3 := (majorized_drift hP hV hW).mono (Nat.add_comm p u).le
  intro n hn N
  obtain ⟨C, hC, H⟩ := h1 n hn N
  obtain ⟨C', hC', H'⟩ := h2 n hn N
  obtain ⟨C'', hC'', H''⟩ := h3 n hn N
  refine ⟨C + (C'' + C'), by positivity, fun r hr A hA h hh x i y => ?_⟩
  have a1 := H r hr A hA h hh x i y
  have a2 := (le_abs_self _).trans (H' r hr A hA h hh x i y)
  have a3 := (le_abs_self _).trans (H'' r hr A hA h hh x i y)
  have a4 : |∑ I, (driftTerm (P r) (V r) (W r) I h (deltas x) y + driftTerm (P r) (W r) (V r) I h (deltas x) y)| ≤ _ :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ => abs_add_le _ _).trans_eq sum_add_distrib)
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add a1 (a4.trans (add_le_add a3 a2)))
    _ = _ := by ring

private theorem linear_moveTerm {Q : Site → ℝ} {W V : SourceJet} (hW : ∀ m, IsLinearAt W (m + 1) h) (hV : ∀ m, IsLinearAt V (m + 1) h) (y : Site × Site) : LinearDir fun q : Fin n → Field => moveTerm Q W V y n h q :=
  linearDir_add (linear_traceTerm Q (hV _) y) (linearDir_sum univ fun I _ => linearDir_add (linear_driftTerm Q (fun m _ => hV m) (fun m _ => hW m) I y) (linear_driftTerm Q (fun m _ => hW m) (fun m _ => hV m) I y))

/-- **The mean of a quadratic form solves the linear equation** (line 5158). -/
theorem hasDerivAt_pairJet {a b : ℝ} (hab : Set.Ioo a b ⊆ s) (hμ : LawFam s μ) (hm : MovesWith s μ K) (hK : FastFam s K) (hKs : ∀ r ∈ s, ∀ z, K r (-z) = K r z) (hP : FastFam s P) {P' : ℝ → Site → ℝ} (hP' : FastFam s P') (hd : ∀ r ∈ Set.Ioo a b, ∀ z, HasDerivAt (fun r => P r z) (P' r z) r)
    (hr : r ∈ Set.Ioo a b) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun r => pairJet (P r) (μ r) n h q) (pairJet (P' r) (μ r) n h q + linOp (K r) (logJet (μ r)) (pairJet (P r) (μ r)) n h q) r := by
  obtain ⟨A, hA, hg⟩ := exists_growsBy hh
  have hV := rapid_pairJet hμ hK
  obtain ⟨u, hu, hb⟩ := (majorized_pairTerm hμ hP').exists_bound (fun r hr h hh y => linear_pairTerm hμ hr hh _ y) hn hq hA
  obtain ⟨u', hu', hb'⟩ := (majorized_moveTerm hP hμ.rapid hV).exists_bound (fun r hr h hh y => linear_moveTerm (isLinear_logJet hμ hr hh) (isLinear_pairJet hμ hK hr hh) y) hn hq hA
  have hrs := hab hr
  have key := hasDerivAt_tsum_of_bound hr (hu.add hu') (f := fun r y => pairTerm (P r) (μ r) y n h q) (f' := fun r y => pairTerm (P' r) (μ r) y n h q + moveTerm (P r) (logJet (μ r)) (pairJet (K r) (μ r)) y n h q)
    (fun y t ht => by
      have h1 := (hd t ht (y.1 - y.2)).mul (hasDerivAt_pairCum hμ hm (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hab) hh hq y.1 y.2)
      rw [moveTerm_eq]
      exact h1)
    (fun y t ht => (abs_add_le _ _).trans (add_le_add (hb t (hab ht) h hg y) (hb' t (hab ht) h hg y))) (summable_pairTerm hμ hP hrs hn hh hq)
  refine (key.const_mul (1 / 2)).congr_deriv ?_
  have s1 := summable_pairTerm hμ hP' hrs hn hh hq
  have s2 := hasSum_linOp hK hμ.rapid (majorized_pairTerm hμ hP) (isLinear_logJet hμ hrs hh) (fun y m => linear_pairTerm hμ hrs hh (P r) y) hrs hn hh hq
  simp only [moveTerm_eq_linOp hμ hP hK (hKs r hrs) hrs hn hh hq]
  rw [s1.tsum_add s2.summable, s2.tsum_eq, mul_add]
  congr 1
  exact (linOp_const_mul _ _ (fun n h q => ∑' y, pairTerm (P r) (μ r) y n h q) (1 / 2) n h q).symm

end Phi44Eps.Proofs.SourceFlow
