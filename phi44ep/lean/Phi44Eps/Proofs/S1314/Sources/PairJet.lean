module

public import Phi44Eps.Proofs.S1314.Sources.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The mean of a quadratic form as a function of the source

Paper `paper/phi44eps.tex`, lines 5158–5165. For a family of laws `μ_r(h)` with cumulants that decay faster than every power (`LawFam`) and an even kernel `P` that decays faster than every power, `pairJet P μ` is the function `h ↦ ½ ∑_{y,z} P(y-z) E_h[φ(y)φ(z)]`
of the source, through its derivatives. In terms of the derivatives of `W = log Z` it is `½ tr(P ∂²W) + ½ ⟨∂W, P ∂W⟩` (`pairJet_eq`). It is a function of the source in the sense of Section 9 (`isSourceJet_pairJet`), it is local, and the bounds are uniform in the parameter.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- The cumulants of the laws `μ h`, as a function of the source. -/
@[expose] noncomputable def logJet (μ : Field → Measure Field) : SourceJet := fun _ h q => logZDeriv (μ h) q

theorem logZJet_eq (ε : ℝ) (g : ENNReal) (lam R : ℝ) : logZJet ε g lam R = logJet (cutLaw ε g lam R) := rfl

variable {ι : Type*} {s : Set ι}

/-- Laws whose cumulants are local functions of the source, with bounds of every power that are uniform in the parameter. -/
structure LawFam (s : Set ι) (μ : ι → Field → Measure Field) : Prop where
  moments : ∀ r ∈ s, ∀ h, IsSource h → HasExpMoments (μ r h)
  jet : ∀ r ∈ s, IsSourceJet (logJet (μ r))
  isLocal : ∀ r ∈ s, IsLocalJet (logJet (μ r))
  rapid : RapidFam s (fun r => logJet (μ r)) 1

/-- One term of `h ↦ ∑_{y,z} P(y-z) E_h[φ(y)φ(z)]`. -/
@[expose] noncomputable def pairTerm (P : Site → ℝ) (μ : Field → Measure Field) (y : Site × Site) : SourceJet := fun _ h q => P (y.1 - y.2) * pairCum (μ h) y.1 y.2 q

/-- The function `h ↦ ½ ∑_{y,z} P(y-z) E_h[φ(y)φ(z)]` of the source, through its derivatives. -/
@[expose] noncomputable def pairJet (P : Site → ℝ) (μ : Field → Measure Field) : SourceJet := fun n h q => (1 / 2) * ∑' y, pairTerm P μ y n h q

theorem insertionJet_eq (ε : ℝ) (g : ENNReal) (lam R r : ℝ) : insertionJet ε g lam R r = pairJet (flowKernel ε r) (cutLaw ε g lam R) := rfl

variable {μ : ι → Field → Measure Field} {P : ι → Site → ℝ}

theorem LawFam.subset (hμ : LawFam s μ) {s' : Set ι} (h : s' ⊆ s) : LawFam s' μ :=
  ⟨fun r hr => hμ.moments r (h hr), fun r hr => hμ.jet r (h hr), fun r hr => hμ.isLocal r (h hr), hμ.rapid.subset h⟩

/-- The term of the trace. -/
@[expose] noncomputable def traceTerm (Q : Site → ℝ) (T : SourceJet) (y : Site × Site) : SourceJet := fun n h q =>
  Q (y.1 - y.2) * T (n + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y.1 1)) (Pi.single y.2 1))

theorem pairTerm_eq {ν : Field → Measure Field} {h : Field} (hν : HasExpMoments (ν h)) {n : ℕ} {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) (K : Site → ℝ) (y : Site × Site) :
    pairTerm K ν y n h q = traceTerm K (logJet ν) y n h q + ∑ I : Finset (Fin n), driftTerm K (logJet ν) (logJet ν) I h q y := by
  simp only [pairTerm, pairCum_eq hν hq, mul_add, mul_sum, traceTerm, driftTerm, logJet, mul_assoc]

theorem linear_traceTerm (Q : Site → ℝ) {T : SourceJet} {n : ℕ} {h : Field} (hT : IsLinearAt T (n + 1 + 1) h) (y : Site × Site) : LinearDir fun q : Fin n → Field => traceTerm Q T y n h q := by
  intro q hq i u v a b hu hv
  have hup (w : Field) : snoc (snoc (Function.update q i w) (Pi.single y.1 1)) (Pi.single y.2 1) = Function.update (snoc (snoc q (Pi.single y.1 1)) (Pi.single y.2 1)) i.castSucc.castSucc w := by
    simp only [snoc, Fin.snoc_update]
  change Q (y.1 - y.2) * T (n + 1 + 1) h (snoc (snoc _ _) _) = a * (Q (y.1 - y.2) * T (n + 1 + 1) h (snoc (snoc _ _) _)) + b * (Q (y.1 - y.2) * T (n + 1 + 1) h (snoc (snoc _ _) _))
  simp only [hup]
  rw [hT _ (finite_snoc (finite_snoc hq (finite_support_single _)) (finite_support_single _)) _ u v a b hu hv]
  ring

theorem linearDir_sum {κ : Type*} {n : ℕ} (S : Finset κ) {F : κ → (Fin n → Field) → ℝ} (hF : ∀ k ∈ S, LinearDir (F k)) : LinearDir fun q => ∑ k ∈ S, F k q := by
  intro q hq i u v a b hu hv
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k hk => hF k hk q hq i u v a b hu hv

theorem linearDir_add {n : ℕ} {F G : (Fin n → Field) → ℝ} (hF : LinearDir F) (hG : LinearDir G) : LinearDir fun q => F q + G q := by
  intro q hq i u v a b hu hv
  have h1 := hF q hq i u v a b hu hv
  have h2 := hG q hq i u v a b hu hv
  simp only [h1, h2]
  ring

theorem linearDir_const_mul {n : ℕ} {F : (Fin n → Field) → ℝ} (hF : LinearDir F) (c : ℝ) : LinearDir fun q => c * F q := by
  intro q hq i u v a b hu hv
  have h1 := hF q hq i u v a b hu hv
  simp only [h1]
  ring

/-- Two functions that are linear in the directions with finite support are equal there, if they are equal on them; linearity is needed for one of them only. -/
theorem linearDir_congr {n : ℕ} {F G : (Fin n → Field) → ℝ} (hF : LinearDir F) (h : ∀ q, (∀ i, (q i).support.Finite) → G q = F q) : LinearDir G := by
  intro q hq i u v a b hu hv
  rw [h _ (finite_update hq i ((hu.union hv).subset fun x hx => ?_)), h _ (finite_update hq i hu), h _ (finite_update hq i hv)]
  · exact hF q hq i u v a b hu hv
  · by_contra hx'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hx'
    exact hx (by simp [hx'.1, hx'.2])

variable {n : ℕ} {r : ι} {h : Field}

theorem linear_pairTerm (hμ : LawFam s μ) (hr : r ∈ s) (hh : IsSource h) (K : Site → ℝ) (y : Site × Site) : LinearDir fun q : Fin n → Field => pairTerm K (μ r) y n h q := by
  have hW (m : ℕ) : IsLinearAt (logJet (μ r)) (m + 1) h := (hμ.jet r hr).linear (m + 1) (Nat.le_add_left 1 m) h hh
  exact linearDir_congr (linearDir_add (linear_traceTerm K (hW _) y) (linearDir_sum univ fun I _ => linear_driftTerm K (fun m _ => hW m) (fun m _ => hW m) I y)) fun q hq => pairTerm_eq (hμ.moments r hr h hh) hq K y

theorem finite_deltas (x : Fin n → Site) (i : Fin n) : (deltas x i).support.Finite := finite_support_single _

/-- The terms have a common summable majorant. -/
theorem majorized_pairTerm (hμ : LawFam s μ) (hP : FastFam s P) : Majorized s (fun r y => pairTerm (P r) (μ r) y) 2 := by
  have h1 := majorized_trace hP hμ.rapid
  have h2 := majorized_drift hP hμ.rapid hμ.rapid
  intro n hn N
  obtain ⟨C, hC, H⟩ := (h1.mono one_le_two) n hn N
  obtain ⟨C', hC', H'⟩ := h2 n hn N
  refine ⟨C + C', add_nonneg hC hC', fun r hr A hA h hh x i y => ?_⟩
  have h3 := H' r hr A hA h hh x i y
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h3
  beta_reduce
  rw [pairTerm_eq (hμ.moments r hr h (isSource_of_growsBy hh)) (finite_deltas x), add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (H r hr A hA h hh x i y) ((abs_sum_le_sum_abs _ _).trans h3))

theorem summable_pairTerm (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Summable fun y => pairTerm (P r) (μ r) y n h q :=
  (linear_tsum (fun y => linear_pairTerm hμ hr hh (P r) y) fun x => (majorized_pairTerm hμ hP).summable hr hn hh x).1 q hq

theorem linear_pairJet (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) : LinearDir fun q : Fin n → Field => pairJet (P r) (μ r) n h q :=
  linearDir_const_mul (linear_tsum (fun y => linear_pairTerm hμ hr hh (P r) y) fun x => (majorized_pairTerm hμ hP).summable hr hn hh x).2 _

theorem RapidFam.const_mul {T : ι → SourceJet} {p : ℕ} (hT : RapidFam s T p) {c : ι → ℝ} {c₀ : ℝ} (hc : ∀ r ∈ s, |c r| ≤ c₀) : RapidFam s (fun r n h q => c r * T r n h q) p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT n hn N
  refine ⟨|c₀| * C, fun r hr => ⟨mul_nonneg (abs_nonneg _) (hC r hr).nonneg, fun A hA h hh x i => ?_⟩⟩
  rw [abs_mul]
  exact (mul_le_mul ((hc r hr).trans (le_abs_self _)) ((hC r hr).bound A hA h hh x i) (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

theorem RapidFam.add {T T' : ι → SourceJet} {p : ℕ} (hT : RapidFam s T p) (hT' : RapidFam s T' p) : RapidFam s (fun r n h q => T r n h q + T' r n h q) p := fun n hn N => by
  obtain ⟨C, hC⟩ := hT n hn N
  obtain ⟨C', hC'⟩ := hT' n hn N
  refine ⟨C + C', fun r hr => ⟨add_nonneg (hC r hr).nonneg (hC' r hr).nonneg, fun A hA h hh x i => ?_⟩⟩
  exact ((abs_add_le _ _).trans (add_le_add ((hC r hr).bound A hA h hh x i) ((hC' r hr).bound A hA h hh x i))).trans_eq (by ring)

theorem rapid_pairJet (hμ : LawFam s μ) (hP : FastFam s P) : RapidFam s (fun r => pairJet (P r) (μ r)) 2 :=
  (majorized_pairTerm hμ hP).rapid.const_mul (c := fun _ => 1 / 2) (c₀ := 1 / 2) fun _ _ => by norm_num

/-! ### The series of the trace and of the drift -/

variable {T W : ι → SourceJet} {p u : ℕ}

theorem summable_traceTerm (hP : FastFam s P) (hT : RapidFam s T p) (hl : IsLinearAt (T r) (n + 1 + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    Summable fun y => traceTerm (P r) (T r) y n h q :=
  (linear_tsum (fun y => linear_traceTerm (P r) hl y) fun x => (majorized_trace hP hT).summable hr hn hh x).1 q hq

theorem majorized_driftTerm (hP : FastFam s P) (hW : RapidFam s W u) (hT : RapidFam s T p) (hn : 1 ≤ n) (hr : r ∈ s) (hh : IsSource h) (I : Finset (Fin n)) (x : Fin n → Site) : Summable (driftTerm (P r) (W r) (T r) I h (deltas x)) :=
  ((majorized_drift hP hW hT).summable hr hn hh x).of_norm_bounded fun y => by
    exact single_le_sum (f := fun I => |driftTerm (P r) (W r) (T r) I h (deltas x) y|) (fun _ _ => abs_nonneg _) (mem_univ I)

theorem summable_driftTerm' (hP : FastFam s P) (hW : RapidFam s W u) (hT : RapidFam s T p) (hlW : ∀ m, IsLinearAt (W r) (m + 1) h) (hlT : ∀ m, IsLinearAt (T r) (m + 1) h) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) (I : Finset (Fin n))
    {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) : Summable (driftTerm (P r) (W r) (T r) I h q) :=
  (linear_tsum (fun y => linear_driftTerm (P r) (fun m _ => hlW m) (fun m _ => hlT m) I y) fun x => majorized_driftTerm hP hW hT hn hr hh I x).1 q hq

/-- The function in terms of the derivatives of `W = log Z`: `½ tr(P ∂²W) + ½ ⟨∂W, P ∂W⟩`. -/
theorem pairJet_eq (hμ : LawFam s μ) (hP : FastFam s P) (hr : r ∈ s) (hn : 1 ≤ n) (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    pairJet (P r) (μ r) n h q = jetTrace (P r) (logJet (μ r)) n h q / 2 + jetDrift (P r) (logJet (μ r)) (logJet (μ r)) n h q / 2 := by
  have hW (m : ℕ) : IsLinearAt (logJet (μ r)) (m + 1) h := (hμ.jet r hr).linear (m + 1) (Nat.le_add_left 1 m) h hh
  have h1 := summable_traceTerm hP hμ.rapid (hW _) hr hn hh hq
  have h2 (I : Finset (Fin n)) := summable_driftTerm' hP hμ.rapid hμ.rapid hW hW hr hn hh I hq
  rw [pairJet, tsum_congr fun y => pairTerm_eq (hμ.moments r hr h hh) hq (P r) y, h1.tsum_add (summable_sum fun I _ => h2 I), Summable.tsum_finsetSum fun I _ => h2 I, jetDrift_eq]
  change 1 / 2 * (jetTrace (P r) (logJet (μ r)) n h q + _) = _
  ring

end Phi44Eps.Proofs.SourceFlow
