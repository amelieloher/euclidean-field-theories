module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.Sources.Symmetries
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
import Phi44Eps.Proofs.S1314.Sources.Response
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S9.Transfer.Drift
import Phi44Eps.Proofs.S9.Transfer.Symmetry
import Phi44Eps.Proofs.S9.Transfer.Values
import Mathlib.Tactic.Linarith

/-!
# The drift of the second derivative at zero source

Paper `paper/phi44eps.tex`, lines 5209–5225. At zero source the second derivative of an even and translation invariant function of the source is a convolution kernel, `row T x = ∂²T(0)[δ_0,δ_x]`. The first derivatives vanish at zero source, so the drift in
(e.therm.linear) is the sum of two double convolutions (`jetDrift_two`), and its Fourier transform is `2 Q̂ Ŵ T̂` (`hasSum_drift_wave`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- `∂²T(0)[δ_0,δ_x]`. -/
@[expose] def row (T : SourceJet) (x : Site) : ℝ := T 2 0 ![Pi.single 0 1, Pi.single x 1]

variable {T W : SourceJet} {Q : Site → ℝ}

theorem row_neg (hT : IsSourceJet T) (hi : IsInvariantJet T) (x : Site) : row T (-x) = row T x := by
  have h1 := two_shift hi x 0
  have h2 := hT.symm 2 one_le_two 0 isSource_zero ![Pi.single 0 1, Pi.single x 1] (fun i => by fin_cases i <;> exact finite_single' _) (Equiv.swap 0 1)
  have e : (![Pi.single 0 1, Pi.single x 1] : Fin 2 → Field) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![Pi.single x 1, Pi.single 0 1] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h2
  rw [zero_sub] at h1
  exact h1.symm.trans h2

/-- The odd derivatives vanish at zero source. -/
theorem odd_zero (hT : IsEvenJet T) {l : ℕ} (hl : Odd l) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) : T l 0 q = 0 := by
  have h1 := hT l hl.pos 0 isSource_zero q hq
  rw [neg_zero, hl.neg_one_pow] at h1
  linarith

/-- The kernels in the two terms of the drift. -/
@[expose] def driftKernel (Q a b : Site → ℝ) (x : Site) (y : Site × Site) : ℝ := Q (y.1 - y.2) * a y.1 * b (y.2 - x) + Q (y.1 - y.2) * a (y.1 - x) * b y.2

private theorem pair_term (hT : IsSourceJet T) (hi : IsInvariantJet T) (I : Finset (Fin 2)) (j : Fin 2) (hI : I = {j}) (x : Fin 2 → Site) (y : Site) :
    T (I.card + 1) 0 (subfamilySnoc (deltas x) I (Pi.single y 1)) = row T (y - x j) := by
  subst hI
  have hq (i : Fin 2) : (deltas x i).support.Finite := finite_support_single _
  have h1 := jetSeries_pair (T := T) (h := 0) (fun z σ => hT.symm 2 one_le_two 0 isSource_zero (deltas z) (fun i => finite_support_single _) σ) (deltas x) j (Pi.single y 1)
  rw [(jetSeries_eq_of_linear (hT.linear _ (by simp) 0 isSource_zero) (finite_subfamilySnoc hq {j} (finite_single' y))).2,
    (jetSeries_eq_of_linear (hT.linear 2 one_le_two 0 isSource_zero) fun i => ?_).2] at h1
  · rw [h1, row, ← two_shift hi]
    congr 1
    funext i
    fin_cases i <;> rfl
  · fin_cases i
    · exact finite_single' (x j)
    · exact finite_single' y

theorem jetDrift_two (hW : IsSourceJet W) (hWi : IsInvariantJet W) (hWe : IsEvenJet W) (hT : IsSourceJet T) (hTi : IsInvariantJet T) (hTe : IsEvenJet T) (x : Site)
    (hs : ∀ I : Finset (Fin 2), Summable (driftTerm Q W T I 0 (deltas ![0, x]))) :
    HasSum (driftKernel Q (row W) (row T) x) (jetDrift Q W T 2 0 ![Pi.single 0 1, Pi.single x 1]) := by
  have hq (i : Fin 2) : (deltas ![0, x] i).support.Finite := finite_support_single _
  have h0 : ∀ y, driftTerm Q W T ∅ 0 (deltas ![0, x]) y = 0 := fun y => by
    rw [driftTerm, odd_zero hWe (by simp) (finite_subfamilySnoc hq _ (finite_single' _)), mul_zero, zero_mul]
  have h3 : ∀ y, driftTerm Q W T univ 0 (deltas ![0, x]) y = 0 := fun y => by
    rw [driftTerm, odd_zero hTe (by simp) (finite_subfamilySnoc hq _ (finite_single' _)), mul_zero]
  have h1 (y : Site × Site) : driftTerm Q W T {0} 0 (deltas ![0, x]) y = Q (y.1 - y.2) * row W y.1 * row T (y.2 - x) := by
    rw [driftTerm, pair_term hW hWi {0} 0 rfl, pair_term hT hTi _ 1 (by decide)]
    simp
  have h2 (y : Site × Site) : driftTerm Q W T {1} 0 (deltas ![0, x]) y = Q (y.1 - y.2) * row W (y.1 - x) * row T y.2 := by
    rw [driftTerm, pair_term hW hWi {1} 1 rfl, pair_term hT hTi _ 0 (by decide)]
    simp
  have hu : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  rw [deltas_two, jetDrift_eq, hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton, tsum_congr h0, tsum_congr h3, tsum_zero, zero_add, add_zero]
  refine ((hs {0}).hasSum.add (hs {1}).hasSum).congr_fun fun y => ?_
  rw [h1, h2]
  rfl

/-- **The transform of the drift.** -/
theorem hasSum_drift_wave {a b : Site → ℝ} {p : Space} {q₀ a₀ b₀ : ℝ} (hQ : Summable Q) (hQ' : ∀ z, Q (-z) = Q z) (hq : HasSum (fun z => Q z * Real.cos (momentumDot p z)) q₀)
    (ha : Summable a) (ha' : ∀ z, a (-z) = a z) (hα : HasSum (fun z => a z * Real.cos (momentumDot p z)) a₀)
    (hb : Summable b) (hb' : ∀ z, b (-z) = b z) (hβ : HasSum (fun z => b z * Real.cos (momentumDot p z)) b₀) {D : Site → ℝ} (hD : ∀ x, HasSum (driftKernel Q a b x) (D x)) :
    HasSum (fun x => D x * Real.cos (momentumDot p x)) (2 * (q₀ * a₀) * b₀) := by
  let e₁ : Site × (Site × Site) ≃ Site × (Site × Site) := ⟨fun t => (t.2.1, t.2.2 - t.2.1, t.1 - t.2.2), fun s => (s.1 + s.2.1 + s.2.2, s.1, s.1 + s.2.1),
    fun t => by ext <;> simp, fun s => by ext <;> simp⟩
  let e₂ : Site × (Site × Site) ≃ Site × (Site × Site) := ⟨fun t => (t.2.2, t.2.1 - t.2.2, t.1 - t.2.1), fun s => (s.1 + s.2.1 + s.2.2, s.1 + s.2.1, s.1),
    fun t => by ext <;> simp, fun s => by ext <;> simp⟩
  have h1 := e₁.hasSum_iff.2 (ResponseWave.hasSum_angle ha hα hQ hQ' hq hb hb' hβ)
  have h2 := e₂.hasSum_iff.2 (ResponseWave.hasSum_angle hb hβ hQ hQ' hq ha ha' hα)
  have h3 : HasSum (fun t : Site × (Site × Site) => driftKernel Q a b t.1 t.2 * Real.cos (momentumDot p t.1)) (a₀ * (q₀ * b₀) + b₀ * (q₀ * a₀)) := (h1.add h2).congr_fun fun t => ?_
  · have h4 := h3.prod_fiberwise fun x => (hD x).mul_right (Real.cos (momentumDot p x))
    rwa [show a₀ * (q₀ * b₀) + b₀ * (q₀ * a₀) = 2 * (q₀ * a₀) * b₀ by ring] at h4
  · have s1 : momentumDot p t.2.1 + momentumDot p (t.2.2 - t.2.1 + (t.1 - t.2.2)) = momentumDot p t.1 := by
      simp only [momentumDot, ← sum_add_distrib, ← mul_add]
      exact sum_congr rfl fun k _ => by simp
    have s2 : momentumDot p t.2.2 + momentumDot p (t.2.1 - t.2.2 + (t.1 - t.2.1)) = momentumDot p t.1 := by
      simp only [momentumDot, ← sum_add_distrib, ← mul_add]
      exact sum_congr rfl fun k _ => by simp
    simp only [Function.comp, e₁, e₂, Equiv.coe_fn_mk, s1, s2, driftKernel]
    rw [← hQ' (t.2.2 - t.2.1), ← hb' (t.1 - t.2.2), ← ha' (t.1 - t.2.1), neg_sub, neg_sub, neg_sub]
    ring

/-! ### The logarithm of the partition function -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem isEvenJet_logJet (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hW : IsSourceJet (logZJet ε g lam R)) : IsEvenJet (logZJet ε g lam R) := fun l hl h hh q hq => by
  have hh' : IsSource (-h) := by
    obtain ⟨a, ha⟩ := hh
    exact ⟨a, fun x => by simpa using ha x⟩
  have e1 (k : Field) : moveField (-1) (Equiv.refl Site) k = -k := by
    funext x
    simp [moveField]
  have h1 := linearDir_smul (hW.linear l hl (-h) hh') (-1) hq
  simp only [neg_smul, one_smul] at h1
  have h2 := logZDeriv_move (cutLaw_neg hε hgb hR hχ) (by norm_num) hh hq
  simp only [e1] at h2
  have h3 : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  change logZDeriv _ _ = _ * logZDeriv _ _
  change logZDeriv _ _ = _ * logZDeriv _ _ at h1
  rw [h2] at h1
  rw [h1, ← mul_assoc, h3, one_mul]

theorem isInvariantJet_logJet (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : IsInvariantJet (logZJet ε g lam R) := fun a l _ h hh q hq => by
  have e1 (k : Field) : moveField 1 (Equiv.subRight a) k = fun x => k (x - a) := by
    funext x
    simp [moveField]
  have h2 := logZDeriv_move (cutLaw_translate hε hgb hR hχ a) (by norm_num) hh hq
  simp only [e1] at h2
  exact h2

end Phi44Eps.Proofs.SourceFlow
