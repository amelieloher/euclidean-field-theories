module

public import Phi44Eps.Proofs.S9.Transfer.Dominated
public import Phi44Eps.Proofs.S9.Transfer.Trace
import Phi44Eps.Proofs.S9.Transfer.Truncated
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The limit of the truncated sources

The second step of e.src.transfer (line 3200) in both situations: for `ψ_j → 1` the formula for the truncated sources becomes the formula for the whole source (`transfer_formula`), with the forcing `fullForcing`. In the statement of Section 9 the terms of the drift and of the
responses cancel against the first terms of the derivative of the drift; this is done for each situation separately.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {l : ℕ}

/-- The forcing for the whole source, before the cancellations. -/
@[expose] noncomputable def fullForcing (Q : ℝ → Site → ℝ) (T Θ : ℝ → SourceJet) (r : ℝ) (k β : Field) (w ρ : Fin l → Field) : ℝ :=
  jetSeries (Θ r) k w - jetSeries (jetTrace (Q r) (T r)) k w / 2 - jetSeries (T r) k (snoc w β) - ∑ i, jetSeries (T r) k (Function.update w i (ρ i))

/-- The truncated forcing as a sum of series. -/
theorem cutForcing_eq {Q : ℝ → Site → ℝ} {T Θ : ℝ → SourceJet} {r : ℝ} (hT : ∀ m, 1 ≤ m → m ≤ l + 1 → ∀ h, IsSource h → IsLinearAt (T r) m h) (hΘ : ∀ h, IsSource h → IsLinearAt (Θ r) l h) (hl : 1 ≤ l) {ψ : Site → ℝ} (hψ : ψ.support.Finite)
    (hW : ∀ h, IsSource h → IsLinearAt (wTrace (fun p => Q r (p.1 - p.2) * ψ p.1 * ψ p.2) (T r)) l h) (k β : Field) (w ρ : Fin l → Field) :
    cutForcing Q T Θ ψ r k β w ρ = jetSeries (Θ r) (cutField ψ k) (fun i => cutField ψ (w i)) + (-(1 / 2)) * jetSeries (wTrace (fun p => Q r (p.1 - p.2) * ψ p.1 * ψ p.2) (T r)) (cutField ψ k) (fun i => cutField ψ (w i)) +
      (-1) * jetSeries (T r) (cutField ψ k) (fun i => cutField ψ (snoc w β i)) + (-1) * ∑ i, jetSeries (T r) (cutField ψ k) (fun j => cutField ψ (Function.update w i (ρ i) j)) := by
  have hf (h : Field) : (cutField ψ h).support.Finite := hψ.subset fun x hx => by
    rw [Function.mem_support, cutField] at hx
    exact left_ne_zero_of_mul hx
  have hk := isSource_of_finite (hf k)
  have e1 : (fun i => cutField ψ (snoc w β i)) = snoc (fun i => cutField ψ (w i)) (cutField ψ β) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [snoc_last]
    · simp only [snoc_castSucc]
  have e2 (i : Fin l) : (fun j => cutField ψ (Function.update w i (ρ i) j)) = Function.update (fun i => cutField ψ (w i)) i (cutField ψ (ρ i)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [(jetSeries_eq_of_linear (hΘ _ hk) fun i => hf _).2, (jetSeries_eq_of_linear (hW _ hk) fun i => hf _).2, (jetSeries_eq_of_linear (hT (l + 1) (by omega) le_rfl _ hk) fun i => hf _).2]
  have e3 : ∑ i, jetSeries (T r) (cutField ψ k) (fun j => cutField ψ (Function.update w i (ρ i) j)) = ∑ i, T r l (cutField ψ k) (Function.update (fun i => cutField ψ (w i)) i (cutField ψ (ρ i))) :=
    sum_congr rfl fun i _ => by rw [(jetSeries_eq_of_linear (hT l hl (by omega) _ hk) fun j => hf (Function.update w i (ρ i) j)).2, e2]
  rw [e1, e3, cutForcing, wTrace]
  ring

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} {Q : ℝ → Site → ℝ} {h : Field} {q : Fin l → Field} {𝓕 : Filtration ℝ m} {M k β : ℝ → Ω → Field} {w ρ : Fin l → ℝ → Ω → Field}
  {A : ℝ → Ω → ℝ} {T Θ : ℝ → SourceJet} {N N' p p' : ℕ} {ψ : ℕ → Site → ℝ} {κ : ℝ}

omit [IsProbabilityMeasure P] in
private theorem TransferPath.meas (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) {r : ℝ} (hr : r ∈ Set.Icc a b) (x : Site) :
    (Measurable fun ω => k r ω x) ∧ (Measurable fun ω => β r ω x) ∧ (∀ i, Measurable fun ω => w i r ω x) ∧ ∀ i, Measurable fun ω => ρ i r ω x := by
  have ht : b - r ∈ Set.Icc 0 (b - a) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h1 := (hX.adapted_path _ ht x).mono (𝓕.le _) le_rfl
  have h2 := (hX.adapted_drift _ ht x).mono (𝓕.le _) le_rfl
  have h3 := fun i => (hX.adapted_tangent i _ ht x).mono (𝓕.le _) le_rfl
  have h4 := fun i => (hX.adapted_response i _ ht x).mono (𝓕.le _) le_rfl
  simp only [sub_sub_cancel] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

omit [IsProbabilityMeasure P] in
/-- The series in the directions `w`. -/
theorem dominated_tangent (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (hψ : IsCutSeq ψ) (hl : 1 ≤ l) {S : ℝ → SourceJet} (hS : Control ψ (Set.Icc a b) S l N p) (hN : 4 * l ≤ N) :
    Dominated A (Set.Icc a b) (fun j r ω => jetSeries (S r) (cutField (ψ j) (k r ω)) fun i => cutField (ψ j) (w i r ω)) fun r ω => jetSeries (S r) (k r ω) fun i => w i r ω := by
  obtain ⟨C, hC, hw⟩ := hX.decay (p + 4 * l)
  refine dominated_series hψ hS (g := 0) (M := p + 4 * l) (e := 0) (c := C ^ l) (a := fun _ _ _ => C) (i₀ := ⟨0, hl⟩) ⟨by omega, by omega⟩ hX.one_le (fun r hr x => (hX.meas hr x).1) (fun i r hr x => (hX.meas hr x).2.2.1 i) hX.grows (fun r hr ω => ⟨fun x => (hw r hr ω _ x).1, fun j x => ?_⟩)
    (pow_nonneg hC _) fun r hr ω => by simp
  refine ((hw r hr ω j x).1).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [pow_zero]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))

omit [IsProbabilityMeasure P] in
/-- The series in the directions `w` with one response. -/
theorem dominated_response (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (hψ : IsCutSeq ψ) (hl : 1 ≤ l) {S : ℝ → SourceJet} (hS : Control ψ (Set.Icc a b) S l N p) (hN : 4 * l ≤ N) (i : Fin l) :
    Dominated A (Set.Icc a b) (fun j r ω => jetSeries (S r) (cutField (ψ j) (k r ω)) fun i' => cutField (ψ j) (Function.update (fun i => w i r ω) i (ρ i r ω) i')) fun r ω => jetSeries (S r) (k r ω) (Function.update (fun i => w i r ω) i (ρ i r ω)) := by
  obtain ⟨C, hC, hw⟩ := hX.decay (p + 4 * l)
  have hw' (r : ℝ) (hr : r ∈ Set.Icc a b) (ω : Ω) (j : Fin l) (x : Site) : |Function.update (fun i => w i r ω) i (ρ i r ω) j x| ≤ C * (siteWeight x ^ (p + 4 * l))⁻¹ := by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact (hw r hr ω j x).2
    · rw [Function.update_of_ne hj]; exact (hw r hr ω j x).1
  refine dominated_series hψ hS (g := 0) (M := p + 4 * l) (e := 0) (c := C ^ l) (a := fun _ _ _ => C) (i₀ := ⟨0, hl⟩) (v := fun j r ω => Function.update (fun i => w i r ω) i (ρ i r ω) j) ⟨by omega, by omega⟩ hX.one_le (fun r hr x => (hX.meas hr x).1)
    (fun j r hr x => ?_) hX.grows (fun r hr ω => ⟨fun x => hw' r hr ω _ x, fun j x => ?_⟩) (pow_nonneg hC _) fun r hr ω => by simp
  · by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using (hX.meas hr x).2.2.2 j
    · simpa only [Function.update_of_ne hj] using (hX.meas hr x).2.2.1 j
  · refine (hw' r hr ω j x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [pow_zero]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))

omit [IsProbabilityMeasure P] in
/-- The series in the directions `w` and the drift. -/
theorem dominated_drift (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (hψ : IsCutSeq ψ) (hl : 1 ≤ l) {S : ℝ → SourceJet} (hS : Control ψ (Set.Icc a b) S (l + 1) N p) (hN : 5 * (l + 1) ≤ N) :
    Dominated A (Set.Icc a b) (fun j r ω => jetSeries (S r) (cutField (ψ j) (k r ω)) fun i => cutField (ψ j) (snoc (fun i => w i r ω) (β r ω) i)) fun r ω => jetSeries (S r) (k r ω) (snoc (fun i => w i r ω) (β r ω)) := by
  obtain ⟨C, hC, hw⟩ := hX.decay (p + 5 * (l + 1))
  obtain ⟨C', hC', hd⟩ := hX.drift_le
  let i₀ : Fin l := ⟨0, hl⟩
  refine dominated_series hψ hS (g := 1) (M := p + 5 * (l + 1)) (e := 1) (c := C ^ l * C') (a := fun r ω => Fin.snoc (α := fun _ => ℝ) (fun _ => C) (C' * A r ω)) (i₀ := i₀.castSucc) (v := fun i r ω => snoc (fun i => w i r ω) (β r ω) i) ⟨by omega, by omega⟩ hX.one_le
    (fun r hr x => (hX.meas hr x).1) (fun j r hr x => ?_) hX.grows (fun r hr ω => ⟨fun x => ?_, fun j x => ?_⟩) (mul_nonneg (pow_nonneg hC _) hC') fun r hr ω => ?_
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [snoc_last] using (hX.meas hr x).2.1
    · simpa only [snoc_castSucc] using (hX.meas hr x).2.2.1 j
  · rw [snoc_castSucc, Fin.snoc_castSucc]
    exact (hw r hr ω _ x).1
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [snoc_last, Fin.snoc_last, pow_one]; exact hd r hr ω x
    · rw [snoc_castSucc, Fin.snoc_castSucc, pow_one]
      exact ((hw r hr ω j x).1).trans (mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))).trans (one_le_weight x)) hC)
  · rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, prod_const, card_univ, Fintype.card_fin, pow_one]
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure P] in
/-- The series of the traces with the truncated kernels. -/
theorem dominated_trace (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (hψ : IsCutSeq ψ) (hl : 1 ≤ l) (hT : Control ψ (Set.Icc a b) T (l + 1 + 1) (N + 8) p) (hN : 4 * l ≤ N) (hQ : ∀ r ∈ Set.Icc a b, ∀ y, |Q r y| ≤ κ) :
    Dominated A (Set.Icc a b) (fun j r ω => jetSeries (wTrace (fun y => Q r (y.1 - y.2) * ψ j y.1 * ψ j y.2) (T r)) (cutField (ψ j) (k r ω)) fun i => cutField (ψ j) (w i r ω)) fun r ω => jetSeries (jetTrace (Q r) (T r)) (k r ω) fun i => w i r ω := by
  obtain ⟨C, hC, hw⟩ := hX.decay (p + 4 * l)
  obtain ⟨CT, hCT⟩ := hT.bound
  have hK (j : ℕ) (r : ℝ) (hr : r ∈ Set.Icc a b) (y : Site × Site) : |Q r (y.1 - y.2) * ψ j y.1 * ψ j y.2| ≤ κ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hψ.mem j _).1, abs_of_nonneg (hψ.mem j _).1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hψ.mem j _).1) (hψ.mem j _).2).trans ((mul_le_of_le_one_right (abs_nonneg _) (hψ.mem j _).2).trans (hQ r hr _))
  have he : Exponents l N p 0 (p + 4 * l) := ⟨by omega, by omega⟩
  have hs (r : ℝ) (hr : r ∈ Set.Icc a b) (ω : Ω) : Slots (fun i => w i r ω) (fun _ => C) 0 (p + 4 * l) ⟨0, hl⟩ :=
    ⟨fun x => (hw r hr ω _ x).1, fun j x => ((hw r hr ω j x).1).trans (mul_le_mul_of_nonneg_left (by rw [pow_zero]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))) hC)⟩
  refine ⟨fun j r hr => ?_, fun r hr ω => ?_, C ^ l * (|κ * CT * (weightSum * weightSum)|) * dominSum l, p, mul_nonneg (mul_nonneg (pow_nonneg hC _) (abs_nonneg _)) (dominSum_nonneg l), fun j r hr ω => ?_⟩
  · exact (dominated_tangent hX hψ hl (Control.wTrace hψ hT hl fun r hr y => hK j r hr y) hN).meas j r hr
  · have hb (j : ℕ) := jetBound_wTrace (hCT r hr) (hK j r hr)
    refine tendsto_tsum_of_dominated_convergence ((summable_domin l).mul_left ((∏ _j : Fin l, C) * (κ * CT * (weightSum * weightSum) * A r ω ^ p))) (fun x => ?_)
      (.of_forall fun j x => abs_jetTerm_le (hb j) he (hX.one_le r ω) ((hX.grows r hr ω).cut (hψ.mem j)) ((hs r hr ω).cut (hψ.mem j)) x)
    refine (tendsto_finsetProd _ fun i _ => hψ.tendsto _ _).mul ?_
    refine tendsto_wTrace (hCT r hr) (hX.one_le r ω) (fun j => (hX.grows r hr ω).cut (hψ.mem j)) (fun j y => hK j r hr y) hl x (hT.tendsto r hr _ (isSource_of_growsBy (hX.grows r hr ω))) fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hψ.eventually y.1, hψ.eventually y.2] with j h1 h2
    rw [h1, h2, mul_one, mul_one]
  · refine (abs_jetSeries_le (jetBound_wTrace (hCT r hr) (hK j r hr)) he (hX.one_le r ω) ((hX.grows r hr ω).cut (hψ.mem j)) ((hs r hr ω).cut (hψ.mem j))).trans ?_
    have h0 := zero_le_one.trans (hX.one_le r ω)
    rw [prod_const, card_univ, Fintype.card_fin, mul_assoc (C ^ l), mul_assoc (C ^ l), mul_assoc (C ^ l)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC _)
    calc _ ≤ |κ * CT * (weightSum * weightSum)| * A r ω ^ p * dominSum l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _)) (dominSum_nonneg l)
      _ = _ := by ring

end Phi44Eps.Proofs.Transfer
