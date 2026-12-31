module

public import Phi44.Proofs.Foundations.GPPS.Switch.WordComparison
import Phi44.Proofs.Foundations.GPPS.Switch.FiniteComparison
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # The limit at two fixed projected currents

Apply the collision estimate to the good lifts and Lemma 3.31 to all terms
with a bad lift. The block expectation converges atom by atom on the common
subsequence, as in GPPS Lemmas 3.43 and 3.44.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

variable {V : Type} [Encodable V] {U : Finset V} {ghost : Bool}
    {n m : Current (Option V)} {A B : Moment V}

/-- The expectation under the finite product of the chosen local limits. -/
@[expose] public noncomputable def limitTestMean (ρ : TanglingFamily) (U : Finset V)
    (ghost : Bool) (n m : Current (Option V)) (A B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ τ : LocalTanglings U n m A B,
    tanglingWeight ρ U n m A B τ * F (uncolouredGraph U ghost (labelTanglings U n m A B τ) A B)

private theorem blockTestMean_tendsto {g lam : ℝ} (ρ : TanglingFamily) (seq : ℕ → ℕ)
    (hr : ∀ s t : ℕ, Even s → Even t →
      (∑ p : LocalTangling s t, ρ s t p) = 1 ∧
      ∀ p : LocalTangling s t,
        Tendsto (fun k => blockTanglingMass g lam (seq k) s t p) atTop (𝓝 (ρ s t p)))
    (hn : ∀ x : U, Even (portList U n A x).length)
    (hm : ∀ x : U, Even (portList U m B x).length)
    (F : TangledGraph V (Port V) → ℝ≥0∞) {C : ℝ≥0} (hC : ∀ G, F G ≤ C) :
    Tendsto (fun k => blockTestMean g lam (seq k) U ghost n m A B F)
      atTop (𝓝 (limitTestMean ρ U ghost n m A B F)) := by
  classical
  unfold blockTestMean limitTestMean tanglingWeight
  apply tendsto_finsetSum
  intro τ _
  apply ENNReal.Tendsto.mul_const
  · apply ENNReal.tendsto_finsetProd_of_ne_top
    · exact fun x _ => (hr _ _ (hn x) (hm x)).2 (τ x)
    · intro x _
      have h := Finset.single_le_sum (f := fun p => ρ _ _ p) (fun _ _ => bot_le) (Finset.mem_univ (τ x))
      rw [(hr _ _ (hn x) (hm x)).1] at h
      exact (h.trans_lt ENNReal.one_lt_top).ne
  · exact Or.inr ((hC _).trans_lt ENNReal.coe_lt_top).ne

private theorem limitTestMean_lt_top (ρ : TanglingFamily)
    (hρ : ∀ s t, Even s → Even t → (∑ p : LocalTangling s t, ρ s t p) = 1)
    (hn : ∀ x : U, Even (portList U n A x).length)
    (hm : ∀ x : U, Even (portList U m B x).length)
    (F : TangledGraph V (Port V) → ℝ≥0∞) {C : ℝ≥0} (hC : ∀ G, F G ≤ C) :
    limitTestMean ρ U ghost n m A B F < ⊤ := by
  classical
  have he : (∑ τ : LocalTanglings U n m A B, tanglingWeight ρ U n m A B τ) = 1 := by
    unfold tanglingWeight
    rw [← Fintype.prod_sum]
    simp only [hρ _ _ (hn _) (hm _), Finset.prod_const_one]
  have hb : limitTestMean ρ U ghost n m A B F ≤ C := by
    unfold limitTestMean
    calc
      _ ≤ ∑ τ : LocalTanglings U n m A B, tanglingWeight ρ U n m A B τ * C :=
        Finset.sum_le_sum (fun τ _ => by gcongr; exact hC _)
      _ = C := by rw [← Finset.sum_mul, he, one_mul]
  exact hb.trans_lt ENNReal.coe_lt_top

/-- The normalized pair mass, including all microscopic lifts. -/
@[expose] public noncomputable def testedPairSum (g lam : ℝ) (N : ℕ) (U : Finset V)
    (ghost : Bool) (K K' : Edge (Option V) → ℝ≥0) (n m : Current (Option V)) (A B : Moment V)
    (F : TangledGraph V (Port V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' (a : Current (Option (V × Fin N))) (b : Current (Option (V × Fin N))),
    scaledLiftWeight g lam U ghost K 0 A n a *
    scaledLiftWeight g lam U ghost K' A B m b * F (microReader U ghost (A + B) (a + b))

/-- The tested lift mass converges for each fixed projected pair, along
every given common block subsequence. -/
public theorem testedPairSum_tendsto {g lam : ℝ} (hg : 0 < g) (hl : GPPSLiftWeights.Stmt)
    (he : GPPSCurrentExpansion.Stmt)
    (ρ : TanglingFamily) (seq : ℕ → ℕ) (hseq : StrictMono seq)
    (hρ : ∀ s t : ℕ, Even s → Even t →
      (∑ p : LocalTangling s t, ρ s t p) = 1 ∧
      (∀ p : LocalTangling s t, ρ s t p ≠ 0 → IsAdmissible p) ∧
      (∀ᶠ k in atTop, s + t ≤ seq k ∧ 0 < blockExchange g lam (seq k) ∧
        0 < blockMass g lam (seq k) (blockMarks (seq k) 0 s) ∧
        blockMass g lam (seq k) (blockMarks (seq k) 0 s) < ⊤ ∧
        0 < blockMass g lam (seq k) (blockMarks (seq k) s t) ∧
        blockMass g lam (seq k) (blockMarks (seq k) s t) < ⊤) ∧
      ∀ p : LocalTangling s t,
        Tendsto (fun k => blockTanglingMass g lam (seq k) s t p) atTop (𝓝 (ρ s t p)))
    (K K' : Edge (Option V) → ℝ≥0) (F : TangledGraph V (Port V) → ℝ≥0∞)
    (hF : IsGraphTest F) {C : ℝ≥0} (hC : ∀ G, F G ≤ C) :
    Tendsto (fun k => testedPairSum g lam (seq k) U ghost K K' n m A B F) atTop
      (𝓝 (currentWeight g lam U ghost K A n * currentWeight g lam U ghost K' B m *
        limitTestMean ρ U ghost n m A B F)) := by
  classical
  let w₁ := currentWeight g lam U ghost K A n
  let w₂ := currentWeight g lam U ghost K' B m
  have hw₁ : w₁ < ⊤ := (ENNReal.le_tsum n).trans_lt (((he g hg lam).2.2.1 V U ghost K A).2.2.2.2.1)
  have hw₂ : w₂ < ⊤ := (ENNReal.le_tsum m).trans_lt (((he g hg lam).2.2.1 V U ghost K' B).2.2.2.2.1)
  let a₁ (k : ℕ) := ∑' a : Current (Option (V × Fin (seq k))),
    scaledLiftWeight g lam U ghost K 0 A n a
  let a₂ (k : ℕ) := ∑' a : Current (Option (V × Fin (seq k))),
    scaledLiftWeight g lam U ghost K' A B m a
  have ha₁ : Tendsto a₁ atTop (𝓝 w₁) :=
    (scaledLiftWeight_tendsto hg hl U ghost K 0 A n).comp hseq.tendsto_atTop
  have ha₂ : Tendsto a₂ atTop (𝓝 w₂) :=
    (scaledLiftWeight_tendsto hg hl U ghost K' A B m).comp hseq.tendsto_atTop
  have hzero (hz : w₁ * w₂ = 0) : Tendsto (fun k =>
      testedPairSum g lam (seq k) U ghost K K' n m A B F) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.mul ha₁ (Or.inr hw₂.ne) ha₂ (Or.inr hw₁.ne))
      (Or.inr (ENNReal.coe_lt_top : (C : ℝ≥0∞) < ⊤).ne)
    rw [hz, zero_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => bot_le) (fun _ => tested_pair_le _ _ _ (fun _ _ => hC _))
  by_cases hn : w₁ = 0
  · simpa only [w₁, w₂, hn, zero_mul] using hzero (by rw [hn, zero_mul])
  by_cases hm : w₂ = 0
  · simpa only [w₁, w₂, hm, mul_zero, zero_mul] using hzero (by rw [hm, mul_zero])
  have hs₁ : Supported U ghost n := by
    by_contra hb
    exact hn (by simp [w₁, currentWeight, bondWeight_zero_of_unsupported _ _ _ _ hb])
  have hs₂ : Supported U ghost m := by
    by_contra hb
    exact hm (by simp [w₂, currentWeight, bondWeight_zero_of_unsupported _ _ _ _ hb])
  have hp₁ (x : U) : Even (portList U n A x).length :=
    even_ports (Finset.Subset.refl U) (fun _ hx hnx => (hnx hx).elim) hn x
  have hp₂ (x : U) : Even (portList U m B x).length :=
    even_ports (Finset.Subset.refl U) (fun _ hx hnx => (hnx hx).elim) hm x
  have hT := blockTestMean_tendsto (ghost := ghost) ρ seq (fun s t hs ht =>
    ⟨(hρ s t hs ht).1, (hρ s t hs ht).2.2.2⟩) hp₁ hp₂ F hC
  have hT' := limitTestMean_lt_top (ghost := ghost) ρ (fun s t hs ht => (hρ s t hs ht).1) hp₁ hp₂ F hC
  let g₁ (k : ℕ) := liftMass g lam U ghost K A n true (seq k)
  let g₂ (k : ℕ) := liftMass g lam U ghost K' B m true (seq k)
  let b₁ (k : ℕ) := liftMass g lam U ghost K A n false (seq k)
  let b₂ (k : ℕ) := liftMass g lam U ghost K' B m false (seq k)
  have hg₁ : Tendsto g₁ atTop (𝓝 w₁) := (hl g hg lam V U ghost K A n).2.2.2.1.comp hseq.tendsto_atTop
  have hg₂ : Tendsto g₂ atTop (𝓝 w₂) := (hl g hg lam V U ghost K' B m).2.2.2.1.comp hseq.tendsto_atTop
  have hb₁ : Tendsto b₁ atTop (𝓝 0) := (hl g hg lam V U ghost K A n).2.2.2.2.comp hseq.tendsto_atTop
  have hb₂ : Tendsto b₂ atTop (𝓝 0) := (hl g hg lam V U ghost K' B m).2.2.2.2.comp hseq.tendsto_atTop
  have hmprod := ENNReal.Tendsto.mul hg₁ (Or.inr hw₂.ne) hg₂ (Or.inr hw₁.ne)
  have hR := (safePlacement_ratio_tendsto U n m A B).comp hseq.tendsto_atTop
  have hfit := hseq.tendsto_atTop.eventually (eventually_placement_fits U n m A B)
  have hG := hseq.tendsto_atTop.eventually (eventually_goodPlacement_pos U n m A B)
  have hloc := Filter.eventually_all.mpr fun x : U => (hρ _ _ (hp₁ x) (hp₂ x)).2.2.1
  have hcmp := hfit.and (hG.and hloc)
  have hcomparison := hcmp.mono fun k h =>
    goodPairSum_comparison hs₁ hs₂ (fun x hx => by
      have hh : A x + B x + (degree n (some x) + degree m (some x)) ≤ seq k := h.1 ⟨x, hx⟩
      omega)
      h.2.1 g lam K K' F hF hC (fun x => (h.2.2 x).1)
      (fun x => (h.2.2 x).2.2.1) (fun x => (h.2.2 x).2.2.2.1)
      (fun x => (h.2.2 x).2.2.2.2.1) (fun x => (h.2.2 x).2.2.2.2.2)
  have hgood := tendsto_tested_squeeze hmprod (ENNReal.mul_lt_top hw₁ hw₂)
    (by simpa only [Nat.cast_mul, Function.comp_def] using hR) hT hT' ENNReal.coe_lt_top
    (hcomparison.mono fun _ h => h.1) (hcomparison.mono fun _ h => h.2)
  let e₁ (k : ℕ) := ∑' (a : Current (Option (V × Fin (seq k)))) (b : Current (Option (V × Fin (seq k)))),
    selectedLiftWeight g lam U ghost K 0 A n false a *
      scaledLiftWeight g lam U ghost K' A B m b * F (microReader U ghost (A + B) (a + b))
  let e₂ (k : ℕ) := ∑' (a : Current (Option (V × Fin (seq k)))) (b : Current (Option (V × Fin (seq k)))),
    selectedLiftWeight g lam U ghost K 0 A n true a *
      selectedLiftWeight g lam U ghost K' A B m false b * F (microReader U ghost (A + B) (a + b))
  have bnd₁ := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul hb₁ (Or.inr hw₂.ne) ha₂ (Or.inr ENNReal.zero_ne_top))
    (Or.inr (ENNReal.coe_lt_top : (C : ℝ≥0∞) < ⊤).ne)
  have bnd₂ := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul hg₁ (Or.inr ENNReal.zero_ne_top) hb₂ (Or.inr hw₁.ne))
    (Or.inr (ENNReal.coe_lt_top : (C : ℝ≥0∞) < ⊤).ne)
  simp only [zero_mul, mul_zero] at bnd₁ bnd₂
  have err₁ : Tendsto e₁ atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bnd₁ (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hfit] with k hk
    have hh (x : V) (hx : x ∈ U) : (0 : Moment V) x + A x ≤ seq k := by
      have h : A x + B x + (degree n (some x) + degree m (some x)) ≤ seq k := hk ⟨x, hx⟩
      simp
      omega
    have hb := tested_pair_le (selectedLiftWeight (N := seq k) g lam U ghost K 0 A n false)
      (scaledLiftWeight g lam U ghost K' A B m)
      (fun a b => F (microReader U ghost (A + B) (a + b))) (fun _ _ => hC _)
    rw [tsum_selectedLiftWeight g lam U ghost K 0 A hh] at hb
    exact hb
  have err₂ : Tendsto e₂ atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bnd₂ (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hfit] with k hk
    have hh₁ (x : V) (hx : x ∈ U) : (0 : Moment V) x + A x ≤ seq k := by
      have h : A x + B x + (degree n (some x) + degree m (some x)) ≤ seq k := hk ⟨x, hx⟩
      simp
      omega
    have hh₂ (x : V) (hx : x ∈ U) : A x + B x ≤ seq k := by
      have h : A x + B x + (degree n (some x) + degree m (some x)) ≤ seq k := hk ⟨x, hx⟩
      omega
    have hb := tested_pair_le (selectedLiftWeight (N := seq k) g lam U ghost K 0 A n true)
      (selectedLiftWeight g lam U ghost K' A B m false)
      (fun a b => F (microReader U ghost (A + B) (a + b))) (fun _ _ => hC _)
    rw [tsum_selectedLiftWeight g lam U ghost K 0 A hh₁, tsum_selectedLiftWeight g lam U ghost K' A B hh₂] at hb
    exact hb
  have ht := (hgood.add err₁).add err₂
  simp only [add_zero] at ht
  apply ht.congr
  intro k
  exact (tested_pair_split _ _ _ _ _ _
    (scaledLiftWeight_split g lam U ghost K 0 A n)
    (scaledLiftWeight_split g lam U ghost K' A B m)
    (fun a b => F (microReader U ghost (A + B) (a + b)))).symm

end Phi44.Proofs.GPPS.Switch
