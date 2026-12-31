module

public import Phi44Eps.Proofs.S9.Transfer.PathExists
public import Phi44Eps.Proofs.S9.Transfer.PushSystem
public import Phi44Eps.Proofs.S9.Transfer.Situations

/-!
# The path of situation (b)

The backward path of situation (b) has the properties `TransferPath` (`exists_path_one`), its drift is `Q ∂W(k)` and its response in the direction `w_j` is `Q ∂²W(k)w_j` (`drift_eq_push`, `response_eq_push`).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam a b : ℝ} {C : ℝ} {Cl cl : ℕ → ℝ}

theorem grows_of_growsBy {A : ℝ} {k : Field} (hk : GrowsBy A k) : Grows (posWeight (latticeBackwardSystem ε g lam)) k := ⟨A, hk⟩

theorem grows_of_isSource {h : Field} (hh : IsSource h) : Grows (posWeight (latticeBackwardSystem ε g lam)) h := by
  obtain ⟨A, -, hA⟩ := exists_growsBy hh
  exact grows_of_growsBy hA

/-- Directions with finite support decay faster than every power. -/
theorem finite_decay {l : ℕ} {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) (n : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ i x, |q i x| ≤ S * (siteWeight x ^ n)⁻¹ := by
  have hw (x : Site) : 0 < siteWeight x ^ n := pow_pos (siteWeight_pos _) _
  have h0 (i : Fin l) (x : Site) : 0 ≤ |q i x| * siteWeight x ^ n := mul_nonneg (abs_nonneg _) (hw x).le
  refine ⟨∑ i, ∑ x ∈ (hq i).toFinset, |q i x| * siteWeight x ^ n, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => h0 i x, fun i x => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (hw x)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ x ∈ (hq i).toFinset, |q i x| * siteWeight x ^ n) (fun i _ => Finset.sum_nonneg fun x _ => h0 i x) (mem_univ i))
  by_cases hx : q i x = 0
  · rw [hx, abs_zero, zero_mul]
    exact Finset.sum_nonneg fun x _ => h0 i x
  · exact Finset.single_le_sum (f := fun x => |q i x| * siteWeight x ^ n) (fun x _ => h0 i x) ((hq i).mem_toFinset.2 hx)

theorem exists_path_one (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ha : 1 ≤ a) (hab : a ≤ b) (HL : LawBounds ε g lam C Cl cl (Set.Icc a b)) {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ → Field}
    (hN : (latticeBackwardSystem ε g lam).IsNoise a b M P) {h : Field} (hh : IsSource h) {U : Ω → ℝ → Field} (hU : ∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsPath a b (M ω) h (U ω)) {l : ℕ} {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite)
    {V : Fin l → Ω → ℝ → Field} (hV : ∀ i, ∀ᵐ ω ∂P, (latticeBackwardSystem ε g lam).IsTangent a b (U ω) (q i) (V i ω)) :
    ∃ (𝓕 : Filtration ℝ m) (M' k : ℝ → Ω → Field) (w : Fin l → ℝ → Ω → Field) (A : ℝ → Ω → ℝ), (∀ᵐ ω ∂P, ∀ r ∈ Set.Icc a b, U ω r = k r ω ∧ ∀ j, V j ω r = w j r ω) ∧
      TransferPath P a b (flowKernel ε) h q 𝓕 M' k (fun r ω => (latticeBackwardSystem ε g lam).drift (clampLength a b r) (k (clampLength a b r) ω)) w
        (fun j r ω => (latticeBackwardSystem ε g lam).response (clampLength a b r) (k (clampLength a b r) ω) (w j (clampLength a b r) ω)) A := by
  obtain ⟨s, C₀, qb, G, H⟩ := exists_isLawSystem_one hε ha hab HL
  have : Nonempty Site := ⟨0⟩
  obtain ⟨𝓕, M', U', V', h1, h2⟩ := H.exists_paths hN (noiseDominated_one hε ha hab hN) (grows_of_isSource hh) (q := q) (finite_decay hq) hU hV
  obtain ⟨A, hA⟩ := h2 ()
  refine ⟨𝓕, fun r ω => M' ω r, fun r ω => U' ω r, fun j r ω => V' j ω r, A, h1, ?_⟩
  have e (f : Field) : PathPosed.lawSource (oneLawData ε g lam s C₀ C Cl cl qb G).ρ (oneLawData ε g lam s C₀ C Cl cl qb G).κ () f = f := lawSource_one f
  simp only [e] at hA
  exact hA

section Push

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ha : 1 ≤ a) (hab : a ≤ b) (HL : LawBounds ε g lam C Cl cl (Set.Icc a b)) {r : ℝ} (hr : r ∈ Set.Icc a b) {k : Field} (hk : IsSource k) {l : ℕ} (w : Fin l → Field)
include hε ha hab HL hr hk

theorem drift_eq_push : (latticeBackwardSystem ε g lam).drift r k = jetPush (flowKernel ε r) (logZJet ε g lam r) k w ∅ := by
  obtain ⟨s, C₀, qb, G, H⟩ := exists_isLawSystem_one hε ha hab HL
  funext x
  rw [H.drift_push hr (grows_of_isSource hk) (fun _ => w) x, Finset.univ_unique, Finset.sum_singleton, jetPush]
  refine tsum_congr fun z => ?_
  have e : PathPosed.lawSource (oneLawData ε g lam s C₀ C Cl cl qb G).ρ (oneLawData ε g lam s C₀ C Cl cl qb G).κ default k = k := lawSource_one k
  rw [e]
  change flowKernel ε r (x - z) * (1 * jetSeries (logZJet ε g lam (1 * r)) k _) = _
  rw [one_mul, one_mul]

theorem response_eq_push (j : Fin l) (hw : ∃ S : ℝ, ∀ x, |w j x| ≤ S * (siteWeight x ^ 10)⁻¹) : (latticeBackwardSystem ε g lam).response r k (w j) = jetPush (flowKernel ε r) (logZJet ε g lam r) k w {j} := by
  obtain ⟨s, C₀, qb, G, H⟩ := exists_isLawSystem_one hε ha hab HL
  have e (f : Field) (i : Unit) : PathPosed.lawSource (oneLawData ε g lam s C₀ C Cl cl qb G).ρ (oneLawData ε g lam s C₀ C Cl cl qb G).κ i f = f := lawSource_one f
  funext x
  rw [H.response_push hr (grows_of_isSource hk) hw (fun _ => w) j (fun i => (e _ i).symm) x, Finset.univ_unique, Finset.sum_singleton, jetPush]
  refine tsum_congr fun z => ?_
  rw [e]
  change flowKernel ε r (x - z) * (1 * jetSeries (logZJet ε g lam (1 * r)) k _) = _
  rw [one_mul, one_mul]

end Push

end Phi44Eps.Proofs.Transfer
