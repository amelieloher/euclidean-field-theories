module

public import Phi44.Proofs.Foundations.GPPS.Perc.Weights
import all Phi44.Proofs.Foundations.GPPS.Cluster.TanglingReplacement
import Phi44.Proofs.Foundations.GPPS.Cluster.Product
import Phi44.Proofs.Foundations.GPPS.Limit.LocalTangling
import Phi44.Proofs.Foundations.GPPS.Limit.PortLists
import Phi44.Proofs.Foundations.GPPS.Switch.Ports

/-! # The finite tangling comparison in GPPS Lemma 6.6 -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSCluster Phi44.Proofs.GPPS.Switch

private theorem labelled_block {U : Finset Site} {n m : Current (Option Site)}
    {A B : Moment Site} (τ : LocalTanglings U n m A B) (x : U) :
    (labelTanglings U n m A B τ).2 x.val = blockMatrix (portList U n A x) (portList U m B x) (τ x) := by
  funext p q
  simp only [labelTanglings, blockMatrix, x.property, dite_true]
  split_ifs <;> rfl

private theorem portList_zeromark (U : Finset Site) (n : Current (Option Site))
    {A : Moment Site} {z : Site} (hz : A z = 0) : portList U n A z = portList U n 0 z := by
  unfold portList
  rw [hz, Pi.zero_apply]

private theorem portList_length_marks (U : Finset Site) (n : Current (Option Site))
    (A : Moment Site) (z : Site) : (portList U n A z).length = (portList U n 0 z).length + A z := by
  unfold portList
  simp

private theorem active_mem_port (U : Finset Site) (n m : Current (Option Site))
    {A : Moment Site} (τ : LocalTanglings U n m A 0) (z : Site) (p : ColouredPort Site)
    (h : IsGraphVertex U true (labelTanglings U n m A 0 τ) A 0 (some (z, p))) :
    p.2 ∈ (if p.1 then portList U m 0 z else portList U n A z) := by
  obtain ⟨c, p⟩ := p
  cases p with
  | inl v =>
    obtain ⟨y, i⟩ := v
    have hy : y.elim True (· ∈ U) := by
      cases y with
      | none => exact trivial
      | some y => exact h.2.1
    cases c
    · exact (mem_portList_external U n A z y i).mpr ⟨hy, h.2.2.1, h.2.2.2⟩
    · exact (mem_portList_external U m 0 z y i).mpr ⟨hy, h.2.2.1, h.2.2.2⟩
  | inr i =>
    cases c
    · exact (mem_portList_internal U n A z i).mpr h.2
    · exact (mem_portList_internal U m 0 z i).mpr h.2

private theorem add_labels_pairing_lower
    {g lam : ℝ} {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {κ : ℝ≥0} {M : ℕ}
    (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ M + 2 → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    {U S : Finset Site} (hSU : S ⊆ U) {η : Field}
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hNx : latticeNeighbours x ⊆ U) (hNy : latticeNeighbours y ⊆ U)
    {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0) : by
  classical
  exact let A := pairMoment x y
    (κ : ℝ≥0∞) ^ 2 * (∑' τ : LocalTanglings U n m 0 0,
      tanglingWeight ρ U n m 0 0 τ *
        (if labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y then 1 else 0)) ≤
      ∑' σ : LocalTanglings U n m (A + A) 0,
        tanglingWeight ρ U n m (A + A) 0 σ *
          (if TangledPairing U false A A
            (uncolouredGraph U true (labelTanglings U n m (A + A) 0 σ) (A + A) 0).adj
          then 1 else 0) := by
  classical
  intro A
  let C := A + A
  let T : Finset Site := {x, y}
  have hTU : T ⊆ U := by
    intro z hz
    rcases (Finset.mem_insert.mp hz) with rfl | hz
    · exact hx
    · obtain rfl := Finset.mem_singleton.mp hz
      exact hy
  let L (z : U) := portList U n 0 z
  let L' (z : U) := portList U n C z
  let R (z : U) := portList U m 0 z
  have hc : C = fun z => if z ∈ T then 2 else 0 := twice_pairMoment hne
  have hL (z : U) (hz : z.val ∉ T) : L z = L' z :=
    (portList_zeromark U n (by simp only [hc, hz, ite_false])).symm
  let f (z : U) (a : LocalTangling (L z).length (R z).length) :
      LocalTangling (L' z).length (R z).length :=
    if hz : z.val ∈ T then complete
    else cast (congrArg₂ LocalTangling (congrArg List.length (hL z hz)) rfl) a
  let d (z : U) : ℝ≥0∞ := if z.val ∈ T then κ else 1
  let H (σ : LocalTanglings U n m C 0) : ℝ≥0∞ :=
    if TangledPairing U false A A (uncolouredGraph U true (labelTanglings U n m C 0 σ) C 0).adj
    then 1 else 0
  by_cases hE : ∃ τ : LocalTanglings U n m 0 0, labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y
  · obtain ⟨τ₀, hτ₀⟩ := hE
    have hbound (z : U) (hz : z.val ∈ T) : (L z).length + (R z).length ≤ M := by
      have hcase : z.val = x ∨ z.val = y := by simpa [T] using hz
      have hN : latticeNeighbours z ⊆ U := hcase.elim (fun h => h ▸ hNx) (fun h => h ▸ hNy)
      change (portList U n 0 z).length + (portList U m 0 z).length ≤ M
      rw [port_length_add_of_interior hn hm hN (τ := τ₀)]
      rcases hcase with h | h
      · exact le_of_not_gt (h ▸ hτ₀.1.2)
      · exact le_of_not_gt (h ▸ hτ₀.2)
    have hpush (z : U) (b : LocalTangling (L' z).length (R z).length) :
        d z * (∑ a : LocalTangling (L z).length (R z).length,
          if f z a = b then ρ _ _ a else 0) ≤ ρ _ _ b := by
      by_cases hz : z.val ∈ T
      · have hLp := even_ports_of_weight_ne_zero hn z
        have hRp := even_ports_of_weight_ne_zero hm z
        have hlen : (L' z).length = (L z).length + 2 := by
          unfold L L'
          rw [portList_length_marks]
          simp only [hc, hz, ite_true]
        have hL'p : Even (L' z).length := by
          rw [hlen]
          exact hLp.add (by decide)
        obtain ⟨_, _, hlim⟩ := hρ
        simp only [f, d, hz, dite_true, ite_true]
        refine local_complete_push (hlim _ _ hLp hRp).1
          (hκ _ _ hL'p hRp (by rw [hlen]; have h := hbound z hz; change _ + (R z).length ≤ _; omega) _ (complete_admissible hL'p hRp)) b
      · simp only [f, d, hz, dite_false, ite_false, one_mul]
        exact (local_identity_push (congrArg List.length (hL z hz)) rfl ρ b).le
    have hd : ∏ z : U, d z = (κ : ℝ≥0∞) ^ 2 := by
      rw [← Finset.prod_subtype U (fun _ => Iff.rfl) (fun z => if z ∈ T then (κ : ℝ≥0∞) else 1)]
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTU, Finset.prod_const]
      simp [T, hne]
    have hmain := product_push_lower
      (fun z (a : LocalTangling (L z).length (R z).length) => ρ _ _ a)
      (fun z (b : LocalTangling (L' z).length (R z).length) => ρ _ _ b) f d hpush H
    rw [hd] at hmain
    simp only [tsum_fintype]
    refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun τ _ => ?_) _) hmain
    apply mul_le_mul_right
    by_cases hτ : labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y
    · let σ : LocalTanglings U n m C 0 := fun z => f z (τ z)
      have hfull (z : Site) (hz : z = x ∨ z = y) (p r : ColouredPort Site)
          (hp : IsGraphVertex U true (labelTanglings U n m C 0 σ) C 0 (some (z, p)))
          (hr : IsGraphVertex U true (labelTanglings U n m C 0 σ) C 0 (some (z, r))) :
          (labelTanglings U n m C 0 σ).2 z p r = true := by
        have hzT : z ∈ T := by simpa [T] using hz
        let a : U := ⟨z, hTU hzT⟩
        have ha : σ a = complete := by simp [σ, f, a, hzT]
        rw [show z = a.val from rfl, labelled_block, ha]
        exact (complete_blockMatrix _ _ _ _).mpr
          ⟨active_mem_port U n m σ z p hp, active_mem_port U n m σ z r hr⟩
      have hsub (z : Site) (p r : ColouredPort Site)
          (hOld : (labelTanglings U n m 0 0 τ).2 z p r = true)
          (hp : IsGraphVertex U true (labelTanglings U n m C 0 σ) C 0 (some (z, p)))
          (hr : IsGraphVertex U true (labelTanglings U n m C 0 σ) C 0 (some (z, r))) :
          (labelTanglings U n m C 0 σ).2 z p r = true := by
        by_cases hz : z ∈ T
        · exact hfull z (by simpa [T] using hz) p r hp hr
        · have hzU : z ∈ U := by
            rcases p with ⟨_, ⟨_ | _⟩⟩ <;> exact hp.1
          let a : U := ⟨z, hzU⟩
          have ha : σ a = cast (congrArg₂ LocalTangling (congrArg List.length (hL a hz)) rfl) (τ a) :=
            dite_eq_right hz
          rw [show z = a.val from rfl, labelled_block, ha, blockMatrix_cast (hL a hz), ← labelled_block]
          exact hOld
      have hpair := pairing_of_completion hSU hx hy hne (q := labelTanglings U n m 0 0 τ)
        (w := labelTanglings U n m C 0 σ) rfl hsub hfull hτ.1.1
      have hpair' : TangledPairing U false A A
          (uncolouredGraph U true (labelTanglings U n m C 0 σ) C 0).adj := hpair
      simp only [hτ, ite_true, H, show (fun z => f z (τ z)) = σ from rfl, hpair', le_refl]
    · simp [hτ]
  · have hz (τ : LocalTanglings U n m 0 0) :
        labelTanglings U n m 0 0 τ ∉ boundedConnection S M x y := fun h => hE ⟨τ, h⟩
    simp [hz]

/-- Comparison of the sourceless event with the switched mass, before
dividing by the two sourceless normalizers. -/
public theorem comparison_mass_lower
    {g lam : ℝ} {ρ : TanglingFamily} [IsProbabilityMeasure (singleLaw g lam)]
    (hmom : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    (hρ : IsTanglingLimit g lam ρ)
    {κ : ℝ≥0} {M : ℕ}
    (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ M + 2 → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    {U S : Finset Site} (hSU : S ⊆ U) (η : Field)
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hNx : latticeNeighbours x ⊆ U) (hNy : latticeNeighbours y ⊆ U) : by
  classical
  exact let K := latticeCoupling U η
    let A := pairMoment x y
    ((κ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (singleMoment g lam 2) ^ 2) *
        (∑' n : Current (Option Site), ∑' m : Current (Option Site),
          ∑' τ : LocalTanglings U n m 0 0,
            if labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y then
              currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m *
                tanglingWeight ρ U n m 0 0 τ
            else 0) ≤
      tangledSum g lam ρ U U true false K (A + A) 0 (fun q =>
        if TangledPairing U false A A (uncolouredGraph U true q (A + A) 0).adj
        then 1 else 0) := by
  classical
  intro K A
  have hcard : ({x, y} : Finset Site).card = 2 := by simp [hne]
  have hTU : ({x, y} : Finset Site) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy)
  unfold tangledSum
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases hn : currentWeight g lam U true K 0 n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam U false K 0 m = 0
  · simp [hm]
  have hweight := add_two_marks_lower hmom hTU (ghost := true) K n
  rw [hcard, ← twice_pairMoment hne] at hweight
  have ht := add_labels_pairing_lower hρ hκ hSU hx hy hne hNx hNy hn hm
  dsimp only at ht
  have he (τ : LocalTanglings U n m 0 0) :
      (if labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y then
        currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m *
          tanglingWeight ρ U n m 0 0 τ else 0) =
      (currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m) *
        (tanglingWeight ρ U n m 0 0 τ *
          (if labelTanglings U n m 0 0 τ ∈ boundedConnection S M x y then 1 else 0)) := by
    split_ifs <;> simp
  simp only [he]
  rw [ENNReal.tsum_mul_left]
  have hh := mul_le_mul' (mul_le_mul_left hweight (currentWeight g lam U false K 0 m)) ht
  convert hh using 1
  ac_rfl

end Phi44.Proofs.GPPSPerc
