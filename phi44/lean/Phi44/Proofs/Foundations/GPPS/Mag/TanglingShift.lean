module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass
import all Phi44.Proofs.Foundations.GPPS.Cluster.TanglingReplacement

/-! # The finite tangling comparison outside the modified sites -/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSCluster

public theorem shifted_portList {V : Type} [Encodable V] (U : Finset V)
    (n d : Current (Option V)) (A : Moment V) (x : V)
    (hA : A x = 0) (hd : ∀ y, d s(some x, y) = 0) :
    portList U n A x = portList U (n + d) 0 x := by
  classical
  unfold portList
  simp only [Finsupp.add_apply, hd, add_zero, hA, Pi.zero_apply]

/-- At fixed bare currents, completing the touched blocks has cost at least
`κ ^ S.card`. All matrices outside those blocks are preserved. -/
public theorem tangling_shift_lower {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) {κ : ℝ≥0} {M : ℕ}
    (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ M → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    {U S : Finset Site} (hSU : S ⊆ U) {K : Edge (Option Site) → ℝ≥0}
    {A : Moment Site} {n m d : Current (Option Site)}
    (hn : currentWeight g lam U true K A n ≠ 0)
    (hn' : currentWeight g lam U true K 0 (n + d) ≠ 0)
    (hm : currentWeight g lam U false K 0 m ≠ 0)
    (hoff : ∀ x ∉ S, A x = 0 ∧ ∀ y, d s(some x, y) = 0)
    (hM : ∀ x ∈ S, (portList U (n + d) 0 x).length + (portList U m 0 x).length ≤ M)
    (F H : TangledPair Site → ℝ≥0∞)
    (hTest : ∀ τ : LocalTanglings U n m A 0, ∀ υ : LocalTanglings U (n + d) m 0 0,
      (∀ x ∉ S, (labelTanglings U n m A 0 τ).2 x = (labelTanglings U (n + d) m 0 0 υ).2 x) →
      F (labelTanglings U n m A 0 τ) ≤ H (labelTanglings U (n + d) m 0 0 υ)) :
    (κ : ℝ≥0∞) ^ S.card * (∑' τ : LocalTanglings U n m A 0,
      tanglingWeight ρ U n m A 0 τ * F (labelTanglings U n m A 0 τ)) ≤
      ∑' τ : LocalTanglings U (n + d) m 0 0,
        tanglingWeight ρ U (n + d) m 0 0 τ * H (labelTanglings U (n + d) m 0 0 τ) := by
  classical
  let L (x : U) := portList U n A x
  let L' (x : U) := portList U (n + d) 0 x
  let R (x : U) := portList U m 0 x
  have hL (x : U) (hx : x.val ∉ S) : L x = L' x :=
    shifted_portList U n d A x (hoff x hx).1 (hoff x hx).2
  let f (x : U) (a : LocalTangling (L x).length (R x).length) :
      LocalTangling (L' x).length (R x).length :=
    if hx : x.val ∈ S then complete
    else cast (congrArg₂ LocalTangling (congrArg List.length (hL x hx)) rfl) a
  let w (x : U) : ℝ≥0∞ := if x.val ∈ S then κ else 1
  have hw : ∏ x : U, w x = (κ : ℝ≥0∞) ^ S.card := by
    rw [← Finset.prod_subtype U (fun _ => Iff.rfl) (fun x => if x ∈ S then (κ : ℝ≥0∞) else 1)]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU, Finset.prod_const]
  have hpush (x : U) (b : LocalTangling (L' x).length (R x).length) :
      w x * (∑ a : LocalTangling (L x).length (R x).length,
        if f x a = b then ρ _ _ a else 0) ≤ ρ _ _ b := by
    by_cases hx : x.val ∈ S
    · have hp := Phi44.Proofs.GPPS.Switch.even_ports (Finset.Subset.refl U)
        (fun _ h h' => (h' h).elim) hn x
      have hp' := even_ports_of_weight_ne_zero hn' x
      have hr := even_ports_of_weight_ne_zero hm x
      obtain ⟨_, _, hlim⟩ := hρ
      have hc := hκ _ _ hp' hr (hM x hx) _ (complete_admissible hp' hr)
      simpa only [w, f, hx, ite_true, dite_true] using local_complete_push (hlim _ _ hp hr).1 hc b
    · simp only [w, f, hx, ite_false, dite_false, one_mul]
      exact (local_identity_push (congrArg List.length (hL x hx)) rfl ρ b).le
  have he (τ : LocalTanglings U n m A 0) (x : Site) (hx : x ∉ S) :
      (labelTanglings U n m A 0 τ).2 x =
        (labelTanglings U (n + d) m 0 0 (fun z => f z (τ z))).2 x := by
    by_cases hxU : x ∈ U
    · let z : U := ⟨x, hxU⟩
      change (labelTanglings U n m A 0 τ).2 z.val =
        (labelTanglings U (n + d) m 0 0 (fun z => f z (τ z))).2 z.val
      have hblock : (labelTanglings U n m A 0 τ).2 z.val =
          blockMatrix (L z) (R z) (τ z) := by
        funext p r
        simp only [labelTanglings, z.property, dite_true, blockMatrix, L, R]
        split_ifs <;> rfl
      rw [hblock, labelTanglings_block]
      simp only [f, show z.val ∉ S from hx, dite_false]
      exact (blockMatrix_cast (hL z hx) (τ z)).symm
    · simp [labelTanglings, hxU]
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum (fun τ =>
    mul_le_mul_right (hTest τ (fun z => f z (τ z)) (he τ)) _)) _).trans ?_
  simp only [tsum_fintype, tanglingWeight, ← hw]
  exact product_push_lower (fun _ a => ρ _ _ a) (fun _ b => ρ _ _ b) f w hpush
    (fun τ => H (labelTanglings U (n + d) m 0 0 τ))

end Phi44.Proofs.GPPSMag
