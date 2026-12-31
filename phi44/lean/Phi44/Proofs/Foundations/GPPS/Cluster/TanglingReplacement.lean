module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Modification
import Phi44.Proofs.Foundations.GPPS.Cluster.Product
import Phi44.Proofs.Foundations.GPPS.Limit.PortLists

/-! # Replacing the partitions on the modified blocks by complete tanglings

The conditional block probabilities give the tangling factor in GPPS
Proposition 5.11.
-/

open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private def complete {s t : ℕ} : LocalTangling s t := fun _ _ => true

private theorem complete_admissible {s t : ℕ} (hs : Even s) (ht : Even t) :
    IsAdmissible (complete (s := s) (t := t)) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ => ?_⟩
  simpa [complete] using And.intro hs ht

private theorem complete_blockMatrix {V : Type} (L R : List (Port V)) (p r : ColouredPort V) :
    blockMatrix L R complete p r = true ↔
      p.2 ∈ (if p.1 then R else L) ∧ r.2 ∈ (if r.1 then R else L) := by
  refine ⟨blockMatrix_present, ?_⟩
  rintro ⟨h₁, h₂⟩
  cases hp : p.1 <;> cases hr : r.1 <;>
    simp only [hp, hr, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
  all_goals
    simp [blockMatrix, hp, hr, List.idxOf_lt_length_iff, h₁, h₂, complete]

private theorem blockMatrix_cast {V : Type} {L L' R : List (Port V)} (e : L = L')
    (p : LocalTangling L.length R.length) :
    blockMatrix L' R (cast (congrArg₂ LocalTangling (congrArg List.length e) rfl) p) =
      blockMatrix L R p := by
  subst L'
  rfl

private theorem latticePort_label {g lam : ℝ} {U : Finset Site} {η : Field}
    {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0)
    {x : Site} (hx : latticeNeighbours x ⊆ U) {p : ColouredPort Site}
    (τ : LocalTanglings U n m 0 0) :
    latticePort (labelTanglings U n m 0 0 τ) x p ↔
      p.2 ∈ (if p.1 then portList U m 0 x else portList U n 0 x) := by
  have hc : (if p.1 then portList U m 0 x else portList U n 0 x) =
      portList U (if p.1 then m else n) 0 x := by cases p.1 <;> rfl
  rw [hc, mem_sourceless_portList]
  constructor
  · rcases p with ⟨c, (⟨(_ | y), i⟩ | i)⟩
    · exact False.elim
    · intro h
      refine ⟨some y, i, rfl, hx h.1, fun h' => ne_of_mem_latticeNeighbours h.1
          (Option.some.inj h').symm, ?_⟩
      cases c <;> exact h.2
    · exact False.elim
  · rintro ⟨v, i, hp, _, _, hi⟩
    have he : s(some x, v) ∈ latticeIncident x := by
      by_contra h
      have hzero : (if p.1 then m else n) s(some x, v) = 0 := by
        cases hc' : p.1
        · simpa only [hc', Bool.false_eq_true, ite_false] using incident_current_zero hx hn v h
        · simpa only [hc', ite_true] using incident_current_zero hx hm v h
      exact (Nat.not_lt_zero _) (hzero ▸ hi)
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he
    have hv : v = some y := by
      rcases Sym2.eq_iff.mp heq with h | h
      · exact h.2.symm
      · exact (h.2.trans h.1).symm
    subst v
    obtain ⟨c, p⟩ := p
    change p = .inl (some y, i) at hp
    subst p
    refine ⟨hy, ?_⟩
    cases c <;> exact hi

private theorem portList_unchanged {U S : Finset Site} {F : Finset (Edge (Option Site))}
    (hF : ∀ e ∈ F, ∀ x : Site, some x ∈ e → x ∈ S)
    (n : Current (Option Site)) {x : Site} (hx : x ∉ S) :
    portList U (n + doubleBonds F) 0 x = portList U n 0 x := by
  apply sourceless_portList_local (Finset.Subset.refl U) x
  · intro y _
    have he : s(some x, y) ∉ F := fun he => hx (hF _ he _ (Sym2.mem_mk_left _ _))
    simp [doubleBonds_notMem he]
  · exact fun _ hy hn => (hn hy).elim

private theorem local_complete_push {s t u v : ℕ} {ρ : TanglingFamily}
    (hold : (∑ p : LocalTangling s t, ρ s t p) = 1) {κ : ℝ≥0}
    (hκ : (κ : ℝ≥0∞) ≤ ρ u v complete) (b : LocalTangling u v) :
    (κ : ℝ≥0∞) * (∑ a : LocalTangling s t, if complete = b then ρ s t a else 0) ≤ ρ u v b := by
  classical
  by_cases hb : complete = b
  · subst b
    simpa only [ite_true, hold, mul_one] using hκ
  · simp [hb]

private theorem local_identity_push {s t u v : ℕ} (hs : s = u) (ht : t = v)
    (ρ : TanglingFamily) (b : LocalTangling u v) :
    (∑ a : LocalTangling s t, if cast (congrArg₂ LocalTangling hs ht) a = b then ρ s t a else 0) =
      ρ u v b := by
  subst u v
  classical
  simp

/-- Uniform replacement bound with the bare currents fixed. The test can
read the entire modified configuration. -/
public theorem tanglingReplacement_lower {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) {κ : ℝ≥0} {M : ℕ}
    (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ M → ∀ p : LocalTangling s t,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    {U S : Finset Site} (hSU : S ⊆ U)
    (hNbr : ∀ x ∈ S, latticeNeighbours x ⊆ U)
    {F : Finset (Edge (Option Site))}
    (hF : ∀ e ∈ F, ∀ x : Site, some x ∈ e → x ∈ S)
    {η : Field} {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hn' : currentWeight g lam U true (latticeCoupling U η) 0 (n + doubleBonds F) ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0)
    (hM : ∀ x ∈ S, (portList U (n + doubleBonds F) 0 x).length + (portList U m 0 x).length ≤ M)
    (H : TangledPair Site → ℝ≥0∞) :
    (κ : ℝ≥0∞) ^ S.card * (∑' τ : LocalTanglings U n m 0 0,
      tanglingWeight ρ U n m 0 0 τ * H (completeInsertion S F (labelTanglings U n m 0 0 τ))) ≤
      ∑' τ : LocalTanglings U (n + doubleBonds F) m 0 0,
        tanglingWeight ρ U (n + doubleBonds F) m 0 0 τ *
          H (labelTanglings U (n + doubleBonds F) m 0 0 τ) := by
  classical
  let n' := n + doubleBonds F
  let L (x : U) := portList U n 0 x
  let L' (x : U) := portList U n' 0 x
  let R (x : U) := portList U m 0 x
  have hL (x : U) (hx : x.val ∉ S) : L x = L' x :=
    (portList_unchanged hF n hx).symm
  let f (x : U) (a : LocalTangling (L x).length (R x).length) :
      LocalTangling (L' x).length (R x).length :=
    if hx : x.val ∈ S then complete
    else cast (congrArg₂ LocalTangling (congrArg List.length (hL x hx)) rfl) a
  let d (x : U) : ℝ≥0∞ := if x.val ∈ S then κ else 1
  have hd : ∏ x : U, d x = (κ : ℝ≥0∞) ^ S.card := by
    rw [← Finset.prod_subtype U (fun _ => Iff.rfl) (fun x => if x ∈ S then (κ : ℝ≥0∞) else 1)]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU, Finset.prod_const]
  have hpush (x : U) (b : LocalTangling (L' x).length (R x).length) :
      d x * (∑ a : LocalTangling (L x).length (R x).length,
        if f x a = b then ρ _ _ a else 0) ≤ ρ _ _ b := by
    by_cases hx : x.val ∈ S
    · have hLp := even_ports_of_weight_ne_zero hn x
      have hLp' := even_ports_of_weight_ne_zero hn' x
      have hRp := even_ports_of_weight_ne_zero hm x
      obtain ⟨_, _, hlim⟩ := hρ
      have hc := hκ _ _ hLp' hRp (hM x hx) _ (complete_admissible hLp' hRp)
      simpa only [d, f, hx, ite_true, dite_true] using
        local_complete_push (hlim _ _ hLp hRp).1 hc b
    · simp only [d, f, hx, ite_false, dite_false, one_mul]
      exact (local_identity_push (congrArg List.length (hL x hx)) rfl ρ b).le
  have hlabel (τ : LocalTanglings U n m 0 0) :
      completeInsertion S F (labelTanglings U n m 0 0 τ) =
        labelTanglings U n' m 0 0 (fun x => f x (τ x)) := by
    apply Prod.ext
    · rfl
    funext x p r
    by_cases hx : x ∈ U
    · let z : U := ⟨x, hx⟩
      change _ = (labelTanglings U n' m 0 0 (fun x => f x (τ x))).2 z.val p r
      rw [labelTanglings_block]
      by_cases hs : x ∈ S
      · simp only [completeInsertion, hs, ite_true, f, show z.val ∈ S from hs, dite_true]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, complete_blockMatrix]
        let τ' : LocalTanglings U n' m 0 0 := fun x => f x (τ x)
        have hport (a : ColouredPort Site) :
            latticePort (labelTanglings U n' m 0 0 τ') x a ↔
              latticePort (((fun e => n e + doubleBonds F e), m),
                (labelTanglings U n m 0 0 τ).2) x a := by
          rcases a with ⟨c, (⟨(_ | y), i⟩ | i)⟩
          · rfl
          · cases c <;> rfl
          · rfl
        exact ((hport p).symm.trans (latticePort_label hn' hm (hNbr x hs) τ')).and
          ((hport r).symm.trans (latticePort_label hn' hm (hNbr x hs) τ'))
      · simp only [completeInsertion, hs, ite_false, f, show z.val ∉ S from hs, dite_false]
        change (labelTanglings U n m 0 0 τ).2 z.val p r = _
        rw [labelTanglings_block]
        exact congrFun (congrFun (blockMatrix_cast (hL z hs) (τ z)).symm p) r
    · have hs : x ∉ S := fun hs => hx (hSU hs)
      simp [completeInsertion, labelTanglings, hx, hs]
  simp only [tsum_fintype, hlabel, tanglingWeight, ← hd]
  exact product_push_lower (fun _ a => ρ _ _ a) (fun _ b => ρ _ _ b) f d hpush
    (fun τ => H (labelTanglings U n' m 0 0 τ))

end Phi44.Proofs.GPPSCluster
