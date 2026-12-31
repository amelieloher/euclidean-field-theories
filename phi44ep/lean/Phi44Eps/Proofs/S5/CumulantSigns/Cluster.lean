module

public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Phi44Eps.Proofs.S6.TwoCurrents.Sums
import Phi44Eps.Proofs.S6.TwoCurrents.Split

/-!
# The covariance numerator with a ghost vertex

The switching lemma cancels the part of the two-current sum whose marked
cluster contains the ghost vertex. The currents on a prescribed marked cluster
then separate from the two sourceless currents on its complement.
This is the current factorization used at lines 887–891 of the paper.
-/

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs.CumulantSigns

open TwoCurrents

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The covariance numerator left after switching away the ghost-connected terms. -/
private theorem ghost_covariance_numerator {J : Matrix V V ℝ} (hJ : J.IsSymm) (u v ghost : V) :
    currentSum J (oddSites ![u, v]) * currentPartition J -
      currentSum J (oddSites ![u, ghost]) * currentSum J (oddSites ![ghost, v]) =
    pairSum J (oddSites ![u, v]) ∅ (fun k l => if ghost ∉ (k + l).cluster u then 1 else 0) := by
  have hprod := pairSum_const hJ (oddSites ![u, v]) ∅ 1
  rw [one_mul] at hprod
  have hb : ∃ C : ℝ, ∀ k l : Current V, |if ghost ∈ (k + l).cluster u then (1 : ℝ) else 0| ≤ C :=
    ⟨1, fun _ _ => by split_ifs <;> simp⟩
  rw [currentPartition_eq, ← hprod, ← sum_mem hJ, ← pairSum_sub hJ _ _ ⟨1, by simp⟩ hb]
  refine pairSum_congr J fun k l _ _ => ?_
  by_cases h : ghost ∈ (k + l).cluster u <;> simp [h]

open Classical in
private noncomputable def split (U : Finset V) :
    Current V ≃ ({e // Meets U e} → ℕ) × Current ↥Uᶜ :=
  (Equiv.piEquivPiSubtypeProd (Meets U) fun _ => ℕ).trans
    ((Equiv.refl _).prodCongr
      ((Equiv.ofBijective (fun e : Bond ↥Uᶜ => (⟨liftBond U e, (not_meets_iff _).2 ⟨e, rfl⟩⟩ : {e // ¬ Meets U e}))
        ⟨fun e e' h => liftBond_injective U (congrArg Subtype.val h), fun e => by
          obtain ⟨e', h⟩ := (not_meets_iff e.1).1 e.2
          exact ⟨e', Subtype.ext h⟩⟩).symm.arrowCongr (Equiv.refl ℕ)))

private noncomputable def extend (U : Finset V) (a : {e // Meets U e} → ℕ) : Current V :=
  open Classical in fun e => if he : Meets U e then a ⟨e, he⟩ else 0

private theorem extend_split (U : Finset V) (k : Current V) : extend U (split U k).1 = inner U k := by
  classical
  funext e
  change extend U (fun e => k e.1) e = _
  by_cases he : Meets U e <;> simp [extend, TwoCurrents.inner, he]

private theorem split_snd (U : Finset V) (k : Current V) : (split U k).2 = outer U k := rfl

private theorem tsum_split_pair (U : Finset V) (f : Current V → Current V → ℝ)
    (g : Current ↥Uᶜ → Current ↥Uᶜ → ℝ)
    (hf : Summable fun p : Current V × Current V => f (inner U p.1) (inner U p.2) * g (outer U p.1) (outer U p.2)) :
    (∑' p : Current V × Current V, f (inner U p.1) (inner U p.2) * g (outer U p.1) (outer U p.2)) =
      (∑' a : ({e // Meets U e} → ℕ) × ({e // Meets U e} → ℕ), f (extend U a.1) (extend U a.2)) *
        ∑' b : Current ↥Uᶜ × Current ↥Uᶜ, g b.1 b.2 := by
  let A := {e // Meets U e} → ℕ
  let B := Current ↥Uᶜ
  let e : Current V × Current V ≃ (A × A) × (B × B) :=
    ((split U).prodCongr (split U)).trans (Equiv.prodProdProdComm A B A B)
  let F (a : A × A) := f (extend U a.1) (extend U a.2)
  let G (b : B × B) := g b.1 b.2
  have he (p : Current V × Current V) :
      f (inner U p.1) (inner U p.2) * g (outer U p.1) (outer U p.2) =
        (fun q : (A × A) × (B × B) => F q.1 * G q.2) (e p) := by
    change _ = f (extend U (split U p.1).1) (extend U (split U p.2).1) *
      g (split U p.1).2 (split U p.2).2
    rw [extend_split, extend_split, split_snd, split_snd]
  simp only [he] at hf ⊢
  have hs : Summable (fun q : (A × A) × (B × B) => F q.1 * G q.2) := e.summable_iff.1 hf
  refine (e.tsum_eq (fun q : (A × A) × (B × B) => F q.1 * G q.2)).trans ?_
  rw [hs.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, F, G]
  rfl

private noncomputable def clusterTerm (J : Matrix V V ℝ) (U : Finset V) (u v : V) (k l : Current V) : ℝ :=
  open Classical in
  if k.sources = oddSites ![u, v] ∧ l.sources = ∅ ∧ (k + l).cluster u = U then k.weight J * l.weight J else 0

omit [DecidableEq V] in
private theorem cluster_inner_both (U : Finset V) (u : V) (k l : Current V) :
    (inner U k + inner U l).cluster u = U ↔ (k + l).cluster u = U := by
  rw [cluster_inner_iff, add_comm k, cluster_inner_iff, add_comm l]

private theorem term_eq {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (J : Matrix V V ℝ) (p : Current V × Current V) :
    pairTerm J (oddSites ![u, v]) ∅ (fun k l => if (k + l).cluster u = U then 1 else 0) p =
      clusterTerm J U u v (inner U p.1) (inner U p.2) *
        pairTerm (fun a b : ↥Uᶜ => J a b) ∅ ∅ (fun _ _ => 1) (outer U p.1, outer U p.2) := by
  classical
  obtain ⟨k, l⟩ := p
  dsimp only [pairTerm, clusterTerm]
  simp only [cluster_inner_both]
  by_cases h : (k + l).cluster u = U
  · have hs : oddSites ![u, v] ⊆ U := fun x hx => by
      rw [mem_oddSites_pair] at hx
      by_cases hux : u = x
      · exact hux ▸ hu
      · exact ((Classical.not_iff.1 hx).1 hux) ▸ hv
    have hk := sources_eq_iff (closed_of_cluster h) hs (fun _ _ => Iff.rfl) (T := ∅) fun x =>
      iff_of_false (fun hx => (mem_compl.1 x.2) (hs hx)) (notMem_empty _)
    have h' : (l + k).cluster u = U := by rw [add_comm]; exact h
    have hl := sources_eq_iff (closed_of_cluster h') (empty_subset U)
      (fun _ _ => Iff.rfl) (T := ∅) fun _ => by simp only [notMem_empty]
    simp only [h, ite_true, and_true, hk, hl]
    by_cases hi : (inner U k).sources = oddSites ![u, v] ∧ (inner U l).sources = ∅
    · by_cases ho : (outer U k).sources = ∅ ∧ (outer U l).sources = ∅
      · simp only [hi.1, hi.2, ho.1, ho.2, and_self, ite_true, mul_one]
        rw [weight_eq J U k, weight_eq J U l, mul_mul_mul_comm]
      · have hh : ¬ (((inner U k).sources = oddSites ![u, v] ∧ (outer U k).sources = ∅) ∧
          ((inner U l).sources = ∅ ∧ (outer U l).sources = ∅)) := fun ha => ho ⟨ha.1.2, ha.2.2⟩
        simp only [hh, ho, ite_false, mul_zero]
    · have hh : ¬ (((inner U k).sources = oddSites ![u, v] ∧ (outer U k).sources = ∅) ∧
          ((inner U l).sources = ∅ ∧ (outer U l).sources = ∅)) := fun ha => hi ⟨ha.1.1, ha.2.1⟩
      simp only [hh, hi, ite_false, zero_mul]
  · simp [h, mul_zero]

/-- At a prescribed cluster, the two outside currents are both sourceless. -/
private theorem pairSum_cluster (J : Matrix V V ℝ) (hJ : J.IsSymm) (U : Finset V) (u v : V) (hu : u ∈ U) (hv : v ∈ U) :
    pairSum J (oddSites ![u, v]) ∅ (fun k l => if (k + l).cluster u = U then 1 else 0) =
      (∑' a : ({e // Meets U e} → ℕ) × ({e // Meets U e} → ℕ), clusterTerm J U u v (extend U a.1) (extend U a.2)) *
        currentPartition (fun a b : ↥Uᶜ => J a b) ^ 2 := by
  classical
  have hJ' : Matrix.IsSymm (fun a b : ↥Uᶜ => J a b) :=
    Matrix.IsSymm.ext fun a b => hJ.apply a.1 b.1
  let G (k l : Current ↥Uᶜ) := pairTerm (fun a b : ↥Uᶜ => J a b) ∅ ∅ (fun _ _ => 1) (k, l)
  have he := term_eq hu hv J
  have hsum : Summable fun p : Current V × Current V =>
      clusterTerm J U u v (inner U p.1) (inner U p.2) * G (outer U p.1) (outer U p.2) := by
    exact (summable_pairTerm hJ (oddSites ![u, v]) ∅
      (F := fun k l => if (k + l).cluster u = U then 1 else 0)
      ⟨1, fun _ _ => by split_ifs <;> simp⟩).congr he
  rw [pairSum, tsum_congr he, tsum_split_pair U _ G hsum]
  have hG : ∑' b : Current ↥Uᶜ × Current ↥Uᶜ, G b.1 b.2 = currentPartition (fun a b : ↥Uᶜ => J a b) ^ 2 := by
    change pairSum _ ∅ ∅ (fun _ _ => 1) = _
    rw [pairSum_const hJ', one_mul, pow_two]
    rfl
  rw [hG]

private noncomputable def coefficient (J : Matrix V V ℝ) (U : Finset V) (u v : V) : ℝ :=
  ∑' a : ({e // Meets U e} → ℕ) × ({e // Meets U e} → ℕ),
    clusterTerm J U u v (extend U a.1) (extend U a.2)

private theorem coefficient_nonneg {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (U : Finset V) (u v : V) :
    0 ≤ coefficient J U u v := by
  apply tsum_nonneg
  intro a
  unfold clusterTerm
  split_ifs
  · exact mul_nonneg (weight_nonneg hJ _) (weight_nonneg hJ _)
  · exact le_rfl

private theorem weight_extend_congr {J K : Matrix V V ℝ} (U : Finset V) (hJ : J.IsSymm) (hK : K.IsSymm)
    (h : ∀ x ∈ U, ∀ y ∈ U, J x y = K x y) (a : {e // Meets U e} → ℕ) (hc : Closed U (extend U a)) :
    (extend U a).weight J = (extend U a).weight K := by
  classical
  refine prod_congr rfl fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ x y =>
    let e : Bond V := ⟨s(x, y), he⟩
    change bondCoupling J e ^ extend U a e / _ = bondCoupling K e ^ extend U a e / _
    by_cases hz : extend U a e = 0
    · simp only [hz, pow_zero]
    · have hmeet : Meets U e := by
        by_contra hm
        exact hz (dite_eq_right hm)
      rw [show bondCoupling J e = J x y from bondCoupling_mk hJ he,
        show bondCoupling K e = K x y from bondCoupling_mk hK he,
        h x (hc e hz hmeet x (Sym2.mem_mk_left x y)) y (hc e hz hmeet y (Sym2.mem_mk_right x y))]

private theorem coefficient_congr {J K : Matrix V V ℝ} (U : Finset V) (u v : V) (hJ : J.IsSymm) (hK : K.IsSymm)
    (h : ∀ x ∈ U, ∀ y ∈ U, J x y = K x y) : coefficient J U u v = coefficient K U u v := by
  unfold coefficient
  refine tsum_congr fun a => ?_
  unfold clusterTerm
  split_ifs with ha
  · have hs : (extend U a.2 + extend U a.1).cluster u = U := by rw [add_comm]; exact ha.2.2
    rw [weight_extend_congr U hJ hK h _ (closed_of_cluster ha.2.2),
      weight_extend_congr U hJ hK h _ (closed_of_cluster hs)]
  · rfl

private theorem pairSum_partition {J : Matrix V V ℝ} (hJ : J.IsSymm) (u v ghost : V) :
    pairSum J (oddSites ![u, v]) ∅ (fun k l => if ghost ∉ (k + l).cluster u then 1 else 0) =
      ∑ U : Finset V, if ghost ∉ U ∧ u ∈ U ∧ v ∈ U then
        pairSum J (oddSites ![u, v]) ∅ (fun k l => if (k + l).cluster u = U then 1 else 0) else 0 := by
  classical
  let f (U : Finset V) := pairTerm J (oddSites ![u, v]) ∅ (fun k l => if (k + l).cluster u = U then 1 else 0)
  have hs (U : Finset V) : Summable (f U) :=
    summable_pairTerm hJ _ _ ⟨1, fun _ _ => by split_ifs <;> simp⟩
  let g (U : Finset V) (p : Current V × Current V) :=
    if ghost ∉ U ∧ u ∈ U ∧ v ∈ U then f U p else 0
  have hg (U : Finset V) : Summable (g U) := by
    by_cases h : ghost ∉ U ∧ u ∈ U ∧ v ∈ U
    · simpa only [g, ite_eq_left h] using hs U
    · simp [g, h]
  have hG (U : Finset V) : (∑' p, g U p) =
      if ghost ∉ U ∧ u ∈ U ∧ v ∈ U then pairSum J (oddSites ![u, v]) ∅
        (fun k l => if (k + l).cluster u = U then 1 else 0) else 0 := by
    by_cases h : ghost ∉ U ∧ u ∈ U ∧ v ∈ U <;> simp [g, f, h, pairSum]
  simp only [← hG]
  rw [← Summable.tsum_finsetSum (fun U _ => hg U), pairSum]
  refine tsum_congr fun ⟨k, l⟩ => ?_
  let U₀ := (k + l).cluster u
  rw [sum_eq_single U₀ _ (fun h => absurd (mem_univ _) h)]
  · by_cases hk : k.sources = oddSites ![u, v] ∧ l.sources = ∅
    · have hu₀ : u ∈ U₀ := (k + l).self_mem_cluster u
      have hv₀ : v ∈ U₀ := mem_cluster_add_left (mem_cluster_of_sources hk.1)
      simp [g, f, U₀, pairTerm, hk, hu₀, hv₀]
    · simp [g, f, pairTerm, hk]
  · intro U _ hU
    have hne : (k + l).cluster u ≠ U := Ne.symm hU
    by_cases hh : ghost ∉ U ∧ u ∈ U ∧ v ∈ U <;> simp [g, f, pairTerm, hh, hne]

/-- Covariance expansion on the graph with a ghost vertex.  The coefficients depend only on the unaugmented couplings. -/
public theorem ghost_cluster_expansion (J : Matrix V V ℝ) (hJ : IsFerromagnetic J) (u v ghost : V) :
    ∃ w : Finset V → ℝ, (∀ U, 0 ≤ w U) ∧ (∀ U, ghost ∈ U → w U = 0) ∧
      ∀ K : Matrix V V ℝ, K.IsSymm → (∀ x ≠ ghost, ∀ y ≠ ghost, K x y = J x y) →
        currentSum K (oddSites ![u, v]) * currentPartition K -
            currentSum K (oddSites ![u, ghost]) * currentSum K (oddSites ![ghost, v]) =
          ∑ U : Finset V, w U * currentPartition (fun a b : ↥Uᶜ => K a b) ^ 2 := by
  classical
  let w (U : Finset V) := if ghost ∉ U ∧ u ∈ U ∧ v ∈ U then coefficient J U u v else 0
  refine ⟨w, fun U => ?_, fun U hg => by simp [w, hg], fun K hK hKJ => ?_⟩
  · unfold w
    split_ifs
    · exact coefficient_nonneg hJ U u v
    · exact le_rfl
  rw [ghost_covariance_numerator hK, pairSum_partition hK]
  refine sum_congr rfl fun U _ => ?_
  by_cases hh : ghost ∉ U ∧ u ∈ U ∧ v ∈ U
  · have hc : coefficient K U u v = coefficient J U u v :=
      coefficient_congr U u v hK hJ.1 fun x hx y hy => hKJ x (fun e => hh.1 (e ▸ hx)) y (fun e => hh.1 (e ▸ hy))
    rw [ite_eq_left hh, pairSum_cluster K hK U u v hh.2.1 hh.2.2]
    exact congrArg (· * _) (hc.trans (ite_eq_left hh).symm)
  · simp [w, hh]

end Phi44Eps.Proofs.CumulantSigns
