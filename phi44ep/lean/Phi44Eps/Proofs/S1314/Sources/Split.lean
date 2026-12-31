module

public import Phi44Eps.Statements.S1314.ResponseSources
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S7.FiniteFlow.PairCumulant
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Mathlib.Tactic.Ring

/-!
# Cumulants with one or two products of spins

Paper `paper/phi44eps.tex`, lines 5158–5165. For a law `μ` let `W` be the family of the cumulants of the variables `⟨q_i,φ⟩`, and `pairCum μ y z q` the cumulant of `φ(y)φ(z)` and the `⟨q_i,φ⟩`.

* `pairCum_eq`: `pairCum μ y z q = W[q,δ_y,δ_z] + ∑_I W[q_I,δ_y] W[q_{I^c},δ_z]`.
* `quadCum_eq`: the same formula with one more entry `φ(a)φ(b)`; the new entry is in one of the two factors. `pairCum_snoc_eq`: with one more entry `⟨u,φ⟩`.
* `quadCum_comm`: the cumulant of `φ(a)φ(b)`, `φ(y)φ(z)` and the `⟨q_i,φ⟩` is symmetric in the two products. This symmetry is the reason why the functions of Section 14 solve the linear equation.
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.SourceFlow

variable {n : ℕ}

/-- The cumulant of `φ(y)φ(z)`, `⟨q₁,φ⟩`, …, `⟨q_n,φ⟩`. -/
@[expose] noncomputable def pairCum (μ : Measure Field) (y z : Site) (q : Fin n → Field) : ℝ :=
  jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ)

/-- The cumulant of `X`, `⟨q₁,φ⟩`, …, `⟨q_n,φ⟩`. -/
private noncomputable def xCum (μ : Measure Field) (X : Field → ℝ) (q : Fin n → Field) : ℝ := jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) X fun i φ => fieldPairing (q i) φ)

/-- The cumulant of `φ(a)φ(b)`, `φ(y)φ(z)`, `⟨q₁,φ⟩`, …, `⟨q_n,φ⟩`. -/
@[expose] noncomputable def quadCum (μ : Measure Field) (a b y z : Site) (q : Fin n → Field) : ℝ :=
  jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ a * φ b) (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ))

private theorem cum_congr {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (μ : Measure Field) {F : ι → Field → ℝ} {G : κ → Field → ℝ} (e : κ ≃ ι)
    (h : ∀ k, F (e k) = G k) : jointCumulant μ F = jointCumulant μ G := by
  rw [← LogLaplace.jointCumulant_equiv μ e F]
  exact congrArg _ (funext h)

/-- The exchange of the two added indices. -/
private def optionSwap (κ : Type*) : Option (Option κ) ≃ Option (Option κ) where
  toFun o := o.elim (some none) fun o => o.elim none fun k => some (some k)
  invFun o := o.elim (some none) fun o => o.elim none fun k => some (some k)
  left_inv := by rintro (_ | _ | k) <;> rfl
  right_inv := by rintro (_ | _ | k) <;> rfl

private theorem cum_swap {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : Measure Field) (A B : Field → ℝ) (F : κ → Field → ℝ) :
    jointCumulant μ (fun o : Option (Option κ) => o.elim A fun o => o.elim B F) = jointCumulant μ (fun o : Option (Option κ) => o.elim B fun o => o.elim A F) :=
  cum_congr μ (optionSwap κ) (by rintro (_ | _ | k) <;> rfl)

private theorem cum_option {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (μ : Measure Field) (A : Field → ℝ) {F : ι → Field → ℝ} {G : κ → Field → ℝ} (e : κ ≃ ι)
    (h : ∀ k, F (e k) = G k) : jointCumulant μ (fun o : Option ι => o.elim A F) = jointCumulant μ (fun o : Option κ => o.elim A G) :=
  cum_congr μ (Equiv.optionCongr e) (by rintro (_ | k); exacts [rfl, h k])

private theorem cum_rotate {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : Measure Field) (A B X : Field → ℝ) (F : κ → Field → ℝ) :
    jointCumulant μ (fun o : Option (Option (Option κ)) => o.elim X fun o => o.elim B fun o => o.elim A F) = jointCumulant μ (fun o : Option (Option (Option κ)) => o.elim B fun o => o.elim A fun o => o.elim X F) := by
  rw [cum_swap]
  exact cum_option μ B (optionSwap κ) (by rintro (_ | _ | k) <;> rfl)

private theorem cum_cons (μ : Measure Field) (A : Field → ℝ) (F : Fin n → Field → ℝ) :
    jointCumulant μ (Fin.cons (α := fun _ => Field → ℝ) A F) = jointCumulant μ (fun o : Option (Fin n) => o.elim A F) :=
  cum_congr μ (finSuccEquiv n).symm (by rintro (_ | k) <;> simp)

private theorem quadCum_option (μ : Measure Field) (a b y z : Site) (q : Fin n → Field) :
    quadCum μ a b y z q = jointCumulant μ (fun o : Option (Option (Fin n)) => o.elim (fun φ => φ a * φ b) fun o => o.elim (fun φ => φ y * φ z) fun i => fieldPairing (q i)) := by
  rw [quadCum, cum_cons]
  exact cum_option μ _ (finSuccEquiv n).symm (by rintro (_ | k) <;> simp)

theorem quadCum_comm (μ : Measure Field) (a b y z : Site) (q : Fin n → Field) : quadCum μ a b y z q = quadCum μ y z a b q := by
  rw [quadCum_option, quadCum_option, cum_swap]

/-- The cumulants are symmetric in the directions. -/
theorem pairCum_perm (μ : Measure Field) (y z : Site) (q : Fin n → Field) (σ : Equiv.Perm (Fin n)) : pairCum μ y z (q ∘ σ) = pairCum μ y z q := by
  rw [pairCum, pairCum, cum_cons, cum_cons]
  exact (cum_option (F := fun i => fieldPairing (q i)) (G := fun i => fieldPairing (q (σ i))) μ (fun φ => φ y * φ z) σ fun _ => rfl).symm

/-- The sum over the sets of indices, if one index is added. -/
private theorem sum_finset_option {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset (Option ι) → ℝ) :
    ∑ S, f S = ∑ I : Finset ι, (f (I.map Function.Embedding.some) + f (insertNone I)) := by
  rw [sum_add_distrib, ← sum_filter_not_add_sum_filter univ (fun S : Finset (Option ι) => none ∈ S)]
  congr 1
  · refine sum_nbij' eraseNone (fun I => I.map Function.Embedding.some) (fun _ _ => mem_univ _) (fun I _ => by simp) (fun S hS => ?_) (fun I _ => by simp) fun S hS => ?_
    · ext o
      have hS := (mem_filter.1 hS).2
      cases o <;> simp [hS]
    · congr 1
      ext o
      have hS := (mem_filter.1 hS).2
      cases o <;> simp [hS]
  · refine sum_nbij' eraseNone insertNone (fun _ _ => mem_univ _) (fun I _ => by simp) (fun S hS => ?_) (fun I _ => by simp) fun S hS => ?_
    · ext o
      have hS := (mem_filter.1 hS).2
      cases o <;> simp [hS]
    · congr 1
      ext o
      have hS := (mem_filter.1 hS).2
      cases o <;> simp [hS]

private theorem moments {κ : Type*} {μ : Measure Field} (hμ : HasExpMoments μ) {F : κ → Field → ℝ} (hF : ∀ k, GrowingSource.IsLocal (F k)) : HasJointMoments μ F :=
  fun Q => (GrowingSource.isLocal_prod Q hF).integrable hμ

private theorem local_pair (y z : Site) : GrowingSource.IsLocal fun φ : Field => φ y * φ z := (GrowingSource.isLocal_apply y).mul (GrowingSource.isLocal_apply z)

private theorem local_pairing {q : Field} (hq : q.support.Finite) : GrowingSource.IsLocal (fieldPairing q) := by
  rw [LogZ.fieldPairing_eq_support hq]
  exact GrowingSource.isLocal_linearSum _ _

private theorem pairing_single (x : Site) : fieldPairing (Pi.single x 1 : Field) = fun φ => φ x := funext fun φ => LogZ.fieldPairing_single x φ

variable {μ : Measure Field} {q : Fin n → Field}

/-- The cumulant with one product in terms of the cumulants of single spins. -/
theorem pairCum_eq (hμ : HasExpMoments μ) (hq : ∀ i, (q i).support.Finite) (y z : Site) :
    pairCum μ y z q = logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single y 1)) (Pi.single z 1)) +
      ∑ I : Finset (Fin n), logZDeriv μ (subfamilySnoc q I (Pi.single y 1)) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single z 1)) := by
  have hP := hμ.1
  have key := FiniteFlow.jointCumulant_mul μ (fun i => fieldPairing (q i)) (fun φ => φ y) (fun φ => φ z) (moments hμ fun o => by
    rcases o with _ | _ | i
    · exact GrowingSource.isLocal_apply z
    · exact GrowingSource.isLocal_apply y
    · exact local_pairing (hq i))
  rw [pairCum, cum_cons]
  refine key.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [LogZ.logZDeriv_snoc, pairing_single]
    exact (cum_option μ _ (finSuccEquivLast (n := n)).symm (by rintro (_ | k) <;> simp [pairing_single])).symm
  · refine sum_congr rfl fun I _ => ?_
    rw [LogZ.logZDeriv_subfamilySnoc, LogZ.logZDeriv_subfamilySnoc, pairing_single, pairing_single]

/-- The cumulant with one product and one more direction at the end. -/
private theorem xCum_snoc (μ : Measure Field) (X : Field → ℝ) (q : Fin n → Field) (a : Site) :
    xCum μ X (Fin.snoc (α := fun _ => Field) q (Pi.single a 1)) = jointCumulant μ (fun o : Option (Option (Fin n)) => o.elim X fun o => o.elim (fun φ => φ a) fun i => fieldPairing (q i)) := by
  rw [xCum, cum_cons]
  exact cum_option μ _ (finSuccEquivLast (n := n)).symm (by rintro (_ | k) <;> simp [pairing_single])

private noncomputable def insertNoneEquiv {ι : Type*} (I : Finset ι) : Option I ≃ (insertNone I : Finset (Option ι)) where
  toFun o := o.elim ⟨none, by simp⟩ fun i => ⟨some i.1, by simp⟩
  invFun o := match o with
    | ⟨none, _⟩ => none
    | ⟨some i, h⟩ => some ⟨i, by simpa using h⟩
  left_inv := by rintro (_ | i) <;> rfl
  right_inv := by rintro ⟨_ | i, h⟩ <;> rfl

private noncomputable def mapSomeEquiv {ι : Type*} (I : Finset ι) : I ≃ (I.map Function.Embedding.some : Finset (Option ι)) where
  toFun i := ⟨some i.1, by simp⟩
  invFun o := match o with
    | ⟨none, h⟩ => absurd h (by simp)
    | ⟨some i, h⟩ => ⟨i, by simpa using h⟩
  left_inv := by rintro i; rfl
  right_inv := by
    rintro ⟨_ | i, h⟩
    · exact absurd h (by simp)
    · rfl

/-- The block that contains the product. -/
private theorem block_mem (I : Finset (Fin n)) (S : Finset (Option (Fin n))) (hS : S = insertNone I) (a : Site) (X : Field → ℝ) :
    jointCumulant μ (fun o : Option S => o.elim (fun φ : Field => φ a) fun i => (i.1).elim X fun i => fieldPairing (q i)) = xCum μ X (subfamilySnoc q I (Pi.single a 1)) := by
  subst hS
  rw [subfamilySnoc, xCum_snoc, cum_swap]
  exact cum_option μ _ ((Equiv.optionCongr (I.orderIsoOfFin rfl).toEquiv).trans (insertNoneEquiv I)) (by rintro (_ | k) <;> rfl)

/-- The block that does not contain the product. -/
private theorem block_notMem (I : Finset (Fin n)) (S : Finset (Option (Fin n))) (hS : S = I.map Function.Embedding.some) (a : Site) (X : Field → ℝ) :
    jointCumulant μ (fun o : Option S => o.elim (fun φ : Field => φ a) fun i => (i.1).elim X fun i => fieldPairing (q i)) = logZDeriv μ (subfamilySnoc q I (Pi.single a 1)) := by
  subst hS
  rw [LogZ.logZDeriv_subfamilySnoc, pairing_single]
  exact cum_option μ _ (mapSomeEquiv I) fun k => rfl

private theorem compl_map (I : Finset (Fin n)) : (I.map Function.Embedding.some)ᶜ = insertNone Iᶜ := by
  ext o
  rcases o with _ | i <;> simp

private theorem compl_insertNone (I : Finset (Fin n)) : (insertNone I)ᶜ = Iᶜ.map Function.Embedding.some := by
  ext o
  rcases o with _ | i <;> simp

private theorem cum_add_entry (hμ : HasExpMoments μ) (hq : ∀ i, (q i).support.Finite) (a b : Site) {X : Field → ℝ} (hX : GrowingSource.IsLocal X) :
    jointCumulant μ (fun o : Option (Option (Fin n)) => o.elim (fun φ => φ a * φ b) fun o => o.elim X fun i => fieldPairing (q i)) =
      xCum μ X (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single a 1)) (Pi.single b 1)) +
      ∑ I : Finset (Fin n), (logZDeriv μ (subfamilySnoc q I (Pi.single a 1)) * xCum μ X (subfamilySnoc q Iᶜ (Pi.single b 1)) +
        xCum μ X (subfamilySnoc q I (Pi.single a 1)) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single b 1))) := by
  have hP := hμ.1
  let F : Option (Fin n) → Field → ℝ := fun o => o.elim X fun i => fieldPairing (q i)
  have key := FiniteFlow.jointCumulant_mul μ F (fun φ => φ a) (fun φ => φ b) (moments hμ fun o => by
    rcases o with _ | _ | _ | i
    · exact GrowingSource.isLocal_apply b
    · exact GrowingSource.isLocal_apply a
    · exact hX
    · exact local_pairing (hq i))
  refine key.trans ?_
  rw [sum_finset_option]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [xCum_snoc, ← cum_rotate]
    exact cum_option μ _ (Equiv.optionCongr (finSuccEquivLast (n := n))) fun o => by
      rcases o with _ | k
      · rfl
      · induction k using Fin.lastCases <;> simp [pairing_single]
  · refine sum_congr rfl fun I _ => ?_
    rw [← block_notMem I _ rfl a X, ← block_mem Iᶜ _ (compl_map I) b X, ← block_mem I _ rfl a X, ← block_notMem Iᶜ _ (compl_insertNone I) b X]

/-- The cumulant with two products in terms of the cumulants with one product. -/
theorem quadCum_eq (hμ : HasExpMoments μ) (hq : ∀ i, (q i).support.Finite) (a b y z : Site) :
    quadCum μ a b y z q = pairCum μ y z (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single a 1)) (Pi.single b 1)) +
      ∑ I : Finset (Fin n), (logZDeriv μ (subfamilySnoc q I (Pi.single a 1)) * pairCum μ y z (subfamilySnoc q Iᶜ (Pi.single b 1)) +
        pairCum μ y z (subfamilySnoc q I (Pi.single a 1)) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single b 1))) := by
  rw [quadCum_option, cum_add_entry hμ hq a b (local_pair y z)]
  rfl

private theorem xCum_pairing (μ : Measure Field) (q : Fin n → Field) (u : Field) : xCum μ (fieldPairing u) q = logZDeriv μ (Fin.snoc (α := fun _ => Field) q u) := by
  rw [xCum, cum_cons, LogZ.logZDeriv_snoc]

/-- The cumulant with one product and one more direction: the new direction is in one of the factors. -/
theorem pairCum_snoc_eq (hμ : HasExpMoments μ) (hq : ∀ i, (q i).support.Finite) (a b : Site) {u : Field} (hu : u.support.Finite) :
    pairCum μ a b (Fin.snoc (α := fun _ => Field) q u) =
      logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single a 1)) (Pi.single b 1)) u) +
      ∑ I : Finset (Fin n), (logZDeriv μ (subfamilySnoc q I (Pi.single a 1)) * logZDeriv μ (Fin.snoc (α := fun _ => Field) (subfamilySnoc q Iᶜ (Pi.single b 1)) u) +
        logZDeriv μ (Fin.snoc (α := fun _ => Field) (subfamilySnoc q I (Pi.single a 1)) u) * logZDeriv μ (subfamilySnoc q Iᶜ (Pi.single b 1))) := by
  have key := cum_add_entry hμ hq a b (local_pairing hu)
  simp only [xCum_pairing] at key
  rw [← key, pairCum, cum_cons]
  exact cum_option μ _ (finSuccEquivLast (n := n)).symm (by rintro (_ | k) <;> simp)

end Phi44Eps.Proofs.SourceFlow
