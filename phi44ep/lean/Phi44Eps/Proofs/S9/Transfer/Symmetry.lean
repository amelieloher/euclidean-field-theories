module

public import Phi44Eps.Proofs.S9.Transfer.Fubini
public import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# Reordering the directions

The series `jetSeries` of a symmetric derivative does not depend on the order of the directions (`jetSeries_equiv`). So the terms with `I = ∅` and `I = {j}` of the derivative of the drift are the ones that Itô's formula gives for the drift and for the responses
(`jetSeries_empty`, `jetSeries_singleton`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.Transfer

/-- The derivative of order `n` at `h` is symmetric. -/
@[expose] def IsSymmAt (T : SourceJet) (n : ℕ) (h : Field) : Prop := ∀ (x : Fin n → Site) (σ : Equiv.Perm (Fin n)), T n h (deltas (x ∘ σ)) = T n h (deltas x)

theorem isSymmAt_of_jet {T : SourceJet} (hT : IsSourceJet T) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) : IsSymmAt T n h := fun x σ => hT.symm n hn h hh (deltas x) (fun i => finite_support_single (x i)) σ

theorem jetSeries_equiv {T : SourceJet} {n n' : ℕ} {h : Field} (hT : IsSymmAt T n' h) (e : Fin n ≃ Fin n') (v : Fin n' → Field) : jetSeries T h (fun i => v (e i)) = jetSeries T h v := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr e
  rw [jetSeries, jetSeries, ← (Equiv.arrowCongr e.symm (Equiv.refl Site)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : (Equiv.arrowCongr e.symm (Equiv.refl Site)) x = x ∘ e := by
    funext i
    simp [Equiv.arrowCongr]
  rw [h1, jetTerm, jetTerm]
  congr 1
  · exact e.prod_comp fun i => v i (x i)
  · exact hT x e

variable {l : ℕ}

private theorem exists_equiv_empty (w : Fin l → Field) (u : Field) : ∃ e : Fin ((∅ᶜ : Finset (Fin l)).card + 1) ≃ Fin (l + 1), ∀ i, subfamilySnoc w ∅ᶜ u i = snoc w u (e i) := by
  let f : Fin ((∅ᶜ : Finset (Fin l)).card + 1) → Fin (l + 1) := Fin.snoc (α := fun _ => Fin (l + 1)) (fun k => ((∅ᶜ : Finset (Fin l)).orderEmbOfFin rfl k).castSucc) (Fin.last l)
  have hf : Function.Injective f := by
    intro i i'
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun i' => ?_) i'
    · exact fun _ => rfl
    · intro h
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (Fin.castSucc_lt_last _).ne'
    · intro h
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (Fin.castSucc_lt_last _).ne
    · intro h
      simp only [f, Fin.snoc_castSucc] at h
      rw [((∅ᶜ : Finset (Fin l)).orderEmbOfFin rfl).injective (Fin.castSucc_injective _ h)]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩), fun i => ?_⟩
  change _ = snoc w u (f i)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [f, Fin.snoc_last, snoc_last, subfamilySnoc]
  · simp only [f, Fin.snoc_castSucc, snoc_castSucc, subfamilySnoc]

theorem jetSeries_empty {T : SourceJet} {h : Field} (hT : IsSymmAt T (l + 1) h) (w : Fin l → Field) (u : Field) : jetSeries T h (subfamilySnoc w ∅ᶜ u) = jetSeries T h (snoc w u) := by
  obtain ⟨e, he⟩ := exists_equiv_empty w u
  rw [← jetSeries_equiv hT e]
  exact congrArg _ (funext he)

private theorem exists_equiv_singleton (w : Fin l → Field) (j : Fin l) (u : Field) : ∃ e : Fin (({j}ᶜ : Finset (Fin l)).card + 1) ≃ Fin l, ∀ i, subfamilySnoc w {j}ᶜ u i = Function.update w j u (e i) := by
  let f : Fin (({j}ᶜ : Finset (Fin l)).card + 1) → Fin l := Fin.snoc (α := fun _ => Fin l) (fun k => ({j}ᶜ : Finset (Fin l)).orderEmbOfFin rfl k) j
  have hne (k : Fin ({j}ᶜ : Finset (Fin l)).card) : ({j}ᶜ : Finset (Fin l)).orderEmbOfFin rfl k ≠ j := by
    have h := Finset.orderEmbOfFin_mem ({j}ᶜ : Finset (Fin l)) rfl k
    exact fun e => Finset.mem_compl.1 h (Finset.mem_singleton.2 e)
  have hf : Function.Injective f := by
    intro i i'
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun i' => ?_) i'
    · exact fun _ => rfl
    · intro h
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (hne _)
    · intro h
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h (hne _)
    · intro h
      simp only [f, Fin.snoc_castSucc] at h
      rw [(({j}ᶜ : Finset (Fin l)).orderEmbOfFin rfl).injective h]
  have hl : 0 < l := j.pos
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [Finset.card_compl]; omega⟩), fun i => ?_⟩
  change _ = Function.update w j u (f i)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [f, Fin.snoc_last, subfamilySnoc, Function.update_self]
  · simp only [f, Fin.snoc_castSucc, subfamilySnoc, Function.update_of_ne (hne i)]

theorem jetSeries_singleton {T : SourceJet} {h : Field} (hT : IsSymmAt T l h) (w : Fin l → Field) (j : Fin l) (u : Field) : jetSeries T h (subfamilySnoc w {j}ᶜ u) = jetSeries T h (Function.update w j u) := by
  obtain ⟨e, he⟩ := exists_equiv_singleton w j u
  rw [← jetSeries_equiv hT e]
  exact congrArg _ (funext he)

/-- The family with one direction and one more. -/
theorem jetSeries_pair {T : SourceJet} {h : Field} (hT : IsSymmAt T 2 h) (w : Fin l → Field) (j : Fin l) (u : Field) : jetSeries T h (subfamilySnoc w {j} u) = jetSeries T h (snoc (fun _ : Fin 1 => w j) u) := by
  have hc : ({j} : Finset (Fin l)).card + 1 = 1 + 1 := by rw [Finset.card_singleton]
  rw [← jetSeries_equiv hT (finCongr hc)]
  refine congrArg _ (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h1 : finCongr hc (Fin.last _) = Fin.last 1 := Fin.ext (by simp)
    rw [h1, snoc_last]
    simp only [subfamilySnoc, Fin.snoc_last]
  · have h1 : finCongr hc i.castSucc = (0 : Fin 1).castSucc := Fin.ext (by have := i.2; simp at this ⊢)
    have h2 : ({j} : Finset (Fin l)).orderEmbOfFin rfl i = j := Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl i)
    rw [h1, snoc_castSucc]
    simp only [subfamilySnoc, Fin.snoc_castSucc, h2]

/-- The family without other directions. -/
theorem subfamilySnoc_empty (w : Fin l → Field) (y : Site) : subfamilySnoc w ∅ (Pi.single y 1) = deltas fun _ => y := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [subfamilySnoc, Fin.snoc_last, deltas]
  · exact absurd i.2 (by simp)

end Phi44Eps.Proofs.Transfer
