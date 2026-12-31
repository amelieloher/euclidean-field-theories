module

public import YMFlow.M3.Proofs.VacuumGraphs.Pair
public import YMFlow.Paper.Defs.AppBGraph
public import Mathlib.Logic.Equiv.Fin.Basic
public import YMFlow.Lib.Graphs.XQ1

/-!
# The contraction of a vacuum graph with one or two vertices (B:41-43)

For a vertex function `vx κ d` (the derivative of order `d` of the function of kind `κ` at the labels of its slots) and
a symmetric line `C`, the contraction of `Γ` summed over the pairings (lines) of its slots is a Gaussian moment in the
sense of Wick's rule: with one vertex, `mom1 κ m`; with two vertices, the connected pairings (some line joins the
two vertices) give `mom2 - mom1 · mom1`.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow

variable {ι : Type} [Fintype ι] (vx : VKind → (d : ℕ) → (Fin d → ι) → ℝ) (C : ι → ι → ℝ)

/-- The contraction of a vacuum graph (B:41), for the vertex function `vx` and the line `C`. -/
def absContr {n m : ℕ} (Γ : VacGraph n m) : ℝ :=
  ∑ ℓ : Fin m → ι, (∏ v : Fin n, vx (Γ.kind v) (Γ.deg v) fun r => ℓ (Γ.slots v r)) *
    ∏ s : Fin m, if s < Γ.pair s then C (ℓ s) (ℓ (Γ.pair s)) else 1

/-- The moment of one vertex: `Σ_is vx κ d is · pairSum C is`. -/
def mom1 (κ : VKind) (d : ℕ) : ℝ := ∑ is : Fin d → ι, vx κ d is * pairSum C is

/-- The moment of two vertices: `Σ_{is,js} vx κ d is · vx κ' d' js · pairSum C (is ++ js)`. -/
def mom2 (κ : VKind) (d : ℕ) (κ' : VKind) (d' : ℕ) : ℝ :=
  ∑ is : Fin d → ι, ∑ js : Fin d' → ι, vx κ d is * vx κ' d' js * pairSum C (Fin.append is js)

theorem slots_injective {n m : ℕ} (Γ : VacGraph n m) (v : Fin n) : Function.Injective (Γ.slots v) :=
  ((univ.filter fun s => Γ.vert s = v).orderEmbOfFin rfl).injective

theorem exists_slots {n m : ℕ} (Γ : VacGraph n m) {v : Fin n} {s : Fin m} (h : Γ.vert s = v) :
    ∃ r, Γ.slots v r = s := by
  have hr := Finset.range_orderEmbOfFin (univ.filter fun s => Γ.vert s = v) rfl
  have : s ∈ Set.range ((univ.filter fun s => Γ.vert s = v).orderEmbOfFin rfl) := by
    rw [hr]; simp [h]
  exact this

/-- Reindexing the labels of the slots by a bijection. -/
theorem sum_labels_equiv {m d : ℕ} (e : Fin d ≃ Fin m) (F : (Fin d → ι) → (Fin m → ι) → ℝ) :
    ∑ ℓ : Fin m → ι, F (ℓ ∘ e) ℓ = ∑ y : Fin d → ι, F y (y ∘ e.symm) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ fun ℓ => ?_
  have h1 : (Equiv.arrowCongr e.symm (Equiv.refl ι)) ℓ = ℓ ∘ e := by
    funext r; simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 1
  funext s; simp

/-- The vertex part of the contraction, which does not depend on the lines. -/
def vpart {n m : ℕ} (kind : Fin n → VKind) (vert : Fin m → Fin n) (ℓ : Fin m → ι) : ℝ :=
  ∏ v : Fin n, vx (kind v) (VacGraph.deg ((kind, vert, id) : VacGraph n m) v)
    fun r => ℓ (VacGraph.slots ((kind, vert, id) : VacGraph n m) v r)

/-- Summing the contraction over the lines with a constraint `P`. -/
theorem sum_pair_absContr {n m : ℕ} (kind : Fin n → VKind) (vert : Fin m → Fin n)
    (P : (Fin m → Fin m) → Prop) [DecidablePred P] :
    (∑ pair : Fin m → Fin m, if P pair then absContr vx C ((kind, vert, pair) : VacGraph n m) else 0) =
      ∑ ℓ : Fin m → ι, vpart vx kind vert ℓ *
        ∑ pair : Fin m → Fin m, if P pair then linesProd C pair ℓ else 0 := by
  have h : ∀ pair, absContr vx C ((kind, vert, pair) : VacGraph n m) =
      ∑ ℓ : Fin m → ι, vpart vx kind vert ℓ * linesProd C pair ℓ := fun _ => rfl
  have h2 : ∀ pair, (if P pair then ∑ ℓ : Fin m → ι, vpart vx kind vert ℓ * linesProd C pair ℓ else 0) =
      ∑ ℓ : Fin m → ι, if P pair then vpart vx kind vert ℓ * linesProd C pair ℓ else 0 := fun pair => by
    split_ifs <;> simp
  simp only [h, h2]
  rw [sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun pair _ => ?_
  split_ifs <;> simp

/-- **One vertex.** -/
theorem sum_pair_one (hC : ∀ i j, C i j = C j i) {m : ℕ} (kind : Fin 1 → VKind) (vert : Fin m → Fin 1) :
    (∑ pair : Fin m → Fin m, if IsPair pair then absContr vx C ((kind, vert, pair) : VacGraph 1 m) else 0) =
      mom1 vx C (kind 0) m := by
  set Γ0 : VacGraph 1 m := (kind, vert, id) with hΓ0
  have hd : Γ0.deg 0 = m := by
    simp only [VacGraph.deg, VacGraph.vert, Γ0]
    rw [show (univ.filter fun s : Fin m => vert s = 0) = univ from
      filter_true_of_mem fun s _ => Subsingleton.elim _ _, card_univ, Fintype.card_fin]
  have hbij : Function.Bijective (Γ0.slots 0) :=
    ⟨slots_injective Γ0 0, fun _ => exists_slots Γ0 (Subsingleton.elim _ _)⟩
  set e := Equiv.ofBijective _ hbij
  rw [sum_pair_absContr]
  have hv : ∀ ℓ : Fin m → ι, vpart vx kind vert ℓ = vx (kind 0) (Γ0.deg 0) (ℓ ∘ e) := by
    intro ℓ; rw [vpart, Fin.prod_univ_one]; rfl
  simp only [hv]
  rw [sum_labels_equiv e (fun y ℓ => vx (kind 0) (Γ0.deg 0) y *
    ∑ pair : Fin m → Fin m, if IsPair pair then linesProd C pair ℓ else 0)]
  have hp : ∀ y : Fin (Γ0.deg 0) → ι,
      (∑ pair : Fin m → Fin m, if IsPair pair then linesProd C pair (y ∘ e.symm) else 0) = pairSum C y :=
    fun y => pairSum_relabel hC e.symm y
  simp only [hp]
  have hfin : ∀ d, d = m → (∑ x : Fin d → ι, vx (kind 0) d x * pairSum C x) = mom1 vx C (kind 0) m := by
    rintro d rfl; rfl
  exact hfin _ hd

theorem fin2_eq_iff (a b : Fin 2) : a = b ↔ (b = 0 ↔ a = 0) := by
  fin_cases a <;> fin_cases b <;> simp

/-- The two slot blocks of a graph with two vertices give a bijection `Fin (d₀ + d₁) ≃ Fin m`. -/
theorem bij_two {m : ℕ} (Γ : VacGraph 2 m) :
    Function.Bijective (Fin.append (Γ.slots 0) (Γ.slots 1)) ∧ Γ.deg 0 + Γ.deg 1 = m := by
  have hcard : Γ.deg 0 + Γ.deg 1 = m := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun s => Γ.vert s = 0
    have h1 : (univ.filter fun s : Fin m => ¬ Γ.vert s = 0) = univ.filter fun s => Γ.vert s = 1 := by
      ext s; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hs; exact (fin2_eq_iff _ _).2 (by simp [hs])
      · intro hs; rw [hs]; decide
    rw [h1, card_univ, Fintype.card_fin] at h
    exact h
  have hinj : Function.Injective (Fin.append (Γ.slots 0) (Γ.slots 1)) := by
    refine Fin.append_injective_iff.2 ⟨slots_injective Γ 0, slots_injective Γ 1, fun i j h => ?_⟩
    have h0 := YMFlow.Lib.Graphs.vert_slots Γ 0 i
    rw [h, YMFlow.Lib.Graphs.vert_slots] at h0
    exact absurd h0 (by decide)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hcard]⟩, hcard⟩

theorem vert_append_zero {m : ℕ} (Γ : VacGraph 2 m) (t : Fin (Γ.deg 0 + Γ.deg 1)) :
    Γ.vert (Fin.append (Γ.slots 0) (Γ.slots 1) t) = 0 ↔ (t : ℕ) < Γ.deg 0 := by
  refine Fin.addCases (fun r => ?_) (fun r => ?_) t
  · simp [Fin.append_left, YMFlow.Lib.Graphs.vert_slots]
  · simp only [Fin.append_right, YMFlow.Lib.Graphs.vert_slots, Fin.val_natAdd]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega

/-- **Two vertices**: the connected pairings give `mom2 - mom1 · mom1`. -/
theorem sum_pair_two (hC : ∀ i j, C i j = C j i) {m : ℕ} (kind : Fin 2 → VKind) (vert : Fin m → Fin 2) :
    (∑ pair : Fin m → Fin m, if IsPair pair ∧ (∃ s, vert s ≠ vert (pair s)) then
        absContr vx C ((kind, vert, pair) : VacGraph 2 m) else 0) =
      mom2 vx C (kind 0) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0) (kind 1)
          (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1) -
        mom1 vx C (kind 0) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 0) *
          mom1 vx C (kind 1) (VacGraph.deg ((kind, vert, id) : VacGraph 2 m) 1) := by
  set Γ0 : VacGraph 2 m := (kind, vert, id) with hΓ0
  obtain ⟨hbij, -⟩ := bij_two Γ0
  set e := Equiv.ofBijective _ hbij
  have he : ∀ t, (e t : Fin m) = Fin.append (Γ0.slots 0) (Γ0.slots 1) t := fun _ => rfl
  have hv0 : ∀ t, vert (e t) = 0 ↔ (t : ℕ) < Γ0.deg 0 := fun t => by rw [he]; exact vert_append_zero Γ0 t
  rw [sum_pair_absContr]
  -- the vertex part through `e`
  have hvp : ∀ ℓ : Fin m → ι, vpart vx kind vert ℓ =
      vx (kind 0) (Γ0.deg 0) (fun r => (ℓ ∘ e) (Fin.castAdd (Γ0.deg 1) r)) * vx (kind 1) (Γ0.deg 1) (fun r => (ℓ ∘ e) (Fin.natAdd (Γ0.deg 0) r)) := by
    intro ℓ
    rw [vpart, Fin.prod_univ_two]
    simp only [Function.comp_apply, he, Fin.append_left, Fin.append_right]
    rfl
  -- the lines: all pairings minus those which preserve the vertices
  have hsplit : ∀ ℓ : Fin m → ι,
      (∑ pair : Fin m → Fin m, if IsPair pair ∧ (∃ s, vert s ≠ vert (pair s)) then linesProd C pair ℓ else 0) =
        pairSum C ℓ - ∑ pair : Fin m → Fin m,
          if IsPair pair ∧ ∀ t, ((e.symm (pair (e t)) : ℕ) < Γ0.deg 0 ↔ (t : ℕ) < Γ0.deg 0) then linesProd C pair ℓ else 0 := by
    intro ℓ
    have hiff : ∀ pair : Fin m → Fin m, (¬ ∃ s, vert s ≠ vert (pair s)) ↔
        ∀ t, ((e.symm (pair (e t)) : ℕ) < Γ0.deg 0 ↔ (t : ℕ) < Γ0.deg 0) := by
      intro pair
      push Not
      rw [← e.forall_congr_right]
      refine forall_congr' fun t => ?_
      rw [← hv0, ← hv0, Equiv.apply_symm_apply]
      exact fin2_eq_iff _ _
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, pairSum]
    refine sum_congr rfl fun pair _ => ?_
    by_cases hp : IsPair pair
    · by_cases hc : ∃ s, vert s ≠ vert (pair s)
      · rw [if_pos ⟨hp, hc⟩, if_neg (fun h => ((hiff pair).2 h.2) hc), if_pos hp, add_zero]
      · rw [if_neg (fun h => hc h.2), if_pos ⟨hp, (hiff pair).1 hc⟩, if_pos hp, zero_add]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1), if_neg hp, add_zero]
  simp only [hvp, hsplit]
  rw [sum_labels_equiv e (fun y ℓ => vx (kind 0) (Γ0.deg 0) (fun r => y (Fin.castAdd (Γ0.deg 1) r)) *
    vx (kind 1) (Γ0.deg 1) (fun r => y (Fin.natAdd (Γ0.deg 0) r)) * (pairSum C ℓ - ∑ pair : Fin m → Fin m,
      if IsPair pair ∧ ∀ t, ((e.symm (pair (e t)) : ℕ) < Γ0.deg 0 ↔ (t : ℕ) < Γ0.deg 0) then linesProd C pair ℓ else 0))]
  have hrel : ∀ y : Fin (Γ0.deg 0 + Γ0.deg 1) → ι, (∑ pair : Fin m → Fin m,
      if IsPair pair ∧ ∀ t, ((e.symm (pair (e t)) : ℕ) < Γ0.deg 0 ↔ (t : ℕ) < Γ0.deg 0) then
        linesProd C pair (y ∘ e.symm) else 0) =
      pairSum C (fun i => y (Fin.castAdd (Γ0.deg 1) i)) * pairSum C (fun j => y (Fin.natAdd (Γ0.deg 0) j)) := by
    intro y
    rw [← sum_pair_blocks]
    have := sum_pair_relabel hC e.symm y (fun q => ∀ t, ((q t : ℕ) < Γ0.deg 0 ↔ (t : ℕ) < Γ0.deg 0))
    exact this
  simp only [hrel, pairSum_relabel hC e.symm]
  rw [← (Fin.appendEquiv (Γ0.deg 0) (Γ0.deg 1)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, mul_sub, sum_sub_distrib]
  rw [mom2, mom1, mom1, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun is _ => sum_congr rfl fun js _ => ?_
  ring

end YMFlow.M3.Proofs.VacuumGraphs
