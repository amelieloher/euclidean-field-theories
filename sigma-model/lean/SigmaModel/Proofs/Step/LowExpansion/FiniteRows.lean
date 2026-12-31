module

public import SigmaModel.Defs.Step.Terms
public import SigmaModel.Proofs.Tools.Place.Place
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Finiteness of the short kernel rows for the deterministic Taylor expansion
in LowExpansionParts (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical Set

/-- Each row of a short kernel has finite support. -/
def FiniteKernelRows {A B : Type} (K : A → B → ℝ) : Prop :=
  ∀ a, {b | K a b ≠ 0}.Finite

namespace FiniteKernelRows

theorem add {A B : Type} {K L : A → B → ℝ} (hK : FiniteKernelRows K)
    (hL : FiniteKernelRows L) : FiniteKernelRows (fun a b => K a b + L a b) := by
  intro a
  apply ((hK a).union (hL a)).subset
  intro b hb
  by_contra hn
  have hk : K a b = 0 := by
    by_contra h
    exact hn (Or.inl h)
  have hl : L a b = 0 := by
    by_contra h
    exact hn (Or.inr h)
  exact hb (by simp [hk, hl])

theorem mul {A B C : Type} {K : A → B → ℝ} {L : B → C → ℝ}
    (hK : FiniteKernelRows K) (hL : FiniteKernelRows L) : FiniteKernelRows (kerMul K L) := by
  intro a
  refine ((hK a).biUnion (fun b _ => hL b)).subset ?_
  intro c hc
  have hex : ∃ b, K a b * L b c ≠ 0 := by
    by_contra! h
    exact hc ((tsum_congr h).trans tsum_zero)
  obtain ⟨b, hb⟩ := hex
  exact mem_iUnion₂.mpr ⟨b, left_ne_zero_of_mul hb, right_ne_zero_of_mul hb⟩

theorem neg {A B : Type} {K : A → B → ℝ} (hK : FiniteKernelRows K) :
    FiniteKernelRows (fun a b => -K a b) := by
  intro a
  simpa only [neg_ne_zero] using hK a

theorem sum_column {A B C : Type} {K : A → B → ℝ} {L : A → C → ℝ}
    (hK : FiniteKernelRows K) (hL : FiniteKernelRows L) :
    FiniteKernelRows (fun a => Sum.elim (K a) (L a)) := by
  intro a
  refine (((hK a).image Sum.inl).union ((hL a).image Sum.inr)).subset ?_
  rintro (b | c) hb
  · exact Or.inl ⟨b, hb, rfl⟩
  · exact Or.inr ⟨c, hb, rfl⟩

end FiniteKernelRows

/-- Bounding a doubled place confines its tagged preimages to a finite set. -/
theorem finite_place_preimage {A T : Type} [Finite T] (p : A → Lattice)
    (tag : A → T) (hinj : Function.Injective fun a => (p a, tag a))
    (c : Lattice) (r : ℝ) : {a | placeDist (p a) c ≤ r}.Finite := by
  let e : A ↪ Lattice × T := ⟨fun a => (p a, tag a), hinj⟩
  have hf := ((planeBall c (2 * r)).finite_toSet.prod (Set.toFinite (Set.univ : Set T)))
    |>.preimage_embedding e
  refine hf.subset ?_
  intro a ha
  change p a ∈ planeBall c (2 * r) ∧ tag a ∈ Set.univ
  refine ⟨(Tools.mem_plane_ball _ _ _).mpr ?_, trivial⟩
  change euclNorm (p a - c) / 2 ≤ r at ha
  linarith

/-- A kernel cut by a bound on places has finite rows if its column places have
finite labelled fibres. -/
theorem finite_cut_rows {A B T : Type} [Finite T] (K : A → B → ℝ)
    (p : A → Lattice) (q : B → Lattice) (tag : B → T)
    (hinj : Function.Injective fun b => (q b, tag b)) (s : ℝ) :
    FiniteKernelRows (fun a b => if placeDist (p a) (q b) ≤ s then K a b else 0) := by
  intro a
  refine (finite_place_preimage q tag hinj (p a) s).subset ?_
  intro b hb
  have hh : placeDist (p a) (q b) ≤ s := by
    by_contra h
    exact hb (ite_eq_right h)
  change euclNorm (p a - q b) / 2 ≤ s at hh
  change euclNorm (q b - p a) / 2 ≤ s
  rwa [← ObsTorus.euclNorm_neg, neg_sub]

end SigmaModel.LowExpansionAux
