module

public import Phi44.Statements.Foundations.Fnd.GPPS.Ising
import Mathlib.Algebra.BigOperators.Sym

/-! # The external edge fibers and the internal complete blocks -/

open Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ}

/-- The vertex restriction imposed by the finite volume and the ghost flag. -/
@[expose] public def InVolume (U : Finset V) (ghost : Bool) (x : Option V) : Prop :=
  x.elim (ghost = true) (· ∈ U)

/-- A current on the loopless graph of the chosen volume. -/
@[expose] public def Supported (U : Finset V) (ghost : Bool) (n : Current (Option V)) : Prop :=
  ∀ e ∈ n.support, ¬ e.IsDiag ∧ ∀ x ∈ e, InVolume U ghost x

public theorem bondWeight_zero_of_bad_edge {X : Type} (K : Edge X → ℝ≥0)
    (n : Current X) {e : Edge X} (he : e ∈ n.support)
    (hb : e.IsDiag ∨ K e = 0) : bondWeight K n = 0 := by
  classical
  unfold bondWeight Finsupp.prod
  apply Finset.prod_eq_zero he
  rcases hb with hd | hz
  · simp [hd]
  · have hn := Finsupp.mem_support_iff.mp he
    simp [hz, zero_pow hn]

public theorem bondWeight_zero_of_unsupported (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (n : Current (Option V))
    (h : ¬ Supported U ghost n) : bondWeight (cutCoupling K U ghost) n = 0 := by
  classical
  obtain ⟨e, he, hb⟩ : ∃ e ∈ n.support, ¬ (¬ e.IsDiag ∧ ∀ x ∈ e, InVolume U ghost x) := by
    unfold Supported at h
    push Not at h
    obtain ⟨e, he, h⟩ := h
    exact ⟨e, he, fun H => by obtain ⟨x, hx, hn⟩ := h H.1; exact hn (H.2 x hx)⟩
  apply bondWeight_zero_of_bad_edge _ n he
  by_cases hd : e.IsDiag
  · exact Or.inl hd
  · right
    have hu : ¬ ∀ x ∈ e, InVolume U ghost x := fun h => hb ⟨hd, h⟩
    exact ite_eq_right hu

public theorem mapped_inVolume {U : Finset V} {ghost : Bool}
    {f : Edge (Option (V × Fin N))}
    (h : ∀ x ∈ f, InVolume (microVolume U N) ghost x) :
    ∀ x ∈ f.map blockSite, InVolume U ghost x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
  have hh := h y hy
  cases y with
  | none => exact hh
  | some z => simpa [InVolume, blockSite, microVolume] using hh

public theorem projection_supported {U : Finset V} {ghost : Bool}
    {m : Current (Option (V × Fin N))} {n : Current (Option V)}
    (hm : Supported (microVolume U N) ghost m) (hp : ProjectsTo m n) :
    Supported U ghost n := by
  classical
  intro e he
  have hn := Finsupp.mem_support_iff.mp he
  rw [hp e, Finsupp.sum] at hn
  obtain ⟨f, hf, hnz⟩ : ∃ f ∈ m.support,
      (if ¬ e.IsDiag ∧ f.map blockSite = e then m f else 0) ≠ 0 := by
    by_contra! h
    exact hn (Finset.sum_eq_zero h)
  split at hnz
  next h => exact ⟨h.1, h.2 ▸ mapped_inVolume (hm f hf).2⟩
  next => exact (hnz rfl).elim

/-- The microscopic edges lying over a single macroscopic bond. -/
public abbrev Fiber (N : ℕ) (e : Edge (Option V)) :=
  {f : Edge (Option (V × Fin N)) // f.map blockSite = e}

/-- Ordinary endpoints receive a microscopic index. The ghost is a singleton. -/
@[expose] public def VertexIndex (N : ℕ) : Option V → Type
  | none => PUnit
  | some _ => Fin N

@[expose] public def atIndex (x : Option V) : VertexIndex N x → Option (V × Fin N) :=
  match x with
  | none => fun _ => none
  | some v => fun i => some (v, i)

@[simp] public theorem blockSite_atIndex (x : Option V) (i : VertexIndex N x) :
    blockSite (atIndex x i) = x := by cases x <;> rfl

private theorem index_injective (x : Option V) :
    Function.Injective (atIndex (N := N) x) := by
  cases x with
  | none => intro i j _; cases i; cases j; rfl
  | some _ => intro i j h; exact (Prod.mk.inj (Option.some.inj h)).2

private theorem index_surjective {x : Option V} {y : Option (V × Fin N)}
    (hy : blockSite y = x) : ∃ i : VertexIndex N x, atIndex x i = y := by
  subst x
  cases y with
  | none => exact ⟨PUnit.unit, rfl⟩
  | some z => exact ⟨z.2, rfl⟩

public theorem fiber_nondiag {e : Edge (Option V)} (he : ¬ e.IsDiag) (f : Fiber N e) :
    ¬ f.val.IsDiag := fun hd => he (f.property ▸ hd.map)

private theorem fiberAt_unique {e : Edge (Option V)} (he : ¬ e.IsDiag)
    (f : Fiber N e) (x : e) :
    ∃! i : VertexIndex N x.val, atIndex x.val i ∈ f.val := by
  have hx : x.val ∈ f.val.map blockSite := by rw [f.property]; exact x.property
  obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.mp hx
  obtain ⟨i, hi⟩ := index_surjective hxy
  have hi' : atIndex x.val i ∈ f.val := hi.symm ▸ hy
  refine ⟨i, hi', fun j hj => index_injective x.val ?_⟩
  by_contra hn
  have hf := (Sym2.mem_and_mem_iff hn).mp ⟨hj, hi'⟩
  apply he
  rw [← f.property, hf, Sym2.map_mk, blockSite_atIndex, blockSite_atIndex]
  exact Sym2.diag_isDiag _

/-- Each exterior lift is precisely a choice of one index at each ordinary
endpoint. In particular a ghost edge has only one freely chosen index. -/
public noncomputable def fiberEquiv (e : Edge (Option V)) (he : ¬ e.IsDiag) :
    Fiber N e ≃ ((x : e) → VertexIndex N x.val) := by
  classical
  let get (f : Fiber N e) (x : e) := (fiberAt_unique he f x).choose
  have hget (f : Fiber N e) (x : e) : atIndex x.val (get f x) ∈ f.val :=
    (fiberAt_unique he f x).choose_spec.1
  let put (a : (x : e) → VertexIndex N x.val) : Fiber N e :=
    ⟨Sym2.pmap (fun x hx => atIndex x (a ⟨x, hx⟩)) e (fun _ hx => hx), by
      induction e using Sym2.ind
      simp [Sym2.pmap_pair]⟩
  have hp (a : (x : e) → VertexIndex N x.val) (x : e) :
      atIndex x.val (a x) ∈ (put a).val := by
    obtain ⟨x, hx⟩ := x
    induction e using Sym2.ind
    obtain rfl | rfl := Sym2.mem_iff.mp hx
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  refine ⟨get, put, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h => he (by simp [h])
      have hne : atIndex x (get f ⟨x, Sym2.mem_mk_left x y⟩) ≠
          atIndex y (get f ⟨y, Sym2.mem_mk_right x y⟩) := by
        intro h
        exact hxy (by simpa only [blockSite_atIndex] using congrArg blockSite h)
      apply Sym2.eq_of_ne_mem hne
      · exact hp (get f) ⟨x, Sym2.mem_mk_left x y⟩
      · exact hp (get f) ⟨y, Sym2.mem_mk_right x y⟩
      · exact hget f ⟨x, Sym2.mem_mk_left x y⟩
      · exact hget f ⟨y, Sym2.mem_mk_right x y⟩
  · intro a
    funext x
    exact ((fiberAt_unique he (put a) x).choose_spec.2 (a x) (hp a x)).symm

public theorem fiberEquiv_mem {e : Edge (Option V)} (he : ¬ e.IsDiag)
    (f : Fiber N e) (x : e) (i : VertexIndex N x.val) :
    atIndex x.val i ∈ f.val ↔ fiberEquiv e he f x = i := by
  constructor
  · intro hi
    exact ((fiberAt_unique he f x).choose_spec.2 i hi).symm
  · rintro rfl
    exact (fiberAt_unique he f x).choose_spec.1

public theorem fiberFinite (e : Edge (Option V)) (he : ¬ e.IsDiag) :
    Finite (Fiber N e) := by
  classical
  let : Fintype e := Fintype.ofEquiv e.toFinset
    (Equiv.subtypeEquivRight fun _ => Sym2.mem_toFinset)
  let : ∀ x : e, Finite (VertexIndex N x.val) := fun x => by
    rcases x with ⟨_ | _, _⟩ <;> unfold VertexIndex <;> infer_instance
  exact Finite.of_equiv _ (fiberEquiv e he).symm

end Phi44.Proofs.GPPS.Lifts
