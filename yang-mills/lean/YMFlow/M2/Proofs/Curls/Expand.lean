module

public import YMFlow.M2.Proofs.Curls.Multi
public import YMFlow.Defs.Symbol
public import YMFlow.Lib.OneStep.OneStep05

/-!
# l.curls: the boundary at a link is the adjoint of the curl

The cube of a plaquette `(x,i,j)` is `(x,{i,j})`, that of a link `(x,a)` is `(x,{a})`. With the incidence
`sig p e`, the coefficient of `A(e)` in `(curl A)(p)`, `bd h (x,{a}) = Σ_p sig p e · h(x_p,{i_p,j_p})`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- The cube of a plaquette. -/
def pc (p : Plaq ℤ) : Cell := (p.1, {p.2.1.1, p.2.1.2})

/-- The cube of a link. -/
def lc (e : Link ℤ) : Cell := (e.1, {e.2})

/-- The coefficient of `A(e)` in `(curl A)(p)`. -/
def sig (p : Plaq ℤ) (e : Link ℤ) : ℝ :=
  (if (p.1, p.2.1.1) = e then 1 else 0) + (if (p.1 + unit p.2.1.1, p.2.1.2) = e then 1 else 0) -
    (if (p.1 + unit p.2.1.2, p.2.1.1) = e then 1 else 0) - (if (p.1, p.2.1.2) = e then 1 else 0)

theorem pc_injective : Function.Injective pc := by
  intro p p' h
  simp only [pc, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hp := p.2.2
  have hp' := p'.2.2
  have a1 : p.2.1.1 ∈ ({p'.2.1.1, p'.2.1.2} : Finset Dir) := h2 ▸ by simp
  have a2 : p.2.1.2 ∈ ({p'.2.1.1, p'.2.1.2} : Finset Dir) := h2 ▸ by simp
  have a3 : p'.2.1.1 ∈ ({p.2.1.1, p.2.1.2} : Finset Dir) := h2.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
  have e1 : p.2.1.1 = p'.2.1.1 := by
    rcases a1 with h | h
    · exact h
    · rcases a3 with h' | h'
      · exact h'.symm
      · rw [Fin.lt_def] at hp hp'; rw [Fin.ext_iff] at h h'; omega
  have e2 : p.2.1.2 = p'.2.1.2 := by
    rcases a2 with h | h
    · rw [Fin.lt_def] at hp hp'; rw [Fin.ext_iff] at h e1; omega
    · exact h
  exact Prod.ext h1 (Subtype.ext (Prod.ext e1 e2))

/-- A sum over the plaquettes with a given boundary link, as a sum over pairs of directions. -/
theorem sum_lk (P : Finset (Plaq ℤ)) (e : Link ℤ) (lk : Plaq ℤ → Link ℤ) (φ : Lib.OneStep.PI → Plaq ℤ)
    (cond : Lib.OneStep.PI → Prop) [DecidablePred cond] (hφ : ∀ p, lk p = e ↔ ∃ q, cond q ∧ φ q = p)
    (hinj : Function.Injective φ) (hP : ∀ p, lk p = e → p ∈ P) (f : Plaq ℤ → ℝ) :
    ∑ p ∈ P, (if lk p = e then f p else 0) = ∑ q : Lib.OneStep.PI, (if cond q then f (φ q) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have : P.filter (fun p => lk p = e) = (Finset.univ.filter cond).image φ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h; exact (hφ p).1 h.2
    · intro h; exact ⟨hP p ((hφ p).2 h), (hφ p).2 h⟩
  rw [this, Finset.sum_image fun a _ b _ h => hinj h]

theorem sum_PQ (G : Dir → Dir → ℝ) :
    ∑ q : Lib.OneStep.PI, G q.1.1 q.1.2 = ∑ i : Dir, ∑ j : Dir, if i < j then G i j else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then G i j else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun ij : Dir × Dir => ij.1 < ij.2)
    (fun ij => by simp) (fun ij => G ij.1 ij.2)).symm

theorem sum_PQ_fst (a : Dir) (A : Dir → Dir → ℝ) :
    ∑ i : Dir, ∑ j : Dir, (if i < j then (if i = a then A i j else 0) else 0) =
      ∑ j : Dir, if a < j then A a j else 0 := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem sum_PQ_snd (a : Dir) (B : Dir → Dir → ℝ) :
    ∑ i : Dir, ∑ j : Dir, (if i < j then (if j = a then B i j else 0) else 0) =
      ∑ i : Dir, if i < a then B i a else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem sgn_single (β a : Dir) : sgn β {a} = if a < β then -1 else 1 := by
  unfold sgn
  by_cases h : a < β
  · rw [if_pos h, Finset.filter_singleton, if_pos h]; simp
  · rw [if_neg h, Finset.filter_singleton, if_neg h]; simp

theorem T_fst (h : Cell → ℝ) (a : Dir) (y : Dir → Dir → Pt ℤ) :
    ∑ q : Lib.OneStep.PI, (if q.1.1 = a then h (y q.1.1 q.1.2, {q.1.1, q.1.2}) else 0) =
      ∑ j : Dir, if a < j then h (y a j, {a, j}) else 0 :=
  (sum_PQ fun i j => if i = a then h (y i j, {i, j}) else 0).trans
    (sum_PQ_fst a fun i j => h (y i j, {i, j}))

theorem T_snd (h : Cell → ℝ) (a : Dir) (y : Dir → Dir → Pt ℤ) :
    ∑ q : Lib.OneStep.PI, (if q.1.2 = a then h (y q.1.1 q.1.2, {q.1.1, q.1.2}) else 0) =
      ∑ i : Dir, if i < a then h (y i a, {i, a}) else 0 :=
  (sum_PQ fun i j => if j = a then h (y i j, {i, j}) else 0).trans
    (sum_PQ_snd a fun i j => h (y i j, {i, j}))

/-- **The boundary at a link cube is the adjoint of the curl.** -/
theorem bd_lc (h : Cell → ℝ) (x : Pt ℤ) (a : Dir) (P : Finset (Plaq ℤ))
    (hP : ∀ p : Plaq ℤ, ((p.1, p.2.1.1) = (x, a) ∨ (p.1 + unit p.2.1.1, p.2.1.2) = (x, a) ∨
      (p.1 + unit p.2.1.2, p.2.1.1) = (x, a) ∨ (p.1, p.2.1.2) = (x, a)) → p ∈ P) :
    bd h (lc (x, a)) = ∑ p ∈ P, sig p (x, a) * h (pc p) := by
  simp only [sig, add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_lk P (x, a) (fun p => (p.1, p.2.1.1)) (fun q => (x, q)) (fun q => q.1.1 = a)
      (fun p => ⟨fun h => ⟨p.2, by simp_all [Prod.ext_iff]⟩, fun ⟨q, hq, hq'⟩ => by subst hq'; simp [hq]⟩)
      (fun q q' h => by simpa using h) (fun p hp => hP p (Or.inl hp)),
    sum_lk P (x, a) (fun p => (p.1 + unit p.2.1.1, p.2.1.2)) (fun q => (x - unit q.1.1, q))
      (fun q => q.1.2 = a)
      (fun p => ⟨fun h => ⟨p.2, by
          simp only [Prod.mk.injEq] at h; exact ⟨h.2, Prod.ext (by simp [← h.1]) rfl⟩⟩,
        fun ⟨q, hq, hq'⟩ => by subst hq'; simp [hq]⟩)
      (fun q q' h => (by simpa using h : _ ∧ q = q').2) (fun p hp => hP p (Or.inr (Or.inl hp))),
    sum_lk P (x, a) (fun p => (p.1 + unit p.2.1.2, p.2.1.1)) (fun q => (x - unit q.1.2, q))
      (fun q => q.1.1 = a)
      (fun p => ⟨fun h => ⟨p.2, by
          simp only [Prod.mk.injEq] at h; exact ⟨h.2, Prod.ext (by simp [← h.1]) rfl⟩⟩,
        fun ⟨q, hq, hq'⟩ => by subst hq'; simp [hq]⟩)
      (fun q q' h => (by simpa using h : _ ∧ q = q').2)
      (fun p hp => hP p (Or.inr (Or.inr (Or.inl hp)))),
    sum_lk P (x, a) (fun p => (p.1, p.2.1.2)) (fun q => (x, q)) (fun q => q.1.2 = a)
      (fun p => ⟨fun h => ⟨p.2, by simp_all [Prod.ext_iff]⟩, fun ⟨q, hq, hq'⟩ => by subst hq'; simp [hq]⟩)
      (fun q q' h => by simpa using h) (fun p hp => hP p (Or.inr (Or.inr (Or.inr hp))))]
  simp only [pc]
  rw [T_fst h a (fun _ _ => x), T_snd h a (fun i _ => x - unit i), T_fst h a (fun _ j => x - unit j),
    T_snd h a (fun _ _ => x), bd_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [bdβ_apply]
  simp only [lc, Finset.mem_singleton, sgn_single]
  by_cases hβ : β = a
  · subst hβ; simp
  · rw [if_neg hβ, Finset.pair_comm a β]
    rcases lt_or_gt_of_ne hβ with h1 | h1
    · simp [h1, not_lt.2 h1.le]
    · simp [h1, not_lt.2 h1.le]

/-- The plaquettes with the boundary link `e`. -/
def HasLink (p : Plaq ℤ) (e : Link ℤ) : Prop :=
  (p.1, p.2.1.1) = e ∨ (p.1 + unit p.2.1.1, p.2.1.2) = e ∨ (p.1 + unit p.2.1.2, p.2.1.1) = e ∨
    (p.1, p.2.1.2) = e

theorem bd_lc' (h : Cell → ℝ) (e : Link ℤ) (P : Finset (Plaq ℤ)) (hP : ∀ p, HasLink p e → p ∈ P) :
    bd h (lc e) = ∑ p ∈ P, sig p e * h (pc p) := by
  obtain ⟨x, a⟩ := e
  exact bd_lc h x a P hP

end YMFlow.M2.Proofs.Curls
