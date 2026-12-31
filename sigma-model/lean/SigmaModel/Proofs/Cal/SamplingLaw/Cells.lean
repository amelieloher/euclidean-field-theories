module

public import SigmaModel.Proofs.Gap.VertexGeometry.Axis

/-!
# The mesh cells for CalSamplingLaw, P2:L4564–4567

The half-open cells of the terminal mesh partition the spin torus. Products over sites and bonds
are products over the cells; the pieces of one cell are its corner, the interiors of its two
lower sides and the interior of its face.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact GapVertexGeometry

variable {K R : ℕ}

theorem width_two (hK : 2 ≤ K) (y : Site (R / K) (R / K)) (i : Fin 2) : 2 ≤ sideLen y i :=
  hK.trans (axis_width (by omega) _).1

/-- The site at the offsets `(a, b)` from the corner of the cell `y`. -/
@[expose] def at_ (y : Site (R / K) (R / K)) (a b : ℕ) : Site R R :=
  spinSite R K y + ((a : ZMod R), (b : ZMod R))

theorem at_zero (y : Site (R / K) (R / K)) : at_ y 0 0 = spinSite R K y := by
  simp [at_]

/-- The horizontal offset of a site in its cell. -/
@[expose] def off1 (R K : ℕ) (x : Site R R) : ℕ := axisOffset K R x.1

/-- The vertical offset of a site in its cell. -/
@[expose] def off2 (R K : ℕ) (x : Site R R) : ℕ := axisOffset K R x.2

theorem at_decomp [NeZero R] [NeZero (R / K)] (hK : 0 < K) (x : Site R R) :
    off1 R K x < sideLen (owner R K x) 0 ∧ off2 R K x < sideLen (owner R K x) 1 ∧
      at_ (owner R K x) (off1 R K x) (off2 R K x) = x := by
  have h1 := axis_slot hK x.1
  have h2 := axis_slot hK x.2
  exact ⟨h1.1, h2.1, Prod.ext h1.2.symm h2.2.symm⟩

theorem decomp_at [NeZero (R / K)] (hK : 0 < K) (y : Site (R / K) (R / K)) {a b : ℕ}
    (ha : a < sideLen y 0) (hb : b < sideLen y 1) :
    owner R K (at_ y a b) = y ∧ off1 R K (at_ y a b) = a ∧ off2 R K (at_ y a b) = b := by
  have h1 := axis_owner_slot (R := R) hK y.1 (i := a) ha
  have h2 := axis_owner_slot (R := R) hK y.2 (i := b) hb
  exact ⟨Prod.ext h1.1 h2.1, h1.2, h2.2⟩

/-- The half-open cells are a partition of the torus. -/
noncomputable def cellEquiv [NeZero R] [NeZero (R / K)] (hK : 0 < K) :
    (Σ y : Site (R / K) (R / K), Fin (sideLen y 0) × Fin (sideLen y 1)) ≃ Site R R :=
  Equiv.ofBijective (fun c => at_ c.1 c.2.1.val c.2.2.val) (by
    constructor
    · rintro ⟨y, i, j⟩ ⟨y', i', j'⟩ h
      change at_ y i.val j.val = at_ y' i'.val j'.val at h
      have d := decomp_at hK y i.isLt j.isLt
      have d' := decomp_at hK y' i'.isLt j'.isLt
      have hy : y = y' := by rw [← d.1, ← d'.1, h]
      subst hy
      have hi : i = i' := Fin.ext (by rw [← d.2.1, ← d'.2.1, h])
      have hj : j = j' := Fin.ext (by rw [← d.2.2, ← d'.2.2, h])
      rw [hi, hj]
    · intro x
      have h := at_decomp hK x
      exact ⟨⟨owner R K x, ⟨_, h.1⟩, ⟨_, h.2.1⟩⟩, h.2.2⟩)

theorem prod_sites [NeZero R] [NeZero (R / K)] (hK : 0 < K) {M : Type*} [CommMonoid M]
    (f : Site R R → M) :
    ∏ x, f x = ∏ y : Site (R / K) (R / K), ∏ i ∈ Finset.range (sideLen y 0),
      ∏ j ∈ Finset.range (sideLen y 1), f (at_ y i j) := by
  rw [← Equiv.prod_comp (cellEquiv (R := R) (K := K) hK) f, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [Fintype.prod_prod_type, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  rfl

/-- A closed rectangle splits into its corner, two open lower sides and its interior. -/
theorem prod_cell {M : Type*} [CommMonoid M] (F : ℕ → ℕ → M) {w h : ℕ} (hw : 0 < w)
    (hh : 0 < h) :
    ∏ i ∈ Finset.range w, ∏ j ∈ Finset.range h, F i j =
      F 0 0 * (∏ i ∈ Finset.Ico 1 w, F i 0) * (∏ j ∈ Finset.Ico 1 h, F 0 j) *
        ∏ i ∈ Finset.Ico 1 w, ∏ j ∈ Finset.Ico 1 h, F i j := by
  have split : ∀ (g : ℕ → M) {m : ℕ}, 0 < m →
      ∏ i ∈ Finset.range m, g i = g 0 * ∏ i ∈ Finset.Ico 1 m, g i := by
    intro g m hm
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hm]
  rw [split _ hw, split _ hh]
  have e : ∏ i ∈ Finset.Ico 1 w, ∏ j ∈ Finset.range h, F i j =
      (∏ i ∈ Finset.Ico 1 w, F i 0) *
        ∏ i ∈ Finset.Ico 1 w, ∏ j ∈ Finset.Ico 1 h, F i j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => split _ hh
  rw [e]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The horizontal bonds of the sides and the interior, and the vertical ones, give all bonds of
the half-open cell. -/
theorem prod_cell_bonds {M : Type*} [CommMonoid M] (H V : ℕ → ℕ → M) {w h : ℕ} (hw : 0 < w)
    (hh : 0 < h) :
    ∏ i ∈ Finset.range w, ∏ j ∈ Finset.range h, H i j * V i j =
      (∏ i ∈ Finset.range w, H i 0) * (∏ j ∈ Finset.range h, V 0 j) *
        ((∏ i ∈ Finset.range w, ∏ j ∈ Finset.Ico 1 h, H i j) *
          ∏ i ∈ Finset.Ico 1 w, ∏ j ∈ Finset.range h, V i j) := by
  have split : ∀ (g : ℕ → M) {m : ℕ}, 0 < m →
      ∏ i ∈ Finset.range m, g i = g 0 * ∏ i ∈ Finset.Ico 1 m, g i := by
    intro g m hm
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hm]
  have eH : ∏ i ∈ Finset.range w, ∏ j ∈ Finset.range h, H i j =
      (∏ i ∈ Finset.range w, H i 0) *
        ∏ i ∈ Finset.range w, ∏ j ∈ Finset.Ico 1 h, H i j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => split _ hh
  have eV : ∏ i ∈ Finset.range w, ∏ j ∈ Finset.range h, V i j =
      (∏ j ∈ Finset.range h, V 0 j) *
        ∏ i ∈ Finset.Ico 1 w, ∏ j ∈ Finset.range h, V i j := split _ hw
  simp_rw [Finset.prod_mul_distrib]
  rw [eH, eV]
  exact mul_mul_mul_comm _ _ _ _

end SigmaModel.CalSamplingLaw
