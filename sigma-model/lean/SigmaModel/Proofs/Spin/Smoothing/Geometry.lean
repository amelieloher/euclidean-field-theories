module

public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Defs.Step.Prefix

/-!
# Patch geometry for SpinActionSmoothing

A torus score only sees anchors whose patch contains its site. All spins used
by those anchors lie within twice the patch radius (L3282).
-/

public section

namespace SigmaModel.SpinSmoothing

private theorem centred_window_mem {r : ℕ} {z : Lattice} :
    z ∈ spinWindow 0 r ↔ ∀ j, -(r : ℤ) ≤ z j ∧ z j ≤ r := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]

theorem window_card (r : ℕ) : (spinWindow 0 r).card = (2 * r + 1) ^ 2 := by
  have he : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [spinWindow, Fintype.card_piFinset, Pi.zero_apply, zero_sub, zero_add, he,
    Fin.prod_univ_two, pow_two]

private theorem window_sub {r : ℕ} {y z : Lattice}
    (hy : y ∈ spinWindow 0 r) (hz : z ∈ spinWindow 0 r) :
    y - z ∈ spinWindow 0 (2 * r) := by
  apply centred_window_mem.mpr
  intro j
  have hy' := centred_window_mem.mp hy j
  have hz' := centred_window_mem.mp hz j
  simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat]
  omega

private theorem window_norm {r : ℕ} {z : Lattice} (hz : z ∈ spinWindow 0 r) :
    euclNorm z ≤ 2 * r := by
  have h (j : Fin 2) : |(z j : ℝ)| ≤ r := by
    exact_mod_cast (abs_le.mpr (centred_window_mem.mp hz j))
  rw [euclNorm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hj (j : Fin 2) : (z j : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := sq_le_sq.mpr
    ((h j).trans_eq (abs_of_nonneg (Nat.cast_nonneg r)).symm)
  nlinarith [hj 0, hj 1]

variable {G : Type} [AddCommGroup G]

/-- Embed the lattice square into a torus whose shortest period exceeds its diameter. -/
@[expose] noncomputable def windowEmbedding (T : Periods G) (r : ℕ)
    (hT : T.Long (4 * (r : ℝ) + 1)) (a : G) : (spinWindow 0 r : Type) ↪ G where
  toFun z := a + T.proj z.1
  inj' := by
    intro x y h
    have hp : T.proj (x.1 - y.1) = 0 := by
      rw [map_sub, add_left_cancel h, sub_self]
    by_contra! hxy
    have hne : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr (fun h' => hxy (Subtype.ext h'))
    have hn := hT _ hne hp
    have hw := window_norm (window_sub x.2 y.2)
    push_cast at hw
    linarith

open Classical in
noncomputable def activeWindow (T : Periods G) (x : G) (r : ℕ) : Finset G :=
  (spinWindow 0 (2 * r)).image (fun z => x + T.proj z)

theorem activeWindow_card (T : Periods G) (x : G) (r : ℕ) :
    (activeWindow T x r).card ≤ (4 * r + 1) ^ 2 := by
  classical
  unfold activeWindow
  refine Finset.card_image_le.trans_eq ?_
  rw [window_card]
  congr 2
  omega

theorem in_activeWindow (T : Periods G) {x a : G} {r : ℕ}
    (z y : spinWindow 0 r) (hz : a + T.proj z.1 = x) :
    a + T.proj y.1 ∈ activeWindow T x r := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨y.1 - z.1, window_sub y.2 z.2, ?_⟩
  rw [← hz, map_sub]
  abel

end SigmaModel.SpinSmoothing
