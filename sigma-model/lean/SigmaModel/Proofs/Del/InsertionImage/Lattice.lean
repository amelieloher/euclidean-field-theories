module

public import SigmaModel.Defs.Del.Insertion

/-!
# Lattice geometry around a face for DelInsertionImage (P2:L3992–3995)

Sites close to the face `p` have integer coordinates in a box. The box lies in the test
square, and a bound for the chords of the bonds inside it bounds its oscillation.
-/

public section

namespace SigmaModel.DelInsertionImage

open Compact Del

variable {R : ℕ}

/-- The sites within `N` of the face `p` in both coordinates. -/
@[expose] def InBox (p : Site R R) (N : ℤ) (x : Site R R) : Prop :=
  ∃ i j : ℤ, |i| ≤ N ∧ |j| ≤ N ∧ x = p + ((i : ZMod R), (j : ZMod R))

theorem valMinAbs_intCast [NeZero R] {i : ℤ} {N : ℤ} (hi : |i| ≤ N) (hN : 2 * N < R) :
    (i : ZMod R).valMinAbs = i := by
  rw [ZMod.valMinAbs_spec]
  have h := abs_le.mp hi
  exact ⟨rfl, Set.mem_Ioc.mpr ⟨by omega, by omega⟩⟩

theorem faceOffset_box [NeZero R] (p : Site R R) {i j N : ℤ} (hi : |i| ≤ N) (hj : |j| ≤ N)
    (hN : 2 * N < R) :
    faceOffset p (p + ((i : ZMod R), (j : ZMod R))) = faceSite (i, j) := by
  simp only [faceOffset, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    valMinAbs_intCast hi hN, valMinAbs_intCast hj hN]

theorem faceOffset_coord_ne_zero (p x : Site R R) (k : Fin 2) : faceOffset p x k ≠ 0 := by
  have h (a : ℤ) : (a : ℝ) + 1 / 2 ≠ 0 := by
    intro h
    have h' : ((2 * a + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have : 2 * a + 1 = 0 := by exact_mod_cast h'
    omega
  fin_cases k <;> simp only [faceOffset, faceSite, PiLp.toLp_apply] <;> exact h _

theorem faceOffset_ne_zero (p x : Site R R) : faceOffset p x ≠ 0 := by
  intro h
  exact faceOffset_coord_ne_zero p x 0 (by rw [h]; rfl)

theorem InBox.mono {p x : Site R R} {N M : ℤ} (h : InBox p N x) (hNM : N ≤ M) :
    InBox p M x := by
  obtain ⟨i, j, hi, hj, hx⟩ := h
  exact ⟨i, j, hi.trans hNM, hj.trans hNM, hx⟩

theorem InBox.add_step {p x : Site R R} {N : ℤ} (h : InBox p N x) (k : Fin 2) :
    InBox p (N + 1) (x + step R R k) := by
  obtain ⟨i, j, hi, hj, hx⟩ := h
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  fin_cases k
  · refine ⟨i + 1, j, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hx, step, add_assoc]
  · refine ⟨i, j + 1, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hx, step, add_assoc]

theorem InBox.sub_step {p x : Site R R} {N : ℤ} (h : InBox p N x) (k : Fin 2) :
    InBox p (N + 1) (x - step R R k) := by
  obtain ⟨i, j, hi, hj, hx⟩ := h
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  fin_cases k
  · refine ⟨i - 1, j, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hx, step, add_sub_assoc]
  · refine ⟨i, j - 1, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [hx, step, add_sub_assoc]

/-- Neighbouring face offsets differ by one unit as long as no coordinate wraps. -/
theorem norm_faceOffset_step [NeZero R] {p x : Site R R} {N : ℤ} (h : InBox p N x) (k : Fin 2)
    (hN : 2 * (N + 1) < R) :
    ‖faceOffset p x - faceOffset p (x + step R R k)‖ ≤ 1 := by
  obtain ⟨i, j, hi, hj, hx⟩ := h
  have hi' := abs_le.mp hi
  have hj' := abs_le.mp hj
  have hx' : faceOffset p x = faceSite (i, j) := by
    rw [hx]; exact faceOffset_box p hi hj (by omega)
  fin_cases k
  · have hs : x + step R R 0 = p + (((i + 1 : ℤ) : ZMod R), (j : ZMod R)) := by
      simp [hx, step, add_assoc]
    have he : faceOffset p (x + step R R 0) = faceSite (i + 1, j) := by
      rw [hs]
      exact faceOffset_box (N := N + 1) p (abs_le.mpr ⟨by omega, by omega⟩)
        (abs_le.mpr ⟨by omega, by omega⟩) hN
    change ‖faceOffset p x - faceOffset p (x + step R R 0)‖ ≤ 1
    rw [hx', he, EuclideanSpace.norm_eq]
    simp [faceSite, Fin.sum_univ_two]
  · have hs : x + step R R 1 = p + ((i : ZMod R), ((j + 1 : ℤ) : ZMod R)) := by
      simp [hx, step, add_assoc]
    have he : faceOffset p (x + step R R 1) = faceSite (i, j + 1) := by
      rw [hs]
      exact faceOffset_box (N := N + 1) p (abs_le.mpr ⟨by omega, by omega⟩)
        (abs_le.mpr ⟨by omega, by omega⟩) hN
    change ‖faceOffset p x - faceOffset p (x + step R R 1)‖ ≤ 1
    rw [hx', he, EuclideanSpace.norm_eq]
    simp [faceSite, Fin.sum_univ_two]

theorem inBox_of_norm_le {p x : Site R R} {r : ℝ} {N : ℤ} (h : ‖faceOffset p x‖ ≤ r)
    (hN : r + 1 / 2 ≤ N) : InBox p N x := by
  have key (k : Fin 2) (a : ℤ) (ha : faceOffset p x k = (a : ℝ) + 1 / 2) : |a| ≤ N := by
    have h1 : ‖faceOffset p x k‖ ≤ r := (PiLp.norm_apply_le _ k).trans h
    rw [ha, Real.norm_eq_abs, abs_le] at h1
    rw [abs_le]
    constructor
    · have : ((-N : ℤ) : ℝ) ≤ a := by push_cast; linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ N := by linarith
      exact_mod_cast this
  refine ⟨(x.1 - p.1).valMinAbs, (x.2 - p.2).valMinAbs, key 0 _ rfl, key 1 _ rfl, ?_⟩
  simp [Prod.ext_iff]

theorem mem_testSquare_of_inBox [NeZero R] {D s : ℝ} {p x : Site R R} {N : ℤ} (h : InBox p N x)
    (hN : 2 * N < R) (hD : (N : ℝ) + 1 / 2 ≤ (Nat.ceil (20 * D * s) : ℝ)) :
    x ∈ testSquare D s p := by
  obtain ⟨i, j, hi, hj, hx⟩ := h
  have key (a : ℤ) (ha : |a| ≤ N) :
      |(a : ℝ) + 1 / 2| ≤ (Nat.ceil (20 * D * s) : ℝ) := by
    have h1 : |(a : ℝ)| ≤ N := by exact_mod_cast ha
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hx, faceOffset_box p hi hj hN]
  intro k
  fin_cases k
  · exact key i hi
  · exact key j hj

private theorem line_oscillation {E : Type*} [SeminormedAddCommGroup E] (g : ℤ → E)
    {N : ℤ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, -N ≤ i → i < N → ‖g (i + 1) - g i‖ ≤ δ)
    {i j : ℤ} (hi : |i| ≤ N) (hj : |j| ≤ N) : ‖g j - g i‖ ≤ 2 * N * δ := by
  have mono (a b : ℤ) (ha : -N ≤ a) (hab : a ≤ b) :
      b ≤ N → ‖g b - g a‖ ≤ ((b : ℝ) - a) * δ := by
    induction b, hab using Int.leInduction with
    | base => simp
    | succ b hab ih =>
      intro hb
      have h1 := norm_sub_le_norm_sub_add_norm_sub (g (b + 1)) (g b) (g a)
      have h2 := h b (ha.trans hab) (by omega)
      have h3 := ih (by omega)
      push_cast
      linarith
  have key (a b : ℤ) (ha : |a| ≤ N) (hb : |b| ≤ N) (hab : a ≤ b) :
      ‖g b - g a‖ ≤ 2 * N * δ := by
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    refine (mono a b ha'.1 hab hb'.2).trans (mul_le_mul_of_nonneg_right ?_ hδ)
    have : ((b - a : ℤ) : ℝ) ≤ ((2 * N : ℤ) : ℝ) := by exact_mod_cast (by omega : b - a ≤ 2 * N)
    push_cast at this
    exact this
  rcases le_total i j with hij | hij
  · exact key i j hi hj hij
  · rw [norm_sub_rev]
    exact key j i hj hi hij

/-- Bond chords at most `δ` inside the box bound its oscillation. -/
theorem box_oscillation {n : ℕ} {p : Site R R} {N : ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (q : Config (Site R R) n)
    (h : ∀ e : Bond R, InBox p N e.1 → InBox p N e.tip → chord q e ≤ δ)
    {x y : Site R R} (hx : InBox p N x) (hy : InBox p N y) :
    ‖(q x : Amb n) - (q y : Amb n)‖ ≤ 4 * N * δ := by
  obtain ⟨i, j, hi, hj, rfl⟩ := hx
  obtain ⟨i', j', hi', hj', rfl⟩ := hy
  let g (a b : ℤ) : Amb n := (q (p + ((a : ZMod R), (b : ZMod R))) : Amb n)
  have box (a b : ℤ) (ha : |a| ≤ N) (hb : |b| ≤ N) :
      InBox p N (p + ((a : ZMod R), (b : ZMod R))) := ⟨a, b, ha, hb, rfl⟩
  have h1 : ‖g i' j - g i j‖ ≤ 2 * N * δ := by
    refine line_oscillation (fun a => g a j) hδ (fun a ha ha' => ?_) hi hi'
    let e : Bond R := (p + ((a : ZMod R), (j : ZMod R)), 0)
    have htip : e.tip = p + (((a + 1 : ℤ) : ZMod R), (j : ZMod R)) := by
      simp [e, Bond.tip, step, add_assoc]
    have hb := h e (box a j (abs_le.mpr ⟨ha, ha'.le⟩) hj)
      (htip ▸ box (a + 1) j (abs_le.mpr ⟨by omega, by omega⟩) hj)
    rw [chord, htip, norm_sub_rev] at hb
    exact hb
  have h2 : ‖g i' j' - g i' j‖ ≤ 2 * N * δ := by
    refine line_oscillation (fun b => g i' b) hδ (fun b hb hb' => ?_) hj hj'
    let e : Bond R := (p + ((i' : ZMod R), (b : ZMod R)), 1)
    have htip : e.tip = p + ((i' : ZMod R), ((b + 1 : ℤ) : ZMod R)) := by
      simp [e, Bond.tip, step, add_assoc]
    have hc := h e (box i' b hi' (abs_le.mpr ⟨hb, hb'.le⟩))
      (htip ▸ box i' (b + 1) hi' (abs_le.mpr ⟨by omega, by omega⟩))
    rw [chord, htip, norm_sub_rev] at hc
    exact hc
  change ‖g i j - g i' j'‖ ≤ 4 * N * δ
  rw [norm_sub_rev]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (g i' j') (g i' j) (g i j)
  linarith

/-- The number of sites of a set contained in the box. -/
theorem card_le_of_inBox {p : Site R R} {N : ℤ} (hN : 0 ≤ N) (A : Finset (Site R R))
    (h : ∀ x ∈ A, InBox p N x) : (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2 := by
  classical
  let B := (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).image
    fun z : ℤ × ℤ => p + ((z.1 : ZMod R), (z.2 : ZMod R))
  have hsub : A ⊆ B := fun x hx => by
    obtain ⟨i, j, hi, hj, rfl⟩ := h x hx
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hi), Finset.mem_Icc.mpr (abs_le.mp hj)⟩, rfl⟩
  have hc : A.card ≤ (2 * N + 1).toNat * (2 * N + 1).toNat := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_product, Int.card_Icc, show N + 1 - -N = 2 * N + 1 by ring]
  have hc' : (A.card : ℤ) ≤ (2 * N + 1) * (2 * N + 1) := by
    have : (A.card : ℤ) ≤ ((2 * N + 1).toNat : ℤ) * ((2 * N + 1).toNat : ℤ) := by
      exact_mod_cast hc
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have : (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by exact_mod_cast hc'
  rwa [sq]

end SigmaModel.DelInsertionImage
