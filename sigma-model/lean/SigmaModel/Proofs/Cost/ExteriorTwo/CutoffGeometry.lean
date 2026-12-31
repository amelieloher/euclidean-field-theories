module

public import SigmaModel.Statements.Cost.Exterior
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Cluster.Chains.Distance
public import SigmaModel.Proofs.Cluster.Routing.ArcSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometry of the enlargements and the linear label cutoffs (L4827–L4834). -/

public section

namespace SigmaModel.CostExteriorTwo

open CostTuples ScreenRouting

variable {R u : ℕ} [NeZero R]

omit [NeZero R] in
theorem square_nonempty (a : Site R R) (hu : 0 < u) : (square a u).Nonempty :=
  ⟨a, mem_square_coords.mpr ⟨0, hu, 0, hu, by simp [squareCorner]⟩⟩

theorem square_diameter (a x y : Site R R) (hx : x ∈ square a u)
    (hy : y ∈ square a u) : siteMaxDist x y ≤ u := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  obtain ⟨k, hk, m, hm, rfl⟩ := mem_square_coords.mp hy
  simp only [siteMaxDist, squareCorner, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
  apply max_le
  · refine (ScreenChains.natAbs_le_of_cast _ ((i : ℤ) - k) (by push_cast; rfl)).trans ?_
    omega
  · refine (ScreenChains.natAbs_le_of_cast _ ((j : ℤ) - m) (by push_cast; rfl)).trans ?_
    omega

omit [NeZero R] in
/-- A site within one cell width of the square lies in its threefold enlargement. -/
theorem mem_enlargement (a x y : Site R R) (hy : y ∈ square a u)
    (hd : siteMaxDist x y ≤ u) :
    x ∈ square (a - ((u : ZMod R), (u : ZMod R))) (3 * u) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hy
  let b := squareCorner a i j
  let z := (x.1 - b.1).valMinAbs
  let w := (x.2 - b.2).valMinAbs
  change max z.natAbs w.natAbs ≤ u at hd
  have hz := le_trans (le_max_left z.natAbs w.natAbs) hd
  have hw := le_trans (le_max_right z.natAbs w.natAbs) hd
  let I := ((u : ℤ) + i + z).toNat
  let J := ((u : ℤ) + j + w).toNat
  have hI : (I : ℤ) = (u : ℤ) + i + z := Int.toNat_of_nonneg (by omega)
  have hJ : (J : ℤ) = (u : ℤ) + j + w := Int.toNat_of_nonneg (by omega)
  refine mem_square_coords.mpr ⟨I, by omega, J, by omega, ?_⟩
  have hIz := congrArg (fun a : ℤ => (a : ZMod R)) hI
  have hJw := congrArg (fun a : ℤ => (a : ZMod R)) hJ
  push_cast at hIz hJw
  dsimp [z, w, b, squareCorner] at hIz hJw
  rw [ZMod.coe_valMinAbs] at hIz hJw
  ext
  · change x.1 = a.1 - (u : ZMod R) + (I : ZMod R)
    rw [hIz]
    abel
  · change x.2 = a.2 - (u : ZMod R) + (J : ZMod R)
    rw [hJw]
    abel

/-- Distance to a cell, as used in the linear cutoff. -/
noncomputable def cellCutoff (u : ℕ) (E : Finset (Site R R)) (hE : E.Nonempty)
    (x : Site R R) : ℝ :=
  max 0 (1 - ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) / u)

omit [NeZero R] in
theorem cellCutoff_range (hu : 0 < u) (E : Finset (Site R R)) (hE : E.Nonempty)
    (x : Site R R) : 0 ≤ cellCutoff u E hE x ∧ cellCutoff u E hE x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  exact sub_le_self _ (by positivity)

omit [NeZero R] in
theorem cellCutoff_one (E : Finset (Site R R)) (hE : E.Nonempty)
    {x : Site R R} (hx : x ∈ E) : cellCutoff u E hE x = 1 := by
  have h := Finset.inf'_le (siteMaxDist x) hx
  rw [ScreenChains.maxDist_self] at h
  simp [cellCutoff, Nat.eq_zero_of_le_zero h]

omit [NeZero R] in
theorem cellCutoff_pos_witness (hu : 0 < u) (E : Finset (Site R R)) (hE : E.Nonempty)
    (x : Site R R) (hx : cellCutoff u E hE x ≠ 0) :
    ∃ y ∈ E, siteMaxDist x y < u := by
  have hpos := lt_of_le_of_ne (cellCutoff_range hu E hE x).1 (Ne.symm hx)
  unfold cellCutoff at hpos
  have h : 0 < 1 - ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) / u := by
    simpa only [lt_max_iff, lt_irrefl, false_or] using hpos
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hE (siteMaxDist x)
  refine ⟨y, hy, ?_⟩
  have h' : ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) < u :=
    (div_lt_one (by exact_mod_cast hu)).mp (by linarith)
  exact_mod_cast (show (siteMaxDist x y : ℝ) < u by rw [← he]; exact h')

omit [NeZero R] in
theorem cellCutoff_lipschitz (hu : 0 < u) (E : Finset (Site R R)) (hE : E.Nonempty)
    (x y : Site R R) :
    |cellCutoff u E hE x - cellCutoff u E hE y| ≤ (siteMaxDist x y : ℝ) / u := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hdist (a b : Site R R) :
      E.inf' hE (siteMaxDist a) ≤ E.inf' hE (siteMaxDist b) + siteMaxDist a b := by
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hE (siteMaxDist b)
    rw [he, add_comm]
    exact (Finset.inf'_le _ hz).trans (maxDist_triangle _ _ _)
  have hxy : ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) ≤
      (E.inf' hE (siteMaxDist y) : ℕ) + siteMaxDist x y :=
    by exact_mod_cast hdist x y
  have hyx : ((E.inf' hE (siteMaxDist y) : ℕ) : ℝ) ≤
      (E.inf' hE (siteMaxDist x) : ℕ) + siteMaxDist x y := by
    rw [maxDist_comm x y]
    exact_mod_cast hdist y x
  have hmain (a b c : ℝ) (hc : 0 ≤ c) (h : a - b ≤ c) :
      max 0 a - max 0 b ≤ c := by
    rcases le_or_gt a 0 with ha | ha
    · rw [max_eq_left ha]
      linarith [le_max_left (0 : ℝ) b]
    · rw [max_eq_right ha.le]
      linarith [le_max_right (0 : ℝ) b]
  have hc : 0 ≤ (siteMaxDist x y : ℝ) / u := by positivity
  apply abs_le.mpr
  constructor
  · apply neg_le_sub_iff_le_add.mpr
    have h := hmain (1 - ((E.inf' hE (siteMaxDist y) : ℕ) : ℝ) / u)
      (1 - ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) / u) _ hc (by
        have ht := (div_le_div_iff_of_pos_right hu').2 (show
          ((E.inf' hE (siteMaxDist x) : ℕ) : ℝ) - (E.inf' hE (siteMaxDist y) : ℕ) ≤
            siteMaxDist x y by
            linarith)
        rw [sub_div] at ht
        linarith)
    linarith [show cellCutoff u E hE y - cellCutoff u E hE x ≤ _ from h]
  · apply hmain _ _ _ hc
    have h := (div_le_div_iff_of_pos_right hu').2 (show
      ((E.inf' hE (siteMaxDist y) : ℕ) : ℝ) - (E.inf' hE (siteMaxDist x) : ℕ) ≤ siteMaxDist x y by
        linarith)
    rw [sub_div] at h
    linarith

/-- Packing of disjoint cells meeting a radius-one enlargement at a fixed site. -/
theorem cutoff_overlap {I : Type} [Fintype I] (hu : 0 < u) (hR : u ≤ R)
    (o : I → Site R R) (hdisj : ∀ i j, i ≠ j → Disjoint (square (o i) u) (square (o j) u))
    (x : Site R R) :
    (Finset.univ.filter fun i => cellCutoff u (square (o i) u)
      (square_nonempty (o i) hu) x ≠ 0).card ≤ 25 := by
  classical
  let S := Finset.univ.filter fun i => cellCutoff u (square (o i) u)
    (square_nonempty (o i) hu) x ≠ 0
  let B := Finset.univ.filter fun y => siteMaxDist x y ≤ 2 * u
  have hb : S.biUnion (fun i => square (o i) u) ⊆ B := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨z, hz, hdist⟩ := cellCutoff_pos_witness hu _ _
      x (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (maxDist_triangle x z y).trans
      (by have := square_diameter (o i) z y hz hyi; omega)⟩
  have hc := (Finset.card_le_card hb).trans (ScreenChains.ball_card x (2 * u))
  rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)] at hc
  simp_rw [square_card _ hR] at hc
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  have hr : (2 * (2 * u) + 1) ^ 2 ≤ 25 * u ^ 2 := by
    have ht : 2 * (2 * u) + 1 ≤ 5 * u := by omega
    exact (Nat.pow_le_pow_left ht 2).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right (hc.trans hr) (pow_pos hu 2)

/-- Separation by ten cell widths leaves the enlarged cells disjoint and without joining bonds. -/
theorem enlargement_separated (a b : Site R R) (hu : 0 < u)
    (h : ∀ x ∈ square a u, ∀ y ∈ square b u, 10 * u ≤ siteMaxDist x y) :
    let A := square (a - ((u : ZMod R), (u : ZMod R))) (3 * u)
    let B := square (b - ((u : ZMod R), (u : ZMod R))) (3 * u)
    ∀ x ∈ A, ∀ y ∈ B, 4 * u ≤ siteMaxDist x y := by
  intro A B x hx y hy
  have ha : a ∈ square a u := mem_square_coords.mpr ⟨0, hu, 0, hu, by simp [squareCorner]⟩
  have hb : b ∈ square b u := mem_square_coords.mpr ⟨0, hu, 0, hu, by simp [squareCorner]⟩
  have ha' : a ∈ A := mem_square_coords.mpr ⟨u, by omega, u, by omega, by
    simp [squareCorner]⟩
  have hb' : b ∈ B := mem_square_coords.mpr ⟨u, by omega, u, by omega, by
    simp [squareCorner]⟩
  have hax := square_diameter _ _ _ ha' hx
  have hyb := square_diameter _ _ _ hy hb'
  have h₁ := maxDist_triangle a x b
  have h₂ := maxDist_triangle x y b
  have h₃ := h a ha b hb
  omega

end SigmaModel.CostExteriorTwo


