module

public import SigmaModel.Statements.Screen.Hole
import SigmaModel.Proofs.Cluster.Routing.ArcSupport
import SigmaModel.Proofs.Cost.Separation.Partition
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Label regions for `ScreenHoleLabelEnergy`

L5875 counts the retained levels in a strip around the hole. L5881 counts the slow sites.
The bounds use centered differences on both planar and periodic directions.
-/

public section

namespace SigmaModel.ScreenHoleLabelEnergy

open ScreenRouting (maxDist_comm maxDist_triangle maxDist_le_dist)

variable {t w : ℕ}

private def coordSquare (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R

private theorem coordSquare_card (R : ℕ) : (coordSquare R).card = (2 * R + 1) ^ 2 := by
  rw [coordSquare, Finset.card_product, Int.card_Icc]
  have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h, pow_two]

private def center (y x : Site t w) : ℤ × ℤ :=
  ((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs)

private theorem center_injective (y : Site t w) : Function.Injective (center y) := by
  intro x z e
  exact Prod.ext
    (sub_right_injective (ZMod.injective_valMinAbs (congrArg Prod.fst e)))
    (sub_right_injective (ZMod.injective_valMinAbs (congrArg Prod.snd e)))

private theorem center_mem (y x : Site t w) (R : ℕ) :
    center y x ∈ coordSquare R ↔ siteMaxDist y x ≤ R := by
  simp only [center, coordSquare, Finset.mem_product, Finset.mem_Icc, siteMaxDist]
  omega

/-- The number of labels within a real radius in a finite region. -/
theorem ball_card_le (X : Finset (Site t w)) (y : Site t w) {r : ℝ} (hr : 1 ≤ r) :
    ((screenBall X y r).card : ℝ) ≤ 9 * r ^ 2 := by
  have h := Finset.card_le_card_of_injOn (s := screenBall X y r)
    (t := coordSquare ⌊r⌋₊) (center y)
    (fun x hx => center_mem y x _ |>.2 (Nat.le_floor (Finset.mem_filter.mp hx).2))
    (center_injective y).injOn
  rw [coordSquare_card] at h
  have hc : ((screenBall X y r).card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast h
  have hb : 2 * (⌊r⌋₊ : ℝ) + 1 ≤ 3 * r := by
    linarith [Nat.floor_le (show 0 ≤ r by linarith)]
  calc
    _ ≤ (3 * r) ^ 2 := hc.trans (pow_le_pow_left₀ (by positivity) hb 2)
    _ = _ := by ring

private theorem strip_card (D : Finset (Site t w)) (y : Site t w) (R m : ℕ)
    (hD : ∀ x ∈ D, R < siteMaxDist y x ∧ siteMaxDist y x ≤ R + m) :
    D.card ≤ 4 * m * (2 * R + m + 1) := by
  classical
  have h := Finset.card_le_card_of_injOn (s := D)
    (t := coordSquare (R + m) \ coordSquare R) (center y)
    (fun x hx => Finset.mem_sdiff.mpr
      ⟨(center_mem y x _).2 (hD x hx).2, fun h => (hD x hx).1.not_ge
        ((center_mem y x _).1 h)⟩)
    (center_injective y).injOn
  have hsub : coordSquare R ⊆ coordSquare (R + m) := by
    intro x hx
    simp only [coordSquare, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    omega
  rw [Finset.card_sdiff_of_subset hsub, coordSquare_card, coordSquare_card] at h
  have he : (2 * (R + m) + 1) ^ 2 = (2 * R + 1) ^ 2 + 4 * m * (2 * R + m + 1) := by ring
  rw [he, Nat.add_sub_cancel_left] at h
  exact h

/-- A set outside the hole and within distance `M * ell` of it has strip area. -/
theorem retained_card_le {X D : Finset (Site t w)} {y : Site t w} {r₀ ell : ℕ}
    (hell : ell ≤ r₀) (M : ℕ) (hDX : D ⊆ X)
    (hD : Disjoint D (screenBall X y (8 * (r₀ : ℝ))))
    (hnear : ∀ x ∈ D, ∃ z ∈ screenBall X y (8 * (r₀ : ℝ)), siteDist x z ≤ M * ell) :
    (D.card : ℝ) ≤ (4 * (M : ℝ) * (17 + M)) * r₀ * ell := by
  have hc := strip_card D y (8 * r₀) (M * ell) fun x hx => by
    constructor
    · by_contra! hp
      exact Finset.disjoint_left.mp hD hx (Finset.mem_filter.mpr ⟨hDX hx, by exact_mod_cast hp⟩)
    · obtain ⟨z, hz, hz'⟩ := hnear x hx
      have hb : siteMaxDist y z ≤ 8 * r₀ := by exact_mod_cast (Finset.mem_filter.mp hz).2
      have hd := (maxDist_le_dist x z).trans hz'
      rw [maxDist_comm] at hd
      exact (maxDist_triangle y z x).trans (Nat.add_le_add hb hd)
  have hc' : (D.card : ℝ) ≤ 4 * (M : ℝ) * ell * (16 * r₀ + M * ell + 1) := by
    have hc₁ : (D.card : ℝ) ≤ 4 * ((M : ℝ) * ell) * (2 * (8 * r₀) + M * ell + 1) := by
      exact_mod_cast hc
    refine hc₁.trans_eq ?_
    ring
  by_cases hr₀ : r₀ = 0
  · have he : ell = 0 := by omega
    simpa [hr₀, he] using hc'
  have hb : 16 * (r₀ : ℝ) + M * ell + 1 ≤ (17 + (M : ℝ)) * r₀ := by
    have hr₁ : (1 : ℝ) ≤ r₀ := by exact_mod_cast (by omega : 1 ≤ r₀)
    have he : (ell : ℝ) ≤ r₀ := by exact_mod_cast hell
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)]
  calc
    _ ≤ 4 * (M : ℝ) * ell * ((17 + (M : ℝ)) * r₀) :=
      hc'.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

/-- Any slow site is within distance 100 of the hole. -/
theorem slow_card_le (X : Finset (Site t w)) (y : Site t w) {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    {h ε : ℝ} (hh : 1 ≤ h) (hε : 0 < ε) :
    let E := screenBall X y (8 * (r₀ : ℝ))
    ((screenSlowSites X (screenSpeed h ε (1 / 100) E)).card : ℝ) ≤ 104976 * (r₀ : ℝ) ^ 2 := by
  intro E
  have hsub : screenSlowSites X (screenSpeed h ε (1 / 100) E) ⊆
      screenBall X y (108 * (r₀ : ℝ)) := by
    intro x hx
    obtain ⟨hxX, hslow⟩ := Finset.mem_filter.mp hx
    change screenSpeed h ε (1 / 100) E x < 1 at hslow
    unfold screenSpeed at hslow
    split at hslow
    next hE =>
      have hne : {d : ℕ | ∃ z ∈ E, d = siteDist x z}.Nonempty := by
        obtain ⟨z, hz⟩ := hE
        exact ⟨_, z, hz, rfl⟩
      obtain ⟨z, hz, hz'⟩ := Nat.sInf_mem hne
      rw [hz', min_lt_iff] at hslow
      have hd : (siteDist x z : ℝ) ≤ 100 := by
        rcases hslow with hl | hl
        · linarith
        · linarith
      have hzB := (Finset.mem_filter.mp hz).2
      have hdist := (maxDist_le_dist x z)
      rw [maxDist_comm] at hdist
      have ht := maxDist_triangle y z x
      have hr₁ : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
      apply Finset.mem_filter.mpr
      refine ⟨hxX, ?_⟩
      have hd' : (siteMaxDist z x : ℝ) ≤ siteDist x z := by exact_mod_cast hdist
      have ht' : (siteMaxDist y x : ℝ) ≤ siteMaxDist y z + siteMaxDist z x := by exact_mod_cast ht
      linarith
    next => linarith
  have hr₁ : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  calc
    _ ≤ ((screenBall X y (108 * (r₀ : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ 9 * (108 * (r₀ : ℝ)) ^ 2 := ball_card_le _ _ (by linarith)
    _ = _ := by ring

/-- Centres of disjoint squares whose union is D. -/
structure Tiles (D : Finset (Site t w)) (ell : ℕ) (Q : Finset (Site t w)) : Prop where
  covers : Q.biUnion (fun a => square a ell) = D
  disjoint : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (square a ell) (square b ell)

theorem cell_tiles {X D : Finset (Site t w)} (a : Site t w) {ell : ℕ} (hDX : D ⊆ X)
    (hcell : ∀ x ∈ X, x ∈ costCell a ell x ∧
      ∀ y ∈ costCell a ell x, costCell a ell y = costCell a ell x)
    (hD : ∀ x ∈ D, costCell a ell x ⊆ D) : ∃ Q, Tiles D ell Q := by
  classical
  let C := D.image (costCell a ell)
  have hc (Y : C) : ∃ b, square b ell = Y.val := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp Y.property
    exact ⟨_, hx⟩
  choose b hb using hc
  let Q := Finset.univ.image b
  refine ⟨Q, ⟨Finset.Subset.antisymm ?_ ?_, ?_⟩⟩
  · intro z hz
    obtain ⟨c, hcQ, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hcQ
    rw [hb Y] at hz
    obtain ⟨x, hx, hxY⟩ := Finset.mem_image.mp Y.property
    exact hD x hx (hxY ▸ hz)
  · intro z hz
    let Y : C := ⟨costCell a ell z, Finset.mem_image_of_mem _ hz⟩
    exact Finset.mem_biUnion.mpr ⟨b Y, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hb Y).symm ▸ (hcell z (hDX hz)).1⟩
  · intro c hcQ d hdQ hcd
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hcQ
    obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hdQ
    rw [hb, hb]
    obtain ⟨x, hx, hxY⟩ := Finset.mem_image.mp Y.property
    obtain ⟨y, hy, hyZ⟩ := Finset.mem_image.mp Z.property
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have h : Y.val = Z.val := hxY.symm.trans
      (((hcell x (hDX hx)).2 z (hxY ▸ hz)).symm.trans
        (((hcell y (hDX hy)).2 z (hyZ ▸ hz')).trans hyZ))
    exact hcd (congrArg b (Subtype.ext h))

theorem tiles_card {D Q : Finset (Site t w)} {ell : ℕ} (hQ : Tiles D ell Q) :
    ∑ a ∈ Q, (square a ell).card = D.card := by
  rw [← hQ.covers, Finset.card_biUnion (fun a ha b hb hab => hQ.disjoint a ha b hb hab)]

theorem tiles_subset {D Q : Finset (Site t w)} {ell : ℕ} (hQ : Tiles D ell Q)
    {a : Site t w} (ha : a ∈ Q) : square a ell ⊆ D := by
  rw [← hQ.covers]
  exact fun x hx => Finset.mem_biUnion.mpr ⟨a, ha, hx⟩

theorem cell_properties {L k i : ℕ} (hL : 2 ≤ L) (hik : i ≤ k)
    (hbox : IsScreenBox t w (L ^ k)) (a : Site t w) :
    ∀ x ∈ square a (L ^ k), x ∈ costCell a (L ^ i) x ∧
      ∀ y ∈ costCell a (L ^ i) x, costCell a (L ^ i) y = costCell a (L ^ i) x := by
  obtain ⟨hk, ht, hw⟩ := hbox
  have ht' : t = 0 ∨ L ^ k ≤ t := ht.imp_right fun e =>
    (le_max_right 3 (L ^ k + 2)).trans e |>.trans' (by omega)
  have hw' : w = 0 ∨ L ^ k ≤ w := hw.imp_right fun e =>
    (le_max_right 3 (L ^ k + 2)).trans e |>.trans' (by omega)
  obtain ⟨q, _⟩ := CostLevelPartition.proof L t w (L ^ k) k hL hk dvd_rfl ht' hw' a
  intro x hx
  exact ⟨(q i hik x hx).1, (q i hik x hx).2.2.2⟩

end SigmaModel.ScreenHoleLabelEnergy
