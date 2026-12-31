module

public import SigmaModel.Statements.Screen.Local
import SigmaModel.Proofs.Cluster.Routing.ArcSupport
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Tile bands for ScreenBallEnergy (L5802–L5808)

The width is the ceiling of the observation radius. The first band includes the
nearby tiles, and every other band has a distance bound in the contracted graph.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open scoped ENat
open ScreenRouting (maxDist_comm maxDist_triangle maxDist_le_dist)

variable {t w : ℕ}

private theorem square_distance {a z : Site t w} {h : ℕ} (hz : z ∈ square a h) :
    siteMaxDist a z ≤ h := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have natCast_bound (p k : ℕ) : (k : ZMod p).valMinAbs.natAbs ≤ k := by
    rcases eq_zero_or_neZero p with rfl | _
    · change (k : ℤ).natAbs ≤ k
      simp
    · simpa only [Int.cast_natCast, Int.natAbs_natCast] using
        ZMod.natAbs_min_of_le_div_two p ((k : ZMod p).valMinAbs) (k : ℤ)
          (by simp) (ZMod.natAbs_valMinAbs_le _)
  rw [maxDist_comm]
  simp only [siteMaxDist, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  exact max_le ((natCast_bound t i).trans (Finset.mem_range.mp hi).le)
    ((natCast_bound w j).trans (Finset.mem_range.mp hj).le)

/-- Band zero contains the tiles whose anchors are within three band widths. -/
@[expose] def bandIndex (y : Site t w) (m : ℕ) (a : Site t w) : ℕ :=
  siteMaxDist y a / m - 2

/-- The source sites in a collection of tiles. -/
@[expose] def tileSites (Q : Finset (Site t w)) (h : ℕ) : Finset (Site t w) :=
  Q.biUnion fun a => square a h

/-- All source sites of the band lie in the ball used for its total cost. -/
theorem band_subset_ball {X Q : Finset (Site t w)} {y : Site t w} {h m k : ℕ}
    (hm : 0 < m) (hh : h ≤ m) (hQ : tileSites Q h ⊆ X) :
    tileSites (Q.filter fun a => bandIndex y m a = k) h ⊆
      screenBall X y (((k + 4) * m : ℕ) : ℝ) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨haQ, hak⟩ := Finset.mem_filter.mp ha
  have hdiv : siteMaxDist y a / m + 1 ≤ k + 3 := by
    unfold bandIndex at hak
    omega
  have hau : siteMaxDist y a < (k + 3) * m :=
    (Nat.div_lt_iff_lt_mul hm).mp hdiv
  have hzu : siteMaxDist y z ≤ (k + 4) * m := by
    have htri := maxDist_triangle y a z
    have htile := square_distance hza
    rw [Nat.add_mul] at *
    omega
  exact Finset.mem_filter.mpr ⟨hQ (Finset.mem_biUnion.mpr ⟨a, haQ, hza⟩),
    by exact_mod_cast hzu⟩

private theorem band_distance {Q : Finset (Site t w)} {y x z : Site t w} {h m k : ℕ}
    (hh : h ≤ m) (hk : k ≠ 0) (hx : siteMaxDist y x ≤ m)
    (hz : z ∈ tileSites (Q.filter fun a => bandIndex y m a = k) h) :
    k * h ≤ siteDist x z := by
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
  have hak := (Finset.mem_filter.mp ha).2
  have hdiv : k + 2 = siteMaxDist y a / m := by
    unfold bandIndex at hak
    omega
  have hlo : (k + 2) * m ≤ siteMaxDist y a := hdiv ▸ Nat.div_mul_le_self _ _
  have htri := maxDist_triangle y x a
  have htri' := maxDist_triangle x z a
  have htile : siteMaxDist z a ≤ h := by rw [maxDist_comm]; exact square_distance hza
  have hdist := maxDist_le_dist x z
  have hmul := Nat.mul_le_mul_left k hh
  rw [Nat.add_mul, two_mul] at hlo
  omega

/-- Contracting the label set does not bring a distant band closer to the observed labels. -/
theorem band_tail {X P Q : Finset (Site t w)} {y : Site t w} {h m k : ℕ} {r : ℝ}
    (hh : h ≤ m) (hr : r ≤ m) (hk : k ≠ 0) (hP : P ⊆ screenBall X y r)
    {x : Site t w} (hx : x ∈ screenBall X y r) :
    ((k * h : ℕ) : ℕ∞) ≤ screenDistSet P
      (tileSites (Q.filter fun a => bandIndex y m a = k) h) x := by
  have hnear {p : Site t w} (hp : p ∈ screenBall X y r) : siteMaxDist y p ≤ m :=
    Nat.cast_le.mp ((Finset.mem_filter.mp hp).2.trans hr)
  apply le_iInf
  intro z
  apply ENat.natCast_le_natCast.mpr
  apply le_csInf ⟨siteDist x z, Or.inl rfl⟩
  rintro d (hd | ⟨p, hp, q, hq, rfl⟩)
  · obtain rfl : d = siteDist x z := hd
    exact band_distance hh hk (hnear hx) z.property
  · exact (band_distance hh hk (hnear (hP hq)) z.property).trans (Nat.le_add_left ..)

/-- A source site is assigned the index of its tile's band. -/
theorem exists_mem_band {Q : Finset (Site t w)} {y z : Site t w} {h m : ℕ}
    (hz : z ∈ tileSites Q h) :
    ∃ k ∈ Q.image (bandIndex y m), z ∈ tileSites (Q.filter (bandIndex y m · = k)) h := by
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
  refine ⟨bandIndex y m a, Finset.mem_image_of_mem _ ha, ?_⟩
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, hza⟩

/-- Disjoint tiles give disjoint band sources. -/
theorem band_unique {Q : Finset (Site t w)} {y z : Site t w} {h m k l : ℕ}
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (square a h) (square b h))
    (hk : z ∈ tileSites (Q.filter (bandIndex y m · = k)) h)
    (hl : z ∈ tileSites (Q.filter (bandIndex y m · = l)) h) : k = l := by
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨ha, hak⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hbl⟩ := Finset.mem_filter.mp hb
  by_cases hab : a = b
  · subst b
    exact hak.symm.trans hbl
  · exact (Finset.disjoint_left.mp (hQ a ha b hb hab) hza hzb).elim

end SigmaModel.ScreenBallEnergy
