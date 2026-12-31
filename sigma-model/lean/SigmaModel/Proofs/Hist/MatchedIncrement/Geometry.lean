module

public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-!
# Matches and sums for `HistoryMatchedIncrement` (P2:L2139, L2182–2192)

A match keeps graph distances near the matched set, it carries the neighbourhoods of `A`
onto those of `A'`, and exponential weights of the distance to `A` sum linearly in `|A|`.
-/

open SigmaModel.Compact

namespace SigmaModel.HistoryMatchedIncrement

public section

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
  {A' : Finset (Site R' R')} {l : ℕ}

/-- The map of sites given by a match, constant outside the matched region. -/
noncomputable def siteMap (m : Match A A' l) (x : Site R R) : Site R' R' :=
  if h : x ∈ Compact.neighbourhood A l then (m.equiv ⟨x, h⟩).val else 0

theorem siteMap_coe (m : Match A A' l) (x : Compact.neighbourhood A l) :
    siteMap m x.val = (m.equiv x).val :=
  dite_eq_left x.property

/-- A match does not increase short distances near the matched set. -/
theorem match_dist_le (m : Match A A' l) {t k : ℕ} (h : t + k ≤ l)
    (x y : Compact.neighbourhood A l) (hx : x.val ∈ Compact.neighbourhood A t)
    (hy : siteDist y.val x.val ≤ k) :
    siteDist (m.equiv y).val (m.equiv x).val ≤ k := by
  induction k generalizing y with
  | zero =>
    have : y = x := Subtype.ext ((Bg.PathGeometry.dist_zero_iff _ _).mp (Nat.le_zero.mp hy))
    rw [this]
    exact ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le
  | succ k ih =>
    by_cases hk : siteDist y.val x.val ≤ k
    · exact (ih (by omega) y hk).trans (Nat.le_succ k)
    · obtain ⟨z, hz, h1⟩ := nbhd_succ (A := {x.val}) (s := k) (x := y.val)
        (mem_nbhd.mpr ⟨x.val, Finset.mem_singleton_self _, hy⟩)
        (fun hc => by
          obtain ⟨w, hw, hd⟩ := mem_nbhd.mp hc
          rw [Finset.mem_singleton.mp hw] at hd
          exact hk hd)
      obtain ⟨w, hw, hzx⟩ := mem_nbhd.mp hz
      rw [Finset.mem_singleton.mp hw] at hzx
      have hzl : z ∈ Compact.neighbourhood A l :=
        nbhd_mono (by omega : t + k ≤ l) (nbhd_of_dist hx hzx)
      have h2 := (m.adjacency y ⟨z, hzl⟩).mpr h1
      have h3 := ih (by omega) ⟨z, hzl⟩ hzx
      have h4 := Bg.PathGeometry.dist_triangle (m.equiv y).val (m.equiv ⟨z, hzl⟩).val
        (m.equiv x).val
      omega

/-- The same for the inverse of a match. -/
theorem match_dist_le_symm (m : Match A A' l) {t k : ℕ} (h : t + k ≤ l)
    (x y : Compact.neighbourhood A' l) (hx : x.val ∈ Compact.neighbourhood A' t)
    (hy : siteDist y.val x.val ≤ k) :
    siteDist (m.equiv.symm y).val (m.equiv.symm x).val ≤ k := by
  induction k generalizing y with
  | zero =>
    have : y = x := Subtype.ext ((Bg.PathGeometry.dist_zero_iff _ _).mp (Nat.le_zero.mp hy))
    rw [this]
    exact ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le
  | succ k ih =>
    by_cases hk : siteDist y.val x.val ≤ k
    · exact (ih (by omega) y hk).trans (Nat.le_succ k)
    · obtain ⟨z, hz, h1⟩ := nbhd_succ (A := {x.val}) (s := k) (x := y.val)
        (mem_nbhd.mpr ⟨x.val, Finset.mem_singleton_self _, hy⟩)
        (fun hc => by
          obtain ⟨w, hw, hd⟩ := mem_nbhd.mp hc
          rw [Finset.mem_singleton.mp hw] at hd
          exact hk hd)
      obtain ⟨w, hw, hzx⟩ := mem_nbhd.mp hz
      rw [Finset.mem_singleton.mp hw] at hzx
      have hzl : z ∈ Compact.neighbourhood A' l :=
        nbhd_mono (by omega : t + k ≤ l) (nbhd_of_dist hx hzx)
      have h2 := (m.adjacency (m.equiv.symm y) (m.equiv.symm ⟨z, hzl⟩)).mp (by simpa using h1)
      have h3 := ih (by omega) ⟨z, hzl⟩ hzx
      have h4 := Bg.PathGeometry.dist_triangle (m.equiv.symm y).val
        (m.equiv.symm ⟨z, hzl⟩).val (m.equiv.symm x).val
      omega

/-- Short distances to a point near the matched set are preserved. -/
theorem match_dist_iff (m : Match A A' l) {t k : ℕ} (h : t + k ≤ l)
    (x y : Compact.neighbourhood A l) (hx : x.val ∈ Compact.neighbourhood A t) :
    siteDist y.val x.val ≤ k ↔ siteDist (m.equiv y).val (m.equiv x).val ≤ k := by
  refine ⟨match_dist_le m h x y hx, fun hy => ?_⟩
  have := match_dist_le_symm m h (m.equiv x) (m.equiv y)
    ((match_nbhd_iff m (by omega) x).mp hx) hy
  simpa only [Equiv.symm_apply_apply] using this

theorem siteMap_injOn (m : Match A A' l) :
    Set.InjOn (siteMap m) (Compact.neighbourhood A l) := by
  intro x hx y hy h
  rw [siteMap_coe m ⟨x, hx⟩, siteMap_coe m ⟨y, hy⟩] at h
  exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))

theorem image_nbhd (m : Match A A' l) {t : ℕ} (ht : t ≤ l) :
    (Compact.neighbourhood A t).image (siteMap m) = Compact.neighbourhood A' t := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxl := nbhd_mono ht hx
    rw [siteMap_coe m ⟨x, hxl⟩]
    exact match_nbhd m ht _ hx
  · intro hy
    have hyl := nbhd_mono ht hy
    refine ⟨(m.equiv.symm ⟨y, hyl⟩).val, match_nbhd_symm m ht _ hy, ?_⟩
    rw [siteMap_coe, Equiv.apply_symm_apply]

theorem card_changed (m : Match A A' l) : A'.card = A.card := by
  have h0 : ∀ {T : ℕ} (B : Finset (Site T T)) [NeZero T], Compact.neighbourhood B 0 = B := by
    intro T B _
    ext x
    rw [mem_nbhd]
    constructor
    · rintro ⟨y, hy, hd⟩
      rwa [(Bg.PathGeometry.dist_zero_iff _ _).mp (Nat.le_zero.mp hd)]
    · exact fun hx => ⟨x, hx, ((Bg.PathGeometry.dist_zero_iff _ _).mpr rfl).le⟩
  have h := image_nbhd m (Nat.zero_le l)
  rw [h0, h0] at h
  rw [← h]
  refine Finset.card_image_of_injOn ((siteMap_injOn m).mono ?_)
  intro x hx
  exact nbhd_mono (Nat.zero_le l) (by rw [h0]; exact hx)

theorem card_nbhd_le (B : Finset (Site R R)) (s : ℕ) :
    (Compact.neighbourhood B s).card ≤ B.card * (2 * s + 1) ^ 2 := by
  have hball : ∀ y : Site R R, (Compact.ball y s).card ≤ (2 * s + 1) ^ 2 := by
    intro y
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, sq]
  have h : Compact.neighbourhood B s ⊆ B.biUnion fun y => Compact.ball y s := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
    refine Finset.mem_biUnion.mpr ⟨y, hy, CompactLocalCentres.mem_ball_of_dist_le _ _ _ ?_⟩
    rwa [Bg.PathGeometry.dist_comm]
  exact (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ _
    fun y _ => hball y)

/-- Exponential weights of the distance to a set, beyond a radius `t`, sum to at most
`exp (-κ t / 2)` times a constant times the size of the set. -/
theorem sum_far_le {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) (B : Finset (Site R R)) (t : ℕ)
    (L : Finset (Site R R)) (φ : Site R R → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ L, ∃ a ∈ B, t < siteDist a x ∧ φ x ≤ M * Real.exp (-κ * siteDist a x)) :
    ∑ x ∈ L, φ x ≤ M * (8 / κ) ^ 2 * B.card * Real.exp (-κ * t / 2) := by
  have hx : ∀ x ∈ L, φ x ≤ ∑ a ∈ B, M * Real.exp (-κ * t / 2) *
      Real.exp (-(κ / 2) * siteDist a x) := by
    intro x hx
    obtain ⟨a, ha, hat, hφ⟩ := h x hx
    refine le_trans (hφ.trans ?_) (Finset.single_le_sum (fun _ _ => by positivity) ha)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    have : (t : ℝ) ≤ siteDist a x := by exact_mod_cast hat.le
    nlinarith
  have hsum : ∀ a : Site R R,
      (∑ x ∈ L, Real.exp (-(κ / 2) * siteDist a x)) ≤ (8 / κ) ^ 2 := by
    intro a
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans ?_
    refine (CompactBondWeightSum.sum_exp_siteDist_le (half_pos h0) (by linarith) a).trans_eq ?_
    ring
  calc ∑ x ∈ L, φ x ≤ ∑ x ∈ L, ∑ a ∈ B, M * Real.exp (-κ * t / 2) *
        Real.exp (-(κ / 2) * siteDist a x) := Finset.sum_le_sum hx
    _ = ∑ a ∈ B, M * Real.exp (-κ * t / 2) *
        ∑ x ∈ L, Real.exp (-(κ / 2) * siteDist a x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ ≤ ∑ _a ∈ B, M * Real.exp (-κ * t / 2) * (8 / κ) ^ 2 :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hsum a) (mul_nonneg hM (Real.exp_pos _).le)
    _ = M * (8 / κ) ^ 2 * B.card * Real.exp (-κ * t / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

end

end SigmaModel.HistoryMatchedIncrement
