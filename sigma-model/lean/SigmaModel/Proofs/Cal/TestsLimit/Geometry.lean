module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Proofs.Cal.EntropyJoint.Geometry

/-!
# Blocks and windows on the reference grids, for `CalTestsLimit` (P2:L5164–5183)

On the reference grids every block has `L^(2(j-i))` sites, so the average over a block of level
`j` is the average over its blocks of level `i` of their averages. The windows of the posterior at
level `i` are the neighbourhoods of the descendants of the tested sites; their projections to the
last level stay close to the projections of the tested sites.
-/

public section

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal Hist
open SigmaModel.Bg.PathGeometry SigmaModel.CalEntropyJoint

variable {s : Schedule} {hs : s.Valid}

private theorem card_axis (N M K : ℕ) [NeZero N] [NeZero M] (hN : N = M * K) (y : ZMod M) :
    (Finset.univ.filter fun x : ZMod N => ((x.val / K : ℕ) : ZMod M) = y).card = K := by
  have hK : 0 < K := by
    refine Nat.pos_of_ne_zero fun h => NeZero.ne N ?_
    rw [hN, h, mul_zero]
  have hlt : ∀ x : ZMod N, x.val / K < M := fun x => by
    rw [Nat.div_lt_iff_lt_mul hK, ← hN]
    exact ZMod.val_lt x
  have hsum : ∀ a < K, K * y.val + a < N := fun a ha => by
    have h1 : K * (y.val + 1) ≤ K * M := Nat.mul_le_mul_left K (ZMod.val_lt y)
    rw [Nat.mul_add, Nat.mul_one, mul_comm K M, ← hN] at h1
    omega
  conv_rhs => rw [← Finset.card_range K]
  symm
  refine Finset.card_bij (fun a _ => ((K * y.val + a : ℕ) : ZMod N)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt (hsum a ha), Nat.mul_add_div hK, Nat.div_eq_of_lt ha, add_zero,
      ZMod.natCast_zmod_val]
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hsum a ha), ZMod.val_natCast_of_lt (hsum b hb)] at this
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have h : x.val / K = y.val := by
      rw [← hx.2, ZMod.val_natCast_of_lt (hlt x)]
    refine ⟨x.val % K, Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩
    rw [← h, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- A site of level `j` has `(L^(j-i))²` descendants at level `i` of the reference grids. -/
theorem card_block {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    (descendants s hs true i j {y}).card = (s.L ^ (j.val - i.val)) ^ 2 := by
  have _ := s.levelNeZero hs true i
  have _ := s.levelNeZero hs true j
  set K := s.L ^ (j.val - i.val) with hK
  have hN : s.sideAt true i = s.sideAt true j * K := by
    rw [sideAt_reference hij, mul_comm]
  have h : descendants s hs true i j {y} =
      (Finset.univ.filter fun x : ZMod (s.sideAt true i) =>
          ((x.val / K : ℕ) : ZMod (s.sideAt true j)) = y.1) ×ˢ
        (Finset.univ.filter fun x : ZMod (s.sideAt true i) =>
          ((x.val / K : ℕ) : ZMod (s.sideAt true j)) = y.2) := by
    ext x
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_product, TiltPathGain.ancestor_reference s i j hij, ← hK, Prod.ext_iff]
  rw [h, Finset.card_product, card_axis _ _ K hN, card_axis _ _ K hN, sq]

theorem block_card_pos {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    0 < (descendants s hs true i j {y}).card := by
  have hL : 0 < s.L := (Nat.zero_lt_succ 1).trans_le hs.2.1
  rw [card_block hij]
  exact pow_pos (pow_pos hL _) _

/-- The average over a block is the average of the averages over its smaller blocks. -/
theorem average_blocks {a i j : Fin (s.J+1)} (hai : a ≤ i) (hij : i ≤ j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true a → E) (y : s.LevelSite true j) :
    average s hs true a j f y =
      average s hs true i j (fun x => average s hs true a i f x) y := by
  have _ := s.levelNeZero hs true a
  have _ := s.levelNeZero hs true i
  have h1 : a.val ≤ i.val := hai
  have h2 : i.val ≤ j.val := hij
  unfold average
  dsimp only
  have hmaps : ∀ x ∈ descendants s hs true a j {y},
      Cal.ancestor s true a i x ∈ descendants s hs true i j {y} := fun x hx => by
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [ancestor_comp hs hai hij]
  have hfib : ∀ z ∈ descendants s hs true i j {y},
      ((descendants s hs true a j {y}).filter fun x => Cal.ancestor s true a i x = z) =
        descendants s hs true a i {z} := fun z hz => by
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hz
    ext x
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← ancestor_comp hs hai hij, h, hz]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hfib z hz, smul_smul]
  congr 1
  rw [card_block (hai.trans hij), card_block hij, card_block hai, ← mul_inv,
    ← Nat.cast_mul, ← mul_pow, ← pow_add,
    show j.val - i.val + (i.val - a.val) = j.val - a.val by omega]

/-- The norm of an average is at most the average of bounds for the norms. -/
theorem norm_average_le_mean (a i : Fin (s.J+1)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : s.LevelSite true a → E) (g : s.LevelSite true a → ℝ)
    (y : s.LevelSite true i) (h : ∀ x, ‖f x‖ ≤ g x) :
    ‖average s hs true a i f y‖ ≤ average s hs true a i g y := by
  unfold average
  dsimp only
  rw [norm_smul, norm_inv, Real.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => h x))
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- An average of numbers which are at most `c` is at most `c`. -/
theorem average_le_const {a i : Fin (s.J+1)} (hai : a ≤ i) (g : s.LevelSite true a → ℝ)
    (y : s.LevelSite true i) {c : ℝ} (h : ∀ x ∈ descendants s hs true a i {y}, g x ≤ c) :
    average s hs true a i g y ≤ c := by
  unfold average
  dsimp only
  have hN : (0 : ℝ) < (descendants s hs true a i {y}).card := by
    exact_mod_cast block_card_pos hai y
  rw [smul_eq_mul, inv_mul_le_iff₀ hN, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ c h

theorem average_norm_le {a i : Fin (s.J+1)} (hai : a ≤ i) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : s.LevelSite true a → E) (y : s.LevelSite true i) {c : ℝ}
    (h : ∀ x ∈ descendants s hs true a i {y}, ‖f x‖ ≤ c) :
    ‖average s hs true a i f y‖ ≤ c := by
  refine le_trans ?_ (average_le_const hai (fun x => ‖f x‖) y h)
  exact norm_average_le_mean a i f _ y fun _ => le_rfl

/-- The sites within `R` of one site are at most `(2R+1)²`. -/
theorem card_near_le {R : ℕ} [NeZero R] (y : Site R R) (r : ℕ) :
    (Compact.neighbourhood ({y} : Finset (Site R R)) r).card ≤ (2*r+1)^2 := by
  refine (Finset.card_le_card fun x hx => ?_).trans (CompactReplacementWeights.card_ball_le y r)
  obtain ⟨z, hz, h⟩ := Compact.mem_nbhd.mp hx
  rw [Finset.mem_singleton.mp hz, dist_comm] at h
  exact CompactReplacementWeights.mem_ball_of_dist h

/-- The window at level `i` of the tested sites: the neighbourhood of radius `k` of their
descendants. -/
@[expose] noncomputable def window (hs : s.Valid) (i : Fin (s.J+1)) {t : ℕ}
    (levels : Fin t → Fin (s.J+1)) (sites : ∀ h, s.LevelSite true (levels h)) (k : ℕ) :
    Finset (s.LevelSite true i) :=
  letI := s.levelNeZero hs true i
  Finset.univ.biUnion fun h =>
    Compact.neighbourhood (descendants s hs true i (levels h) {sites h}) k

/-- The neighbourhood of one descendant lies in the window. -/
theorem near_subset_window (i : Fin (s.J+1)) {t : ℕ} (levels : Fin t → Fin (s.J+1))
    (sites : ∀ h, s.LevelSite true (levels h)) (k : ℕ) (h : Fin t)
    (y : s.LevelSite true i) (hy : y ∈ descendants s hs true i (levels h) {sites h}) :
    letI := s.levelNeZero hs true i
    Compact.neighbourhood {y} k ⊆ window hs i levels sites k := by
  have _ := s.levelNeZero hs true i
  intro x hx
  obtain ⟨z, hz, hd⟩ := Compact.mem_nbhd.mp hx
  rw [Finset.mem_singleton.mp hz] at hd
  exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, Compact.mem_nbhd.mpr ⟨y, hy, hd⟩⟩

theorem block_near_subset_window (i : Fin (s.J+1)) {t : ℕ} (levels : Fin t → Fin (s.J+1))
    (sites : ∀ h, s.LevelSite true (levels h)) (k : ℕ) (h : Fin t) :
    letI := s.levelNeZero hs true i
    Compact.neighbourhood (descendants s hs true i (levels h) {sites h}) k ⊆
      window hs i levels sites k := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, hx⟩

theorem window_nonempty (i : Fin (s.J+1)) {t : ℕ} (ht : 0 < t)
    (levels : Fin t → Fin (s.J+1)) (hle : ∀ h, i ≤ levels h)
    (sites : ∀ h, s.LevelSite true (levels h)) (k : ℕ) :
    (window hs i levels sites k).Nonempty := by
  have _ := s.levelNeZero hs true i
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (block_card_pos (hs := hs) (hle ⟨0, ht⟩) (sites ⟨0, ht⟩))
  refine ⟨y, block_near_subset_window i levels sites k ⟨0, ht⟩ (Compact.mem_nbhd.mpr
    ⟨y, hy, ?_⟩)⟩
  rw [(dist_zero_iff _ _).mpr rfl]
  exact Nat.zero_le _

/-- A point of the projected window is within `k` of the projected tested sites. -/
theorem near_windowAtEnd (i : Fin (s.J+1)) {t : ℕ} (levels : Fin t → Fin (s.J+1))
    (hle : ∀ h, i ≤ levels h) (sites : ∀ h, s.LevelSite true (levels h)) (k : ℕ)
    (y : s.LevelSite true (Fin.last s.J))
    (hy : y ∈ (window hs i levels sites k).image (Cal.ancestor s true i (Fin.last s.J))) :
    ∃ u ∈ windowAtEnd levels sites, siteDist y u ≤ k := by
  have _ := s.levelNeZero hs true i
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨h, -, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨v, hv, hd⟩ := Compact.mem_nbhd.mp hw
  refine ⟨Cal.ancestor s true (levels h) (Fin.last s.J) (sites h),
    Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩, ?_⟩
  have h1 := siteDist_ancestor_le hs (Fin.le_last i) w v
  have h2 : Cal.ancestor s true i (levels h) v = sites h :=
    Finset.mem_singleton.mp (Finset.mem_filter.mp hv).2
  rw [← ancestor_comp hs (hle h) (Fin.le_last _) v, h2] at h1
  exact h1.trans hd

/-- The windows of a family with bounded projections have bounded projections. -/
theorem window_bounds (i : Fin (s.J+1)) {t m : ℕ} (ht : 0 < t)
    (levels : Fin t → Fin (s.J+1)) (hle : ∀ h, i ≤ levels h)
    (sites : Fin m → ∀ h, s.LevelSite true (levels h)) {diam mult : ℕ}
    (hW : WindowBounds hs true levels sites diam mult) (k : ℕ) :
    letI A := fun z => (window hs i levels (sites z) k).image
      (Cal.ancestor s true i (Fin.last s.J))
    (∀ z, (window hs i levels (sites z) k).Nonempty ∧ setDiameter (A z) ≤ diam + 2*k) ∧
      ∀ y : s.LevelSite true (Fin.last s.J),
        (Finset.univ.filter fun z => y ∈ A z).card ≤ (2*k+1)^2 * mult := by
  have _ := s.levelNeZero hs true (Fin.last s.J : Fin (s.J+1))
  refine ⟨fun z => ⟨window_nonempty i ht levels hle _ k, ?_⟩, fun y => ?_⟩
  · refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    obtain ⟨x', hx', h1⟩ := near_windowAtEnd i levels hle _ k x hx
    obtain ⟨y', hy', h2⟩ := near_windowAtEnd i levels hle _ k y hy
    have h3 : siteDist x' y' ≤ diam :=
      ((Finset.le_sup (f := fun y => siteDist x' y) hy').trans
        (Finset.le_sup (f := fun x => (windowAtEnd levels (sites z)).sup fun y => siteDist x y)
          hx')).trans (hW.1 z)
    have h4 := dist_triangle x x' y
    have h5 := dist_triangle x' y' y
    rw [dist_comm y' y] at h5
    omega
  · have h : (Finset.univ.filter fun z => y ∈ (window hs i levels (sites z) k).image
          (Cal.ancestor s true i (Fin.last s.J))) ⊆
        (Compact.ball y k).biUnion fun u =>
          Finset.univ.filter fun z => u ∈ windowAtEnd levels (sites z) := by
      intro z hz
      obtain ⟨u, hu, hd⟩ := near_windowAtEnd i levels hle _ k y (Finset.mem_filter.mp hz).2
      exact Finset.mem_biUnion.mpr ⟨u, CompactReplacementWeights.mem_ball_of_dist hd,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ mult fun u _ => hW.2 u).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (CompactReplacementWeights.card_ball_le y k)

end SigmaModel.CalTestsLimit
