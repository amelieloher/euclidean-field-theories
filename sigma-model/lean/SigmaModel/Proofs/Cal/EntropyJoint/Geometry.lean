module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Proofs.Tilt.PathGain.Ancestors
public import SigmaModel.Proofs.Ends.Weights.Compare
public import SigmaModel.Proofs.Ends.Geometry

/-!
# Windows on the reference grids, for CalEntropyJoint

For `CalEntropyJoint` (P2:L4815: "Fixed enlargements preserve bounded diameter and
multiplicity"). On the reference grids the ancestor of a site is the quotient of its coordinates
by a power of `L`: ancestors compose, are surjective and do not increase distances. Families of
windows on several levels are measured through their projection to the last level.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Hist
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.CalEntropyJoint

noncomputable section

variable {s : Schedule}

theorem sideAt_reference {l m : Fin (s.J+1)} (h : l ≤ m) :
    s.sideAt true l = s.L ^ (m.val - l.val) * s.sideAt true m := by
  have h1 : l.val ≤ m.val := h
  have h2 := m.isLt
  have he : s.J - l.val = (m.val - l.val) + (s.J - m.val) := by omega
  change referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - l.val) =
    s.L ^ (m.val - l.val) * (referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J - m.val))
  rw [he, pow_add]
  ring

private theorem quot_val (hs : s.Valid) {l m : Fin (s.J+1)} (h : l ≤ m)
    (a : ZMod (s.sideAt true l)) :
    (((a.val / s.L ^ (m.val - l.val) : ℕ) : ZMod (s.sideAt true m))).val =
      a.val / s.L ^ (m.val - l.val) := by
  have := s.levelNeZero hs true l
  refine ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul ?_)
  exact (ZMod.val_lt a).trans_eq (sideAt_reference h)

theorem ancestor_self (hs : s.Valid) (l : Fin (s.J+1)) (x : s.LevelSite true l) :
    Cal.ancestor s true l l x = x := by
  have := s.levelNeZero hs true l
  unfold Cal.ancestor
  simp

theorem ancestor_comp (hs : s.Valid) {l m p : Fin (s.J+1)} (h1 : l ≤ m) (h2 : m ≤ p)
    (x : s.LevelSite true l) :
    Cal.ancestor s true m p (Cal.ancestor s true l m x) = Cal.ancestor s true l p x := by
  have h1' : l.val ≤ m.val := h1
  have h2' : m.val ≤ p.val := h2
  have he : p.val - l.val = (m.val - l.val) + (p.val - m.val) := by omega
  rw [TiltPathGain.ancestor_reference s l m h1, TiltPathGain.ancestor_reference s m p h2,
    TiltPathGain.ancestor_reference s l p (h1.trans h2)]
  dsimp only
  rw [quot_val hs h1, quot_val hs h1, he, pow_add, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul]

theorem ancestor_surjective (hs : s.Valid) {l m : Fin (s.J+1)} (h : l ≤ m) :
    Function.Surjective (Cal.ancestor s true l m) := by
  intro y
  have := s.levelNeZero hs true l
  have := s.levelNeZero hs true m
  have hL : 0 < s.L := (Nat.zero_lt_succ 1).trans_le hs.2.1
  have hd : 0 < s.L ^ (m.val - l.val) := pow_pos hL _
  have hlt : ∀ a : ZMod (s.sideAt true m),
      s.L ^ (m.val - l.val) * a.val < s.sideAt true l := fun a =>
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hd).trans_eq (sideAt_reference h).symm
  refine ⟨(((s.L ^ (m.val - l.val) * y.1.val : ℕ) : ZMod (s.sideAt true l)),
    ((s.L ^ (m.val - l.val) * y.2.val : ℕ) : ZMod (s.sideAt true l))), ?_⟩
  rw [TiltPathGain.ancestor_reference s l m h]
  dsimp only
  rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _),
    Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

private theorem quot_dist {f N d : ℕ} [NeZero f] [NeZero N] (hf : f = d * N) (hd : 0 < d)
    (a b : ZMod f) :
    ((((a.val / d : ℕ) : ZMod N)) - ((b.val / d : ℕ) : ZMod N)).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs := by
  set k := (a - b).valMinAbs with hk
  set r := b.val % d with hr
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : d * (b.val / d) + r = b.val := Nat.div_add_mod _ _
  have ha : (((d : ℤ) * (b.val / d : ℕ) + ((r : ℤ) + k) : ℤ) : ZMod f) = a := by
    have e : ((d : ℤ) * (b.val / d : ℕ) + ((r : ℤ) + k)) = (b.val : ℤ) + k := by
      rw [← add_assoc]
      exact_mod_cast congrArg (fun t : ℕ => (t : ℤ) + k) hb
    rw [e, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hk, ZMod.coe_valMinAbs]
    abel
  have h := TiltPathGain.quotient_intCast hf hN hd ((b.val / d : ℕ) : ℤ) ((r : ℤ) + k)
  rw [ha] at h
  have hsub : ((a.val / d : ℕ) : ZMod N) - ((b.val / d : ℕ) : ZMod N) =
      (((( r : ℤ) + k) / (d : ℤ) : ℤ) : ZMod N) := by
    rw [h, Int.cast_add, Int.cast_natCast]
    abel
  rw [hsub]
  refine (ZMod.natAbs_min_of_le_div_two N _ (((r : ℤ) + k) / (d : ℤ))
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)).trans ?_
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hrd : (r : ℤ) < d := by exact_mod_cast Nat.mod_lt _ hd
  have h1 : ((r : ℤ) + k) / (d : ℤ) ≤ (k.natAbs : ℤ) := by
    refine Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hd').mpr ?_)
    have : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
    nlinarith [mul_nonneg (Int.natCast_nonneg k.natAbs) (show (0 : ℤ) ≤ d - 1 by omega)]
  have h2 : -(k.natAbs : ℤ) ≤ ((r : ℤ) + k) / (d : ℤ) := by
    refine (Int.le_ediv_iff_mul_le hd').mpr ?_
    have : -(k.natAbs : ℤ) ≤ k := by omega
    nlinarith [mul_nonneg (Int.natCast_nonneg k.natAbs) (show (0 : ℤ) ≤ d - 1 by omega)]
  omega

theorem siteDist_ancestor_le (hs : s.Valid) {l m : Fin (s.J+1)} (h : l ≤ m)
    (x y : s.LevelSite true l) :
    siteDist (Cal.ancestor s true l m x) (Cal.ancestor s true l m y) ≤ siteDist x y := by
  have := s.levelNeZero hs true l
  have := s.levelNeZero hs true m
  have hL : 0 < s.L := (Nat.zero_lt_succ 1).trans_le hs.2.1
  have hd : 0 < s.L ^ (m.val - l.val) := pow_pos hL _
  rw [TiltPathGain.ancestor_reference s l m h, TiltPathGain.ancestor_reference s l m h]
  exact Nat.add_le_add (quot_dist (sideAt_reference h) hd _ _)
    (quot_dist (sideAt_reference h) hd _ _)

/-- The sites of the last level. -/
abbrev End (s : Schedule) := s.LevelSite true (Fin.last s.J)

/-- A window on every level. -/
abbrev Windows (s : Schedule) := (l : Fin (s.J+1)) → Finset (s.LevelSite true l)

/-- The projection to the last level. -/
def top (s : Schedule) (l : Fin (s.J+1)) : s.LevelSite true l → End s :=
  Cal.ancestor s true l (Fin.last s.J)

def proj (W : Windows s) : Finset (End s) :=
  Finset.univ.biUnion fun l => (W l).image (top s l)

theorem mem_proj {W : Windows s} {y : End s} : y ∈ proj W ↔ ∃ l, ∃ x ∈ W l, top s l x = y := by
  simp [proj]

theorem image_subset_proj (W : Windows s) (l : Fin (s.J+1)) : (W l).image (top s l) ⊆ proj W :=
  Finset.subset_biUnion_of_mem (fun l => (W l).image (top s l)) (Finset.mem_univ l)

/-- Nonempty projections of bounded diameter and multiplicity, as in `JointWindows.valid`. -/
def Good (diam mult : ℕ) {m : ℕ} (W : Fin m → Windows s) : Prop :=
  (∀ a, (proj (W a)).Nonempty ∧ setDiameter (proj (W a)) ≤ diam) ∧
    ∀ y : End s, (Finset.univ.filter fun a => y ∈ proj (W a)).card ≤ mult

variable (hs : s.Valid)

/-- Enlarging the projections by a fixed radius keeps the two bounds, P2:L4815. -/
theorem good_enlarge {diam mult m R : ℕ} {W W' : Fin m → Windows s}
    [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)))] (hW : Good diam mult W)
    (hne : ∀ a, (proj (W' a)).Nonempty)
    (hsub : ∀ a, ∀ y ∈ proj (W' a), ∃ z ∈ proj (W a), siteDist y z ≤ R) :
    Good (diam + 2*R) ((2*R+1)^2 * mult) W' := by
  refine ⟨fun a => ⟨hne a, ?_⟩, fun y => ?_⟩
  · refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    obtain ⟨x', hx', h1⟩ := hsub a x hx
    obtain ⟨y', hy', h2⟩ := hsub a y hy
    have h3 : siteDist x' y' ≤ diam :=
      ((Finset.le_sup (f := fun y => siteDist x' y) hy').trans
        (Finset.le_sup (f := fun x => (proj (W a)).sup fun y => siteDist x y) hx')).trans
        (hW.1 a).2
    have h4 := dist_triangle x x' y
    have h5 := dist_triangle x' y' y
    rw [dist_comm y' y] at h5
    omega
  · have h : (Finset.univ.filter fun a => y ∈ proj (W' a)) ⊆
        (ball y R).biUnion fun z => Finset.univ.filter fun a => z ∈ proj (W a) := by
      intro a ha
      obtain ⟨z, hz, hd⟩ := hsub a y (Finset.mem_filter.mp ha).2
      exact Finset.mem_biUnion.mpr ⟨z, CompactReplacementWeights.mem_ball_of_dist hd,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
    refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ mult fun z _ => hW.2 z).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (CompactReplacementWeights.card_ball_le y R)

include hs

/-- The input window of a transition is near the projection of its output window. -/
theorem top_inputWindow (tr : Transition s) (A : Finset (s.LevelSite true tr.target)) (R : ℕ)
    (w : s.LevelSite true tr.source) (hw : w ∈ tr.inputWindow hs true A R) :
    ∃ v ∈ A, siteDist (top s tr.source w) (top s tr.target v) ≤ R := by
  have := s.levelNeZero hs true tr.coarse
  have := s.levelNeZero hs true tr.source
  have h1 : tr.source ≤ tr.coarse := le_max_left _ _
  have h2 : tr.target ≤ tr.coarse := le_max_right _ _
  have h3 : tr.coarse ≤ Fin.last s.J := Fin.le_last _
  unfold Transition.inputWindow Cal.descendants at hw
  obtain ⟨y, hy, hd⟩ := Compact.mem_nbhd.mp (Finset.mem_filter.mp hw).2
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨v, hv, ?_⟩
  have h := (siteDist_ancestor_le hs h3 _ _).trans hd
  rwa [ancestor_comp hs h1 h3, ancestor_comp hs h2 h3] at h

theorem inputWindow_nonempty (tr : Transition s) (A : Finset (s.LevelSite true tr.target))
    (R : ℕ) (hA : A.Nonempty) : (tr.inputWindow hs true A R).Nonempty := by
  have := s.levelNeZero hs true tr.coarse
  have := s.levelNeZero hs true tr.source
  have h1 : tr.source ≤ tr.coarse := le_max_left _ _
  obtain ⟨v, hv⟩ := hA
  obtain ⟨w, hw⟩ := ancestor_surjective hs h1 (Cal.ancestor s true tr.target tr.coarse v)
  refine ⟨w, ?_⟩
  unfold Transition.inputWindow Cal.descendants
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Compact.mem_nbhd.mpr ?_⟩
  refine ⟨_, Finset.mem_image_of_mem _ hv, ?_⟩
  rw [hw, (dist_zero_iff _ _).mpr rfl]
  exact Nat.zero_le _

/-- The window `W l` filled to a nonempty one with the same projection bounds. -/
def fill (W : Windows s) (l : Fin (s.J+1)) : Finset (s.LevelSite true l) :=
  letI := s.levelNeZero hs true l
  Finset.univ.filter fun x => top s l x ∈ proj W

theorem subset_fill (W : Windows s) (l : Fin (s.J+1)) : W l ⊆ fill hs W l := by
  intro x hx
  have := s.levelNeZero hs true l
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    image_subset_proj W l (Finset.mem_image_of_mem _ hx)⟩

theorem top_fill (W : Windows s) (l : Fin (s.J+1)) (x : s.LevelSite true l)
    (hx : x ∈ fill hs W l) : top s l x ∈ proj W :=
  (Finset.mem_filter.mp hx).2

theorem fill_nonempty (W : Windows s) (l : Fin (s.J+1)) (h : (proj W).Nonempty) :
    (fill hs W l).Nonempty := by
  obtain ⟨y, hy⟩ := h
  have := s.levelNeZero hs true l
  obtain ⟨x, hx⟩ := ancestor_surjective hs (Fin.le_last l) y
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change Cal.ancestor s true l (Fin.last s.J) x ∈ proj W
  rwa [hx]

omit hs in
/-- Nonempty output windows inside the projections are admissible for a transition. -/
theorem fill_valid (tr : Transition s) {diam mult m : ℕ} {W : Fin m → Windows s}
    (hW : Good diam mult W) (A : Fin m → Finset (s.LevelSite true tr.target))
    (hne : ∀ a, (A a).Nonempty) (hsub : ∀ a, ∀ x ∈ A a, top s tr.target x ∈ proj (W a)) :
    tr.windowsValid true A diam mult := by
  have h : ∀ a, (A a).image (Cal.ancestor s true tr.target (Fin.last s.J)) ⊆ proj (W a) := by
    intro a y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hsub a x hx
  refine ⟨fun a => ⟨hne a, ?_⟩, fun y => ?_⟩
  · refine le_trans ?_ (hW.1 a).2
    refine Finset.sup_le fun x hx => ?_
    refine le_trans ?_ (Finset.le_sup (f := fun x => (proj (W a)).sup fun y => siteDist x y)
      (h a hx))
    exact Finset.sup_mono (h a)
  · refine (Finset.card_le_card fun a ha => ?_).trans (hW.2 y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

end

end SigmaModel.CalEntropyJoint
