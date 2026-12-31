module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Disjoint
public import SigmaModel.Defs.Gap.Rectangles
import Mathlib.Tactic.Positivity

/-!
# The pieces on the torus (towards `GapRingEntropyStep`)

P2:L5848–5851. Integer coordinates around a rectangle `D` with `D.longest + 4 r ≤ w` embed
injectively in the torus, and rectangles of the torus are images of integer boxes.
-/

public section

namespace SigmaModel.GapRingEntropyStep

open Gap Shape

variable {w : ℕ}

/-- The site at integer coordinates from the origin `o`. -/
@[expose] def emb (o : Site w w) (p : ℤ × ℤ) : Site w w := o + ((p.1 : ZMod w), (p.2 : ZMod w))

theorem rectangle_sites_emb (o : Site w w) (x0 y0 : ℤ) (n1 n2 : ℕ) :
    (Rectangle.mk (emb o (x0, y0)) n1 n2).sites =
      (box x0 (x0 + n1) y0 (y0 + n2)).image (emb o) := by
  ext z
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range, mem_box]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    refine ⟨(x0 + a.1, y0 + a.2), by omega, ?_⟩
    simp [emb, add_assoc, Prod.mk_add_mk]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨((p.1 - x0).toNat, (p.2 - y0).toNat), by omega, ?_⟩
    have h1 : (((p.1 - x0).toNat : ℕ) : ZMod w) = (p.1 : ZMod w) - (x0 : ZMod w) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
    have h2 : (((p.2 - y0).toNat : ℕ) : ZMod w) = (p.2 : ZMod w) - (y0 : ZMod w) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
    simp only [emb, h1, h2, add_assoc, Prod.mk_add_mk, add_sub_cancel]

/-- A site near `emb o p` has integer coordinates near `p`. -/
theorem exists_near (o : Site w w) (p : ℤ × ℤ) (y : Site w w) {δ : ℕ}
    (h : siteDist (emb o p) y < δ) :
    ∃ p' : ℤ × ℤ, emb o p' = y ∧ (p'.1 - p.1).natAbs + (p'.2 - p.2).natAbs < δ := by
  set d := y - emb o p with hd
  refine ⟨(p.1 + d.1.valMinAbs, p.2 + d.2.valMinAbs), ?_, ?_⟩
  · have : emb o (p.1 + d.1.valMinAbs, p.2 + d.2.valMinAbs) = emb o p + d := by
      simp only [emb, Int.cast_add, ZMod.coe_valMinAbs, add_assoc]
      rfl
    rw [this, hd]
    abel
  · have hs : siteDist (emb o p) y = d.1.valMinAbs.natAbs + d.2.valMinAbs.natAbs := by
      unfold siteDist
      have e1 : (emb o p).1 - y.1 = -d.1 := by rw [hd, Prod.fst_sub, neg_sub]
      have e2 : (emb o p).2 - y.2 = -d.2 := by rw [hd, Prod.snd_sub, neg_sub]
      rw [e1, e2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
    simp only [add_sub_cancel_left]
    omega

/-- `emb` is injective on a window of size at most the period. -/
theorem emb_injOn (o : Site w w) (x0 y0 : ℤ) :
    Set.InjOn (emb o) (box x0 (x0 + w) y0 (y0 + w)) := by
  intro p hp p' hp' h
  rw [Finset.mem_coe, mem_box] at hp hp'
  have h' := add_left_cancel h
  rw [Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  have h1 := Int.eq_zero_of_abs_lt_dvd h'.1 (by rw [abs_lt]; omega)
  have h2 := Int.eq_zero_of_abs_lt_dvd h'.2 (by rw [abs_lt]; omega)
  exact Prod.ext (by omega) (by omega)

/-- The shape of the pieces around `D`. -/
@[expose] def shapeOf (D : Rectangle w) (r k lam : ℕ) : Shape := ⟨D.width, D.height, r, k, lam⟩

/-- The sizes for which the pieces fit around `D` in one period. -/
structure Fits (D : Rectangle w) (r k lam : ℕ) : Prop where
  valid : D.valid
  fit : D.longest + 4 * r ≤ w
  k_pos : 1 ≤ k
  k_le : 400 * k ≤ r
  lam_pos : 1 ≤ lam

namespace Fits

variable {D : Rectangle w} {r k lam : ℕ} (F : Fits D r k lam)

include F

theorem good : (shapeOf D r k lam).Good :=
  ⟨Int.natCast_pos.mpr F.valid.1, Int.natCast_pos.mpr F.valid.2.1,
    show (1 : ℤ) ≤ (k : ℤ) by exact_mod_cast F.k_pos,
    show (400 : ℤ) * (k : ℤ) ≤ (r : ℤ) by exact_mod_cast F.k_le, F.lam_pos⟩

theorem expBox_subset_window {t : ℤ} (ht : t ≤ r) :
    (shapeOf D r k lam).expBox t ⊆ box (-(r : ℤ)) (-r + w) (-r) (-r + w) := by
  intro p hp
  have h1 : D.width ≤ D.longest := le_max_left _ _
  have h2 : D.height ≤ D.longest := le_max_right _ _
  have := F.fit
  rw [mem_expBox] at hp
  change (-t ≤ p.1 ∧ p.1 < (D.width : ℤ) + t) ∧ (-t ≤ p.2 ∧ p.2 < (D.height : ℤ) + t) at hp
  rw [mem_box]
  omega

theorem disjoint_image {A B : Finset (ℤ × ℤ)} (hA : A ⊆ (shapeOf D r k lam).expBox r)
    (hB : B ⊆ (shapeOf D r k lam).expBox r) (h : Disjoint A B) :
    Disjoint (A.image (emb D.origin)) (B.image (emb D.origin)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p', hp', he⟩ := Finset.mem_image.mp hz'
  have hw := F.expBox_subset_window (t := r) le_rfl
  have := emb_injOn D.origin (-r) (-r) (hw (hB hp')) (hw (hA hp)) he
  exact Finset.disjoint_left.mp h hp (this ▸ hp')

theorem mem_of_mem_image {p : ℤ × ℤ} {A : Finset (ℤ × ℤ)}
    (hp : p ∈ (shapeOf D r k lam).expBox r) (hA : A ⊆ (shapeOf D r k lam).expBox r)
    (h : emb D.origin p ∈ A.image (emb D.origin)) : p ∈ A := by
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
  have hw := F.expBox_subset_window (t := r) le_rfl
  have := emb_injOn D.origin (-r) (-r) (hw (hA hb)) (hw hp) he
  exact this ▸ hb

omit F in
theorem expBox_mono {t t' : ℤ} (h : t ≤ t') :
    (shapeOf D r k lam).expBox t ⊆ (shapeOf D r k lam).expBox t' := by
  intro p hp
  rw [mem_expBox] at hp ⊢
  omega

omit F in
theorem expand_sites (t : ℕ) :
    (D.expand t).sites = ((shapeOf D r k lam).expBox t).image (emb D.origin) := by
  have e : D.expand t = Rectangle.mk (emb D.origin (-(t : ℤ), -(t : ℤ)))
      (D.width + 2 * t) (D.height + 2 * t) := by
    unfold Rectangle.expand
    congr 1
    simp only [emb, Int.cast_neg, Int.cast_natCast]
    rw [sub_eq_add_neg, Prod.neg_mk]
  rw [e, rectangle_sites_emb]
  congr 1
  change box _ _ _ _ = box (-(t : ℤ)) ((D.width : ℤ) + t) (-(t : ℤ)) ((D.height : ℤ) + t)
  push_cast
  congr 1 <;> ring

omit F in
theorem sites_eq : D.sites = ((shapeOf D r k lam).expBox 0).image (emb D.origin) := by
  have h := expand_sites (D := D) (r := r) (k := k) (lam := lam) 0
  have e : D.expand 0 = D := by
    unfold Rectangle.expand
    cases D
    simp
  rwa [e, Nat.cast_zero] at h

/-- Sites inside `D.expand r` and off `D` avoid the prescriptions. -/
theorem disjoint_prescribed {S T : Finset (Site w w)} (hS : S ⊆ D.sites)
    (hT : Disjoint T (D.expand r).sites) {A : Finset (ℤ × ℤ)}
    (hA : A ⊆ (shapeOf D r k lam).expBox r)
    (hA0 : Disjoint A ((shapeOf D r k lam).expBox 0)) :
    Disjoint (A.image (emb D.origin)) (S ∪ T) := by
  rw [Finset.disjoint_union_right]
  constructor
  · exact (F.disjoint_image hA (expBox_mono (by positivity)) hA0).mono_right
      (hS.trans_eq (sites_eq (r := r) (k := k) (lam := lam)))
  · refine (hT.mono_right ?_).symm
    rw [expand_sites (r := r) (k := k) (lam := lam) r]
    exact Finset.image_subset_image hA

/-- The free block, the ring sites and the read strips of a piece, on the torus. -/
theorem piece_subset (i : (shapeOf D r k lam).Index) :
    (shapeOf D r k lam).blockZ i ⊆ (shapeOf D r k lam).expBox r ∧
      (shapeOf D r k lam).readZ i ⊆ (shapeOf D r k lam).expBox r ∧
      (shapeOf D r k lam).ringZ i ⊆ (shapeOf D r k lam).expBox r := by
  have hg := F.good
  have h1 := (blockZ_subset_winZ hg i).trans (winZ_subset_expBox hg i)
  exact ⟨h1, (readZ_subset_winZ hg i).trans (winZ_subset_expBox hg i),
    (ringZ_subset_blockZ hg i).trans h1⟩

end Fits

end SigmaModel.GapRingEntropyStep
