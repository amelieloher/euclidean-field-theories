module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Square windows on the torus and the clamped field, for `DelLocalIncrement` (P2:L4476)

The estimate needs the chords only in a window. A configuration is extended from a window to
the whole torus by composing with a one-Lipschitz map of each coordinate which is the identity
in the window (`clamp`); the chords of the result are chords of the window.
-/

public section

namespace SigmaModel.DelLocalIncrement

open Compact

variable {R : ℕ} [NeZero R]

theorem natAbs_valMinAbs_intCast_le (t : ℤ) : (t : ZMod R).valMinAbs.natAbs ≤ t.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ _ (by rw [ZMod.coe_valMinAbs])
    (ZMod.natAbs_valMinAbs_le _)

theorem valMinAbs_intCast_of_lt {t : ℤ} (h : 2*t.natAbs < R) : (t : ZMod R).valMinAbs = t :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ⟨by omega, by omega⟩⟩

theorem mem_ball_iff {o x : Site R R} {r : ℕ} :
    x ∈ Compact.ball o r ↔
      (x.1-o.1).valMinAbs.natAbs ≤ r ∧ (x.2-o.2).valMinAbs.natAbs ≤ r := by
  unfold Compact.ball SigmaModel.square
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
    have key (a : ZMod R) (j : ℕ) (hj : j < 2*r+1) :
        (a - (r : ZMod R) + (j : ZMod R) - a).valMinAbs.natAbs ≤ r := by
      have he : a - (r : ZMod R) + (j : ZMod R) - a = (((j : ℤ) - r : ℤ) : ZMod R) := by
        push_cast; ring
      rw [he]
      exact (natAbs_valMinAbs_intCast_le _).trans (by omega)
    exact ⟨key o.1 k.1 hk.1, key o.2 k.2 hk.2⟩
  · rintro ⟨h1, h2⟩
    have key (a b : ZMod R) (h : (b-a).valMinAbs.natAbs ≤ r) :
        ((b-a).valMinAbs + r).toNat < 2*r+1 ∧
          a - (r : ZMod R) + ((((b-a).valMinAbs + r).toNat : ℕ) : ZMod R) = b := by
      refine ⟨by omega, ?_⟩
      have he : ((((b-a).valMinAbs + r).toNat : ℕ) : ZMod R) = (b-a) + r := by
        rw [← Int.cast_natCast (R := ZMod R), Int.toNat_of_nonneg (by omega), Int.cast_add,
          ZMod.coe_valMinAbs, Int.cast_natCast]
      rw [he]; ring
    refine ⟨(((x.1-o.1).valMinAbs + r).toNat, ((x.2-o.2).valMinAbs + r).toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(key _ _ h1).1, (key _ _ h2).1⟩
    · exact Prod.ext (key _ _ h1).2 (key _ _ h2).2

theorem mem_ball_mono {o x : Site R R} {r s : ℕ} (h : x ∈ Compact.ball o r) (hrs : r ≤ s) :
    x ∈ Compact.ball o s := by
  rw [mem_ball_iff] at h ⊢
  exact ⟨h.1.trans hrs, h.2.trans hrs⟩

theorem mem_ball_of_siteDist {o x y : Site R R} {r s : ℕ} (h : x ∈ Compact.ball o r)
    (hd : siteDist x y ≤ s) : y ∈ Compact.ball o (r+s) := by
  rw [mem_ball_iff] at h ⊢
  have key (a b c : ZMod R) (h1 : (b-a).valMinAbs.natAbs ≤ r)
      (h2 : (b-c).valMinAbs.natAbs ≤ s) : (c-a).valMinAbs.natAbs ≤ r+s := by
    have he : c - a = (b-a) + -(b-c) := by ring
    rw [he]
    refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    rw [ZMod.natAbs_valMinAbs_neg]
    omega
  unfold siteDist at hd
  exact ⟨key o.1 x.1 y.1 h.1 (by omega), key o.2 x.2 y.2 h.2 (by omega)⟩

theorem siteDist_tip_le (e : Bond R) : siteDist e.1 e.tip ≤ 1 := by
  have h1 : (1 : ZMod R).valMinAbs.natAbs ≤ 1 := by
    simpa using natAbs_valMinAbs_intCast_le (R := R) 1
  obtain ⟨x, a⟩ := e
  fin_cases a <;> simpa [siteDist, Bond.tip, step] using h1

omit [NeZero R] in
theorem siteDist_symm (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

theorem tip_mem_ball {o : Site R R} {r : ℕ} {e : Bond R} (h : e.1 ∈ Compact.ball o r) :
    e.tip ∈ Compact.ball o (r+1) :=
  mem_ball_of_siteDist h (siteDist_tip_le e)

theorem base_mem_ball {o : Site R R} {r : ℕ} {e : Bond R} (h : e.tip ∈ Compact.ball o r) :
    e.1 ∈ Compact.ball o (r+1) :=
  mem_ball_of_siteDist h ((siteDist_symm _ _).trans_le (siteDist_tip_le e))

theorem neighbourhood_ball_subset (o : Site R R) (r s : ℕ) :
    Compact.neighbourhood (Compact.ball o r) s ⊆ Compact.ball o (r+s) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  exact mem_ball_of_siteDist hy ((siteDist_symm _ _).trans_le hxy)

omit [NeZero R] in
theorem card_ball_le (o : Site R R) (r : ℕ) : (Compact.ball o r).card ≤ (2*r+1)^2 := by
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, sq]

/-- One-Lipschitz, the identity on `[-W, W]`, with values there and zero beyond `2W`. -/
private def tent (W a : ℤ) : ℤ := max 0 (min a (2*W-a)) + min 0 (max a (-2*W-a))

private def fold (W : ℕ) (d : ZMod R) : ZMod R := (tent W d.valMinAbs : ℤ)

private theorem fold_step {W : ℕ} (hR : 4*W+4 ≤ R) (d : ZMod R) :
    ∃ δ : ℤ, δ.natAbs ≤ 1 ∧ fold W (d+1) = fold W d + (δ : ZMod R) := by
  have hmem := d.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at hmem
  have hd : d + 1 = ((d.valMinAbs+1 : ℤ) : ZMod R) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one]
  by_cases h : (d.valMinAbs+1)*2 ≤ R
  · have he : (d+1).valMinAbs = d.valMinAbs+1 :=
      (ZMod.valMinAbs_spec _ _).mpr ⟨hd, ⟨by omega, h⟩⟩
    refine ⟨tent W (d.valMinAbs+1) - tent W d.valMinAbs, by unfold tent; omega, ?_⟩
    unfold fold
    rw [he, Int.cast_sub]
    ring
  · have he : (d+1).valMinAbs = d.valMinAbs+1-R := by
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, ⟨by omega, by omega⟩⟩
      rw [hd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
    have h1 : tent W (d.valMinAbs+1-R) = 0 := by unfold tent; omega
    have h2 : tent W d.valMinAbs = 0 := by unfold tent; omega
    refine ⟨0, by simp, ?_⟩
    unfold fold
    rw [he, h1, h2]
    simp

/-- A map of the torus into the window of radius `W` about `o`, the identity there. -/
def clamp (o : Site R R) (W : ℕ) (x : Site R R) : Site R R :=
  (o.1 + fold W (x.1-o.1), o.2 + fold W (x.2-o.2))

theorem clamp_mem (o : Site R R) (W : ℕ) (x : Site R R) : clamp o W x ∈ Compact.ball o W := by
  have key (d : ZMod R) : (fold W d).valMinAbs.natAbs ≤ W :=
    (natAbs_valMinAbs_intCast_le _).trans (by unfold tent; omega)
  rw [mem_ball_iff]
  simp only [clamp, add_sub_cancel_left]
  exact ⟨key _, key _⟩

theorem clamp_of_mem {o x : Site R R} {W : ℕ} (h : x ∈ Compact.ball o W) : clamp o W x = x := by
  have key (d : ZMod R) (hd : d.valMinAbs.natAbs ≤ W) : fold W d = d := by
    have he : tent W d.valMinAbs = d.valMinAbs := by unfold tent; omega
    unfold fold
    rw [he, ZMod.coe_valMinAbs]
  rw [mem_ball_iff] at h
  refine Prod.ext ?_ ?_
  · change o.1 + fold W (x.1-o.1) = x.1
    rw [key _ h.1]; ring
  · change o.2 + fold W (x.2-o.2) = x.2
    rw [key _ h.2]; ring

private theorem clamp_add_step {o : Site R R} {W : ℕ} (hR : 4*W+4 ≤ R) (x : Site R R)
    (a : Fin 2) : ∃ δ : ℤ, δ.natAbs ≤ 1 ∧
      clamp o W (x + step R R a) = clamp o W x + δ • step R R a := by
  fin_cases a
  · obtain ⟨δ, h1, h2⟩ := fold_step hR (x.1-o.1)
    refine ⟨δ, h1, Prod.ext ?_ ?_⟩
    · have he : x.1 + 1 - o.1 = x.1 - o.1 + 1 := by ring
      simp [clamp, step, he, h2, add_assoc]
    · simp [clamp, step]
  · obtain ⟨δ, h1, h2⟩ := fold_step hR (x.2-o.2)
    refine ⟨δ, h1, Prod.ext ?_ ?_⟩
    · simp [clamp, step]
    · have he : x.2 + 1 - o.2 = x.2 - o.2 + 1 := by ring
      simp [clamp, step, he, h2, add_assoc]

/-- The chords of the clamped field are chords with base in the window, or zero. -/
theorem chord_clamp_le {n W : ℕ} (hR : 4*W+4 ≤ R) {o : Site R R} {q : Config (Site R R) n}
    {c : ℝ} (hc : 0 ≤ c) (hq : ∀ e : Bond R, e.1 ∈ Compact.ball o W → chord q e ≤ c)
    (e : Bond R) : chord (fun x => q (clamp o W x)) e ≤ c := by
  obtain ⟨δ, h1, h2⟩ := clamp_add_step (o := o) hR e.1 e.2
  change ‖(q (clamp o W e.1) : Amb n) - q (clamp o W (e.1 + step R R e.2))‖ ≤ c
  rcases (show δ = 0 ∨ δ = 1 ∨ δ = -1 by omega) with rfl | rfl | rfl
  · rw [h2, zero_smul, add_zero, sub_self, norm_zero]
    exact hc
  · rw [one_smul] at h2
    rw [h2]
    exact hq (clamp o W e.1, e.2) (clamp_mem _ _ _)
  · have h3 : clamp o W e.1 = clamp o W (e.1 + step R R e.2) + step R R e.2 := by
      rw [h2, neg_one_smul]; abel
    rw [norm_sub_rev]
    have h4 := hq (clamp o W (e.1 + step R R e.2), e.2) (clamp_mem _ _ _)
    unfold chord Bond.tip at h4
    rwa [← h3] at h4

end SigmaModel.DelLocalIncrement
