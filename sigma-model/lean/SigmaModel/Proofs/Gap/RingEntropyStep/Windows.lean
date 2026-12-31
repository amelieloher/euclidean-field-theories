module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Torus
public import SigmaModel.Proofs.Gap.RingEntropyStep.Entropy
import Mathlib.Tactic.Positivity

/-!
# The windows of the pieces (towards `GapRingEntropyStep`)

P2:L5886–5889 and L6050. Each window lies in a small rectangle far from the prescriptions, so
the ratio estimate applies there; and a piece is separated from its read strips along one axis,
so their joint law is close to the product.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRingEntropyStep

open Gap Shape

/-- The lengths of the sides of a window. -/
theorem window_size {w : ℕ} {D : Rectangle w} {r k lam N : ℕ} (F : Fits D r k lam)
    (hN : N = D.longest + 2 * r) (i : (shapeOf D r k lam).Index) :
    let b := (shapeOf D r k lam).window i
    (b.2.1 - b.1).toNat ≤ max (min lam N) (5 * k) ∧
      (b.2.2.2 - b.2.2.1).toNat ≤ max (min lam N) (5 * k) := by
  intro b
  have hg := F.good
  have hlong : D.width ≤ D.longest ∧ D.height ≤ D.longest := ⟨le_max_left _ _, le_max_right _ _⟩
  have h5 : ∀ n : ℤ, n = 5 * k → n.toNat ≤ max (min lam N) (5 * k) := fun n hn => by
    have : n.toNat = 5 * k := by omega
    exact this ▸ le_max_right _ _
  have hl : ∀ n : ℤ, n ≤ lam → n ≤ N → n.toNat ≤ max (min lam N) (5 * k) :=
    fun n h1 h2 => le_trans (le_min (by omega) (by omega)) (le_max_left _ _)
  have hk := F.k_le
  dsimp only [b]
  rcases i with ⟨⟨ρ, axis, high⟩, j⟩ | ⟨ρ, hx, hy⟩
  · have hs := side_bounds hg ρ axis j
    have htan : (shapeOf D r k lam).a1 ρ axis j - (shapeOf D r k lam).a0 ρ j ≤ lam ∧
        (shapeOf D r k lam).a1 ρ axis j - (shapeOf D r k lam).a0 ρ j ≤ N := by
      refine ⟨by change _ ≤ ((shapeOf D r k lam).lam : ℤ); omega, ?_⟩
      have h1 : (shapeOf D r k lam).thi ρ axis - (shapeOf D r k lam).tlo ρ ≤ N := by
        cases ρ <;> cases axis <;>
          simp only [Shape.thi, Shape.tlo, Shape.rad, shapeOf, Bool.cond_true,
            Bool.cond_false] <;> omega
      omega
    cases axis <;> simp only [Shape.window, Bool.cond_true, Bool.cond_false]
    · exact ⟨h5 _ (by change _ = 5 * (shapeOf D r k lam).k; omega), hl _ htan.1 htan.2⟩
    · exact ⟨hl _ htan.1 htan.2, h5 _ (by change _ = 5 * (shapeOf D r k lam).k; omega)⟩
  · simp only [Shape.window]
    exact ⟨h5 _ (by change _ = 5 * (shapeOf D r k lam).k; omega),
      h5 _ (by change _ = 5 * (shapeOf D r k lam).k; omega)⟩

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X}

/-- The ratio estimate on the windows, from the estimate on small rectangles. -/
theorem window_ratio {D : Rectangle v.w} {r k lam N : ℕ} (F : Fits D r k lam)
    (hN : N = D.longest + 2 * r) {S T : v.Sites} (hS : S ⊆ D.sites)
    (hT : Disjoint T (D.expand r).sites) {ε : ℝ}
    (hratio : ∀ D' : Rectangle v.w, D'.valid → D'.longest ≤ max (min lam N) (5 * k) →
      D'.longest + 4 * (r / 40) ≤ v.w → ∀ S' : v.Sites, S' ⊆ D'.sites →
        Disjoint (S ∪ T) (D'.expand (r / 40)).sites → ∀ z, |lr (v := v) S' (S ∪ T) z| ≤ ε)
    (i : (shapeOf D r k lam).Index) (S' : v.Sites)
    (hS' : S' ⊆ ((shapeOf D r k lam).winZ i).image (emb D.origin)) :
    ∀ z, |lr (v := v) S' (S ∪ T) z| ≤ ε := by
  have hg := F.good
  have hb := window_bounds hg i
  have hsize := window_size F hN i
  dsimp only at hsize
  have hfit := F.fit
  have hkr := F.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  have hlong : D.width ≤ D.longest ∧ D.height ≤ D.longest := ⟨le_max_left _ _, le_max_right _ _⟩
  have hr40 : (shapeOf D r k lam).r / 40 = ((r / 40 : ℕ) : ℤ) := by
    change (r : ℤ) / 40 = _
    omega
  set a0 := ((shapeOf D r k lam).window i).1 with ha0
  set a1 := ((shapeOf D r k lam).window i).2.1 with ha1
  set b0 := ((shapeOf D r k lam).window i).2.2.1 with hb0
  set b1 := ((shapeOf D r k lam).window i).2.2.2 with hb1
  set n1 := (a1 - a0).toNat with hn1
  set n2 := (b1 - b0).toNat with hn2
  have e1 : a0 + (n1 : ℤ) = a1 := by omega
  have e2 : b0 + (n2 : ℤ) = b1 := by omega
  set D' : Rectangle v.w := ⟨emb D.origin (a0, b0), n1, n2⟩ with hD'
  have hsites : D'.sites = ((shapeOf D r k lam).winZ i).image (emb D.origin) := by
    rw [hD', rectangle_sites_emb, e1, e2]
    rfl
  have hsmall : max (min lam N) (5 * k) + 4 * (r / 40) ≤ v.w := by omega
  have hlongest : D'.longest ≤ max (min lam N) (5 * k) := max_le hsize.1 hsize.2
  have hvalid : D'.valid :=
    ⟨show 0 < n1 by omega, show 0 < n2 by omega, hlongest.trans (by omega)⟩
  refine hratio D' hvalid hlongest (by omega) S' (hS'.trans_eq hsites.symm) ?_
  have hex : (D'.expand (r / 40)).sites =
      (box (a0 - ((r / 40 : ℕ) : ℤ)) (a1 + ((r / 40 : ℕ) : ℤ)) (b0 - ((r / 40 : ℕ) : ℤ))
        (b1 + ((r / 40 : ℕ) : ℤ))).image (emb D.origin) := by
    have e : D'.expand (r / 40) = Rectangle.mk
        (emb D.origin (a0 - ((r / 40 : ℕ) : ℤ), b0 - ((r / 40 : ℕ) : ℤ)))
        (n1 + 2 * (r / 40)) (n2 + 2 * (r / 40)) := by
      unfold Rectangle.expand
      rw [hD']
      congr 1
      simp only [emb, Int.cast_sub, Int.cast_natCast]
      rw [add_sub_assoc, Prod.mk_sub_mk]
    rw [e, rectangle_sites_emb]
    have e3 : a0 - ((r / 40 : ℕ) : ℤ) + ((n1 + 2 * (r / 40) : ℕ) : ℤ) =
        a1 + ((r / 40 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]
      omega
    have e4 : b0 - ((r / 40 : ℕ) : ℤ) + ((n2 + 2 * (r / 40) : ℕ) : ℤ) =
        b1 + ((r / 40 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]
      omega
    rw [e3, e4]
  rw [hex]
  rw [hr40] at hb
  change _ ∧ _ ∧ -(r : ℤ) ≤ _ ∧ _ ≤ (D.width : ℤ) + r ∧ -(r : ℤ) ≤ _ ∧
    _ ≤ (D.height : ℤ) + r ∧ (_ ∨ (D.width : ℤ) ≤ _ ∨ _ ∨ (D.height : ℤ) ≤ _) at hb
  refine (F.disjoint_prescribed hS hT (fun p hp => ?_) ?_).symm
  · rw [mem_box] at hp
    rw [mem_expBox]
    change (-(r : ℤ) ≤ p.1 ∧ p.1 < (D.width : ℤ) + r) ∧
      (-(r : ℤ) ≤ p.2 ∧ p.2 < (D.height : ℤ) + r)
    omega
  · rw [Finset.disjoint_left]
    intro p hp h0
    rw [mem_box] at hp
    rw [mem_expBox] at h0
    change (-0 ≤ p.1 ∧ p.1 < (D.width : ℤ) + 0) ∧ (-0 ≤ p.2 ∧ p.2 < (D.height : ℤ) + 0) at h0
    omega

/-- A piece and its read strips in a square of side `l` are nearly independent. -/
theorem tv_le {Cp cp : ℝ} (hCp : 0 < Cp) (hpar : v.parallel Cp cp) {k N l : ℕ} (hk : 1 ≤ k)
    (hl1 : 1 ≤ l) (hlN : l ≤ N) (hNw : N ≤ v.w) {Y U : v.Sites} (o : Site v.w v.w)
    (hsq : Y ∪ U ⊆ square o l) (hsep : CountBandsSeparated k Y U) (hYU : Disjoint Y U) :
    jointTV v.law Y U ≤
      ENNReal.ofReal (Cp * (2 + N) ^ 2 * Real.exp (-cp * k)) := by
  refine (hpar _ _ hYU o l k hl1 (hlN.trans hNw) hk hsq hsep).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCp.le) (Real.exp_pos _).le
  have : (l : ℝ) ≤ N := by exact_mod_cast hlN
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

theorem image_subset_square {w : ℕ} (o : Site w w) {A : Finset (ℤ × ℤ)} (a b : ℤ) (l : ℕ)
    (h : A ⊆ box a (a + l) b (b + l)) : A.image (emb o) ⊆ square (emb o (a, b)) l := by
  have : square (emb o (a, b)) l = (Rectangle.mk (emb o (a, b)) l l).sites := rfl
  rw [this, rectangle_sites_emb]
  exact Finset.image_subset_image h

/-- The read strips of a side piece are separated from it along the normal axis. -/
theorem side_separated {w : ℕ} {D : Rectangle w} {r k lam : ℕ} (F : Fits D r k lam)
    (ρ axis high : Bool) (j : Fin ((shapeOf D r k lam).count ρ axis)) :
    CountBandsSeparated k
      (((shapeOf D r k lam).ringZ (.inl ⟨(ρ, axis, high), j⟩)).image (emb D.origin))
      (((shapeOf D r k lam).readZ (.inl ⟨(ρ, axis, high), j⟩)).image (emb D.origin)) := by
  have hk := F.k_pos
  have hkr := F.k_le
  have hfit := F.fit
  set m := (shapeOf D r k lam).n0 ρ axis high with hm
  have hgk : (shapeOf D r k lam).k = k := rfl
  set o := D.origin with ho
  refine Or.inr (Or.inr ⟨!axis, (bif axis then o.2 else o.1) + ((m : ℤ) : ZMod w),
    k - 1, w - 3 * k - 1, k + 1, k + 1, by omega, by omega, by omega, ?_, ?_⟩)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [Shape.ringZ, mem_sbox] at hp
    rw [← hm, hgk] at hp
    set t : ℤ := bif axis then p.2 else p.1 with ht
    refine ⟨(t - m).toNat, by omega, ?_⟩
    have hcast : (((t - m).toNat : ℕ) : ZMod w) = (t : ZMod w) - (m : ZMod w) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
    rw [hcast]
    cases axis <;> simp only [ht, emb, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Bool.cond_true, Bool.cond_false, Prod.fst_add, Prod.snd_add] <;>
      ring
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [Shape.readZ, Finset.mem_union, mem_sbox] at hp
    rw [← hm, hgk] at hp
    set t : ℤ := bif axis then p.2 else p.1 with ht
    have hfin : ∀ i' : ℕ, i' ≤ w - 3 * k - 1 →
        (((k - 1 + (k + 1) + i' : ℕ)) : ZMod w) = (t : ZMod w) - (m : ZMod w) →
        ∃ i ≤ w - 3 * k - 1,
          (if (!axis) = true then (emb o p).1 else (emb o p).2) =
            (bif axis then o.2 else o.1) + (m : ZMod w) +
              ((k - 1 + (k + 1) + i : ℕ) : ZMod w) := by
      intro i' hi' he
      refine ⟨i', hi', ?_⟩
      rw [he]
      cases axis <;> simp only [ht, emb, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, Bool.cond_true, Bool.cond_false, Prod.fst_add, Prod.snd_add] <;>
        ring
    rcases hp with hp | hp
    · refine hfin (t - m + w - 2 * k).toNat (by omega) ?_
      have e : (((k - 1 + (k + 1) + (t - m + w - 2 * k).toNat : ℕ)) : ℤ) = t - m + w := by
        omega
      rw [← Int.cast_natCast, e]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, add_zero]
    · refine hfin (t - m - 2 * k).toNat (by omega) ?_
      have e : (((k - 1 + (k + 1) + (t - m - 2 * k).toNat : ℕ)) : ℤ) = t - m := by omega
      rw [← Int.cast_natCast, e, Int.cast_sub]

/-- Each piece is nearly independent of the strips it reads. -/
theorem piece_tv {Cp cp : ℝ} (hCp : 0 < Cp) (hpar : v.parallel Cp cp) {D : Rectangle v.w}
    {r k lam N : ℕ} (F : Fits D r k lam) (hN : N = D.longest + 2 * r)
    (i : (shapeOf D r k lam).Index) :
    jointTV v.law (((shapeOf D r k lam).ringZ i).image (emb D.origin))
        (((shapeOf D r k lam).readZ i).image (emb D.origin)) ≤
      ENNReal.ofReal (Cp * (2 + N) ^ 2 * Real.exp (-cp * k)) := by
  have hg := F.good
  have hfit := F.fit
  have hkr := F.k_le
  have hk := F.k_pos
  have hNw : N ≤ v.w := by omega
  have h5N : 5 * k ≤ N := by omega
  have hsize := window_size F hN i
  dsimp only at hsize
  have hb := window_bounds hg i
  have hdisj : Disjoint (((shapeOf D r k lam).ringZ i).image (emb D.origin))
      (((shapeOf D r k lam).readZ i).image (emb D.origin)) :=
    F.disjoint_image (F.piece_subset i).2.2 (F.piece_subset i).2.1
      ((readZ_disjoint_blockZ hg i i).symm.mono_left (ringZ_subset_blockZ hg i))
  set l := max (min lam N) (5 * k) with hl
  have hlN : l ≤ N := max_le (min_le_right _ _) h5N
  have hl1 : 1 ≤ l := le_trans (by omega) (le_max_right _ _)
  have hwin : (shapeOf D r k lam).winZ i ⊆
      box ((shapeOf D r k lam).window i).1 (((shapeOf D r k lam).window i).1 + l)
        ((shapeOf D r k lam).window i).2.2.1 (((shapeOf D r k lam).window i).2.2.1 + l) := by
    intro p hp
    rw [Shape.winZ, mem_box] at hp
    rw [mem_box]
    omega
  have hsq : ((shapeOf D r k lam).ringZ i).image (emb D.origin) ∪
      ((shapeOf D r k lam).readZ i).image (emb D.origin) ⊆
      square (emb D.origin (((shapeOf D r k lam).window i).1,
        ((shapeOf D r k lam).window i).2.2.1)) l := by
    rw [← Finset.image_union]
    exact image_subset_square _ _ _ _ ((Finset.union_subset
      ((ringZ_subset_blockZ hg i).trans (blockZ_subset_winZ hg i))
      (readZ_subset_winZ hg i)).trans hwin)
  refine tv_le hCp hpar hk hl1 hlN hNw _ hsq ?_ hdisj
  rcases i with ⟨⟨ρ, axis, high⟩, j⟩ | σ
  · exact side_separated F ρ axis high j
  · exact Or.inr (Or.inl (by simp [Shape.readZ]))

end SigmaModel.GapRingEntropyStep
