module

public import SigmaModel.Statements.Screen.Printed
public import SigmaModel.Proofs.Screen.GridScore.Geometry
public import SigmaModel.Proofs.Screen.GridScore.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The number of sites near the grid lines of a square (l.scr.grid, L6102-L6109)

The lines are described by the coordinates inside the square. A site within distance `R` of a line
on the torus is within `R` of it in these coordinates, or within `R` of a side of the square (the
periods need not be divisible by the spacing).
-/

public section

namespace SigmaModel.ScreenPrintedLines

variable {t w S : ℕ}

private theorem val_small {p m i : ℕ} (hp : p = 0 ∨ m + 2 ≤ p) (_hi : i < m) :
    ((i : ℕ) : ZMod p).val = i := by
  rcases p with - | p
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

private theorem near_or_side {p m i j R : ℕ} (hp : p = 0 ∨ m + 2 ≤ p) (_hi : i < m) (hj : j < m)
    (h : (((i : ℤ) - j : ℤ) : ZMod p).valMinAbs.natAbs ≤ R) :
    ((i : ℤ) - j).natAbs ≤ R ∨ i ≤ R ∨ m ≤ i + R := by
  generalize hd : (((i : ℤ) - j : ℤ) : ZMod p).valMinAbs = d at h
  have he : ((d : ℤ) : ZMod p) = (((i : ℤ) - j : ℤ) : ZMod p) := by rw [← hd, ZMod.coe_valMinAbs]
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  rcases hp with rfl | hp
  · rw [Nat.cast_zero, zero_mul] at hc
    omega
  have hp' : (m : ℤ) + 2 ≤ p := by exact_mod_cast hp
  rcases lt_trichotomy c 0 with h0 | rfl | h0
  · have : (p : ℤ) * c ≤ -p := by
      simpa using mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.natCast_nonneg p)
    omega
  · rw [mul_zero] at hc
    omega
  · have : (p : ℤ) ≤ p * c := by
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c by omega) (Int.natCast_nonneg p)
    omega

private def residues (S R : ℕ) (a : ZMod S) : Finset (ZMod S) :=
  (Finset.Icc (-(R : ℤ)) R).image (fun d : ℤ => (d : ZMod S) - a)

private theorem residues_card (S R : ℕ) (a : ZMod S) :
    (residues S R a).card ≤ 2 * R + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

private theorem coordinate_count {S R : ℕ} (hS : 0 < S) (a : ZMod S) :
    ((Finset.range (10 * S)).filter (fun i : ℕ => (i : ZMod S) ∈ residues S R a)).card ≤
      10 * (2 * R + 1) := by
  let : NeZero S := ⟨hS.ne'⟩
  let f (i : ℕ) := (i / S, (i : ZMod S))
  have hf (i : ℕ) (hi : i ∈ (Finset.range (10 * S)).filter
      (fun i : ℕ => (i : ZMod S) ∈ residues S R a)) :
      f i ∈ Finset.range 10 ×ˢ residues S R a := by
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi.1)), hi.2⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have h₁ := congrArg Prod.fst hij
    have h₂ := congrArg (fun z : ℕ × ZMod S => z.2.val) hij
    simp only [f, ZMod.val_natCast] at h₁ h₂
    rw [← Nat.mod_add_div i S, ← Nat.mod_add_div j S, h₁, h₂]
  refine (Finset.card_le_card_of_injOn f hf hinj.injOn).trans ?_
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ (residues_card S R a)

/-- The offsets in one coordinate within `R` of a line or of a side of the square. -/
private def strip (S R r : ℕ) : Finset ℕ :=
  (Finset.range (10 * S)).filter (fun i : ℕ => (i : ZMod S) ∈ residues S R (-(r : ZMod S))) ∪
    Finset.range (R + 1) ∪ Finset.Ico (10 * S - R) (10 * S)

private theorem strip_card (hS : 0 < S) (R r : ℕ) : (strip S R r).card ≤ 12 * (2 * R + 1) := by
  have h1 := coordinate_count (R := R) hS (-(r : ZMod S))
  have h2 : (Finset.Ico (10 * S - R) (10 * S)).card ≤ R := by
    rw [Nat.card_Ico]
    omega
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  rw [Finset.card_range]
  omega

private theorem mem_strip {p i j R r : ℕ} (hp : p = 0 ∨ 10 * S + 2 ≤ p) (hi : i < 10 * S)
    (hj : j < 10 * S) (hr : j % S = r % S)
    (h : (((i : ℤ) - j : ℤ) : ZMod p).valMinAbs.natAbs ≤ R) : i ∈ strip S R r := by
  simp only [strip, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  rcases near_or_side hp hi hj h with h | h | h
  · refine Or.inl (Or.inl ⟨hi, Finset.mem_image.mpr ⟨(i : ℤ) - j, Finset.mem_Icc.mpr (by omega),
      ?_⟩⟩)
    have he : (j : ZMod S) = r := (ZMod.natCast_eq_natCast_iff' j r S).mpr hr
    push_cast
    rw [he]
    ring
  · exact Or.inl (Or.inr (by omega))
  · exact Or.inr (by omega)

theorem lines_strip_card (hS : 0 < S) (ht : t = 0 ∨ 10 * S + 2 ≤ t)
    (hw : w = 0 ∨ 10 * S + 2 ≤ w) (b : Site t w) (r s R : ℕ) (D : Finset (Site t w))
    (hD : D ⊆ square b (10 * S))
    (hnear : ∀ x ∈ D, ∃ z ∈ screenLines b S r s (square b (10 * S)), siteDist x z ≤ R) :
    D.card ≤ 240 * S * (2 * R + 1) := by
  classical
  let f (ij : ℕ × ℕ) : Site t w := b + ((ij.1 : ZMod t), (ij.2 : ZMod w))
  let P := strip S R r ×ˢ Finset.range (10 * S) ∪ Finset.range (10 * S) ×ˢ strip S R s
  have hd : D ⊆ P.image f := by
    intro x hx
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (hD hx)
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    rw [Finset.mem_range] at hi hj
    obtain ⟨z, hz, hdist⟩ := hnear _ hx
    obtain ⟨hzX, hz⟩ := Finset.mem_filter.mp hz
    obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hzX
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp hkl
    rw [Finset.mem_range] at hk hl
    have h1 : (b.1 + (kl.1 : ZMod t) - b.1).val = kl.1 := by
      rw [add_sub_cancel_left]
      exact val_small ht hk
    have h2 : (b.2 + (kl.2 : ZMod w) - b.2).val = kl.2 := by
      rw [add_sub_cancel_left]
      exact val_small hw hl
    change (b.1 + (kl.1 : ZMod t) - b.1).val % S = r % S ∨
      (b.2 + (kl.2 : ZMod w) - b.2).val % S = s % S at hz
    rw [h1, h2] at hz
    change (b.1 + (ij.1 : ZMod t) - (b.1 + (kl.1 : ZMod t))).valMinAbs.natAbs +
      (b.2 + (ij.2 : ZMod w) - (b.2 + (kl.2 : ZMod w))).valMinAbs.natAbs ≤ R at hdist
    have e1 : b.1 + (ij.1 : ZMod t) - (b.1 + (kl.1 : ZMod t)) =
        (((ij.1 : ℤ) - kl.1 : ℤ) : ZMod t) := by
      push_cast
      ring
    have e2 : b.2 + (ij.2 : ZMod w) - (b.2 + (kl.2 : ZMod w)) =
        (((ij.2 : ℤ) - kl.2 : ℤ) : ZMod w) := by
      push_cast
      ring
    rw [e1, e2] at hdist
    refine Finset.mem_image.mpr ⟨ij, Finset.mem_union.mpr ?_, rfl⟩
    rcases hz with hz | hz
    · exact Or.inl (Finset.mem_product.mpr
        ⟨mem_strip ht hi hk hz (by omega), Finset.mem_range.mpr hj⟩)
    · exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hi, mem_strip hw hj hl hz (by omega)⟩)
  calc
    D.card ≤ (P.image f).card := Finset.card_le_card hd
    _ ≤ P.card := Finset.card_image_le
    _ ≤ (strip S R r ×ˢ Finset.range (10 * S)).card +
        (Finset.range (10 * S) ×ˢ strip S R s).card := Finset.card_union_le _ _
    _ ≤ (12 * (2 * R + 1)) * (10 * S) + (10 * S) * (12 * (2 * R + 1)) := by
      simp only [Finset.card_product, Finset.card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (strip_card hS R r))
        (Nat.mul_le_mul_left _ (strip_card hS R s))
    _ = _ := by ring

theorem slow_card (S : ℕ) (hS : 0 < S) (ht : t = 0 ∨ 10 * S + 2 ≤ t)
    (hw : w = 0 ∨ 10 * S + 2 ≤ w) (a : Site t w) (r s : ℕ) {h ε : ℝ} (hh : 1 ≤ h) (hε : 0 < ε) :
    let X := square a (10 * S)
    let E := screenLines a S r s X
    (screenSlowSites X (screenSpeed h ε (1 / 100) E)).card ≤ 48240 * S := by
  intro X E
  have hd := lines_strip_card hS ht hw a r s 100
    (screenSlowSites X (screenSpeed h ε (1 / 100) E))
    (fun x hx => (Finset.mem_filter.mp hx).1)
  refine (hd ?_).trans_eq (by ring)
  intro x hx
  have hs := (Finset.mem_filter.mp hx).2
  change screenSpeed h ε (1 / 100) E x < 1 at hs
  unfold screenSpeed at hs
  split at hs
  next hE =>
    have he : {d : ℕ | ∃ z ∈ E, d = siteDist x z}.Nonempty := by
      obtain ⟨z, hz⟩ := hE
      exact ⟨_, z, hz, rfl⟩
    obtain ⟨z, hz, hz'⟩ := Nat.sInf_mem he
    rw [hz', min_lt_iff] at hs
    refine ⟨z, hz, ?_⟩
    have hdist : (siteDist x z : ℝ) ≤ 100 := by
      rcases hs with hl | hl <;> linarith
    exact_mod_cast hdist
  next => linarith

theorem retained_card {L j S : ℕ} (hS : 0 < S) (ht : t = 0 ∨ 10 * S + 2 ≤ t)
    (hw : w = 0 ∨ 10 * S + 2 ≤ w) (a : Site t w) (r s : ℕ)
    (D : Finset (Site t w)) (hDX : D ⊆ square a (10 * S))
    (hL : 2 ≤ L)
    (hnear : ∀ x ∈ D, ∃ y ∈ screenLines a S r s (square a (10 * S)),
      (siteDist x y : ℝ) ≤ (4 * L : ℝ) / (1 / 100) * (L ^ j : ℕ)) :
    (D.card : ℝ) ≤ (240 * (800 * (L : ℝ) + 1)) * S * (L : ℝ) ^ j := by
  have h := lines_strip_card hS ht hw a r s (400 * L * L ^ j) D hDX fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    refine ⟨y, hy, ?_⟩
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast at hxy ⊢
    norm_num at hxy ⊢
    nlinarith only [hxy]
  have h' : (D.card : ℝ) ≤ 240 * (S : ℝ) * (2 * (400 * (L : ℝ) * (L : ℝ) ^ j) + 1) := by
    exact_mod_cast h
  have hp : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  refine h'.trans ?_
  nlinarith [mul_nonneg (show 0 ≤ (S : ℝ) by positivity) (sub_nonneg.mpr hp)]

end SigmaModel.ScreenPrintedLines
