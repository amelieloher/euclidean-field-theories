module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Statements.Compact.Geometry
import SigmaModel.Proofs.Compact.Fold.BoxRetraction
import SigmaModel.Proofs.Del.LocalIncrement.Window
import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
import SigmaModel.Proofs.Stiff.GluedFineMatch.Lift

/-!
# Retractions, patches and block translations for `CalCancelRecursion`
The graph retraction of P2:L4889, the free blocks of a patch (P2:L4902) and the translations of a
regular grid (P2:L4875).
-/

public section

namespace SigmaModel.CalCancelRecursion

open Compact

variable {R : ℕ}

theorem siteDist_add_right (a b c : Site R R) : siteDist (a + c) (b + c) = siteDist a b := by
  simp [siteDist]

theorem siteDist_comm' (a b : Site R R) : siteDist a b = siteDist b a := by
  unfold siteDist
  rw [← neg_sub b.1, ← neg_sub b.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

section Ball

variable [NeZero R]

theorem mem_ball_sub {x z : Site R R} {r : ℕ} :
    z - x ∈ Compact.ball 0 r ↔ z ∈ Compact.ball x r := by
  rw [DelLocalIncrement.mem_ball_iff, DelLocalIncrement.mem_ball_iff]
  simp

theorem mem_ball_add {x z a : Site R R} {r : ℕ} :
    z + a ∈ Compact.ball (x + a) r ↔ z ∈ Compact.ball x r := by
  rw [← mem_ball_sub, ← mem_ball_sub (x := x), add_sub_add_right_eq_sub]

theorem mem_ball_of_dist {o z : Site R R} {r : ℕ} (h : siteDist o z ≤ r) :
    z ∈ Compact.ball o r := by
  rw [siteDist_comm'] at h
  rw [DelLocalIncrement.mem_ball_iff]
  unfold siteDist at h
  omega

theorem dist_le_of_mem_ball {o z : Site R R} {r : ℕ} (h : z ∈ Compact.ball o r) :
    siteDist o z ≤ 2 * r := by
  rw [siteDist_comm']
  rw [DelLocalIncrement.mem_ball_iff] at h
  unfold siteDist
  omega

end Ball

/-- Sites at graph distance one are the two ends of a bond. -/
theorem step_of_dist_one {a b : Site R R} (h : siteDist a b = 1) :
    ∃ μ, b = a + step R R μ ∨ a = b + step R R μ := by
  have key : ∀ d : ZMod R, ∀ k : ℤ, d.valMinAbs = k → d = (k : ZMod R) := by
    intro d k hk
    rw [← hk, ZMod.coe_valMinAbs]
  unfold siteDist at h
  have h' : ((a.1 - b.1).valMinAbs = 0 ∧ ((a.2 - b.2).valMinAbs = 1 ∨
        (a.2 - b.2).valMinAbs = -1)) ∨
      ((a.2 - b.2).valMinAbs = 0 ∧ ((a.1 - b.1).valMinAbs = 1 ∨
        (a.1 - b.1).valMinAbs = -1)) := by omega
  rcases h' with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩
  · have e1 := sub_eq_zero.1 ((key _ _ h0).trans Int.cast_zero)
    have e2 := (key _ _ h1).trans Int.cast_one
    refine ⟨1, Or.inr (Prod.ext ?_ ?_)⟩
    · simpa [step] using e1
    · simpa [step] using sub_eq_iff_eq_add'.1 e2
  · have e1 := sub_eq_zero.1 ((key _ _ h0).trans Int.cast_zero)
    have e2 := (key _ _ h1).trans (by rw [Int.cast_neg, Int.cast_one])
    have e3 : b.2 - a.2 = 1 := by rw [← neg_sub, e2, neg_neg]
    refine ⟨1, Or.inl (Prod.ext ?_ ?_)⟩
    · simpa [step] using e1.symm
    · simpa [step] using sub_eq_iff_eq_add'.1 e3
  · have e1 := sub_eq_zero.1 ((key _ _ h0).trans Int.cast_zero)
    have e2 := (key _ _ h1).trans Int.cast_one
    refine ⟨0, Or.inr (Prod.ext ?_ ?_)⟩
    · simpa [step] using sub_eq_iff_eq_add'.1 e2
    · simpa [step] using e1
  · have e1 := sub_eq_zero.1 ((key _ _ h0).trans Int.cast_zero)
    have e2 := (key _ _ h1).trans (by rw [Int.cast_neg, Int.cast_one])
    have e3 : b.1 - a.1 = 1 := by rw [← neg_sub, e2, neg_neg]
    refine ⟨0, Or.inl (Prod.ext ?_ ?_)⟩
    · simpa [step] using sub_eq_iff_eq_add'.1 e3
    · simpa [step] using e1.symm

/-! ### The retraction onto a patch -/

/-- The properties of a retraction onto the patch about the origin. -/
@[expose] def IsRetraction [NeZero R] (m : ℕ) (f : Site R R → Site R R) : Prop :=
  (∀ y, f y ∈ Compact.ball 0 m) ∧ (∀ y ∈ Compact.ball 0 m, f y = y) ∧
    ∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1

open Classical in
/-- A retraction about the origin if there is one. -/
@[expose] noncomputable def retr (R m : ℕ) : Site R R → Site R R :=
  if h : ∃ (_ : NeZero R), ∃ f : Site R R → Site R R, IsRetraction m f then
    Classical.choose h.choose_spec
  else id

/-- The retraction onto the patch about `x`, by translation. -/
@[expose] noncomputable def ret (m : ℕ) (x z : Site R R) : Site R R := x + retr R m (z - x)

theorem retr_spec [NeZero R] {m : ℕ} (hR : 3 ≤ R) (hm : 4 * m ≤ R) :
    IsRetraction m (retr R m) := by
  have h : ∃ (_ : NeZero R), ∃ f : Site R R → Site R R, IsRetraction m f := by
    obtain ⟨f, h1, h2, h3, -⟩ := CompactBoxRetraction.proof R hR 0 m (Or.inl hm)
    exact ⟨inferInstance, f, h1, h2, h3⟩
  unfold retr
  rw [dite_eq_left h]
  exact Classical.choose_spec h.choose_spec

theorem ret_add (m : ℕ) (x z a : Site R R) : ret m (x + a) z = ret m x (z - a) + a := by
  unfold ret
  rw [sub_add_eq_sub_sub_swap, add_right_comm]

section Ret

variable [NeZero R] {m : ℕ} (hR : 3 ≤ R) (hm : 4 * m ≤ R)
include hR hm

theorem ret_mem (x z : Site R R) : ret m x z ∈ Compact.ball x m := by
  rw [← mem_ball_sub]
  unfold ret
  rw [add_sub_cancel_left]
  exact (retr_spec hR hm).1 _

theorem ret_fix {x z : Site R R} (h : z ∈ Compact.ball x m) : ret m x z = z := by
  unfold ret
  rw [(retr_spec hR hm).2.1 _ (mem_ball_sub.2 h), add_sub_cancel]

theorem ret_step (x z : Site R R) (μ : Fin 2) :
    siteDist (ret m x z) (ret m x (z + step R R μ)) ≤ 1 := by
  unfold ret
  rw [add_comm x, add_comm x, siteDist_add_right, add_sub_right_comm]
  exact (retr_spec hR hm).2.2 _ μ

theorem ret_lip (x z z' : Site R R) (h : siteDist z z' = 1) :
    siteDist (ret m x z) (ret m x z') ≤ 1 := by
  obtain ⟨μ, h | h⟩ := step_of_dist_one h
  · rw [h]
    exact ret_step hR hm x z μ
  · rw [siteDist_comm', h]
    exact ret_step hR hm x z' μ

/-- Every bond of a retracted field is trivial or is a bond of the patch. -/
theorem chord_ret {n : ℕ} (x : Site R R) (V : Config (Site R R) n) (e : Bond R) :
    chord (fun z => V (ret m x z)) e = 0 ∨
      ∃ e' : Bond R, e'.1 ∈ Compact.ball x m ∧ e'.tip ∈ Compact.ball x m ∧
        chord (fun z => V (ret m x z)) e = chord V e' := by
  have h1 : siteDist (ret m x e.1) (ret m x e.tip) ≤ 1 := ret_step hR hm x e.1 e.2
  have ha := ret_mem hR hm x e.1
  have hb := ret_mem hR hm x e.tip
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
  · left
    have he : ret m x e.1 = ret m x e.tip := by
      unfold siteDist at h0
      have h2 : (ret m x e.1).1 - (ret m x e.tip).1 = 0 :=
        (ZMod.valMinAbs_eq_zero _).1 (by omega)
      have h3 : (ret m x e.1).2 - (ret m x e.tip).2 = 0 :=
        (ZMod.valMinAbs_eq_zero _).1 (by omega)
      exact Prod.ext (sub_eq_zero.1 h2) (sub_eq_zero.1 h3)
    simp [chord, he]
  · right
    obtain ⟨μ, h | h⟩ := step_of_dist_one h0
    · refine ⟨(ret m x e.1, μ), ha, ?_, ?_⟩
      · change ret m x e.1 + step R R μ ∈ _
        rw [← h]
        exact hb
      · simp only [chord, Bond.tip]
        rw [← show ret m x (e.1 + step R R e.2) = ret m x e.1 + step R R μ from h]
    · refine ⟨(ret m x e.tip, μ), hb, ?_, ?_⟩
      · change ret m x e.tip + step R R μ ∈ _
        rw [← h]
        exact ha
      · simp only [chord, Bond.tip]
        rw [← show ret m x e.1 = ret m x (e.1 + step R R e.2) + step R R μ from h]
        exact norm_sub_rev _ _

end Ret

/-! ### Chords under translation -/

theorem chord_translate {n : ℕ} (q : Config (Site R R) n) (c : Site R R) (e : Bond R) :
    chord (fun x => q (x + c)) e = chord q (e.1 + c, e.2) := by
  simp only [chord, Bond.tip, add_right_comm]

theorem chart_translate {n : ℕ} {τ : ℝ} {q : Config (Site R R) n} (hq : q ∈ chart τ)
    (c : Site R R) : (fun x => q (x + c)) ∈ chart τ := fun e => by
  rw [chord_translate]
  exact hq _

/-! ### Regular grids -/

variable {g : Grid}

/-- The fine translation by `L` times a coarse site. -/
@[expose] def shift (g : Grid) (a : g.Y) : g.X :=
  (((g.L * a.1.val : ℕ) : ZMod g.fine), ((g.L * a.2.val : ℕ) : ZMod g.fine))

theorem fine_eq (hg : g.Legal) (hr : g.remainder = 0) : g.fine = g.L * g.coarse := by
  have h := hg.2.2.1
  unfold Grid.remainder at hr
  omega

theorem shift_add (hg : g.Legal) (hr : g.remainder = 0) (a b : g.Y) :
    shift g (a + b) = shift g a + shift g b := by
  have key : ∀ a b : ZMod g.coarse, ((g.L * (a + b).val : ℕ) : ZMod g.fine) =
      ((g.L * a.val : ℕ) : ZMod g.fine) + ((g.L * b.val : ℕ) : ZMod g.fine) := by
    intro a b
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.natCast_eq_natCast_iff]
    have h : (a + b).val ≡ a.val + b.val [MOD g.coarse] := by
      rw [ZMod.val_add]
      exact Nat.mod_modEq _ _
    have h' := h.mul_left' g.L
    rwa [← fine_eq hg hr] at h'
  exact Prod.ext (key _ _) (key _ _)

theorem shift_neg (hg : g.Legal) (hr : g.remainder = 0) (a : g.Y) :
    shift g (-a) = -shift g a := by
  have h0 : shift g 0 = 0 := by
    unfold shift
    refine Prod.ext ?_ ?_ <;> simp
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← shift_add hg hr, neg_add_cancel, h0]

theorem index_add (hg : g.Legal) (hr : g.remainder = 0) (a : g.Y) (x : g.X) :
    g.index (x + shift g a) = g.index x + a := by
  rw [CompactLocalCentres.index_regular g hr, CompactLocalCentres.index_regular g hr]
  exact Prod.ext (CompactLocalCentres.block_translate g hg hr x.1 a.1).1
    (CompactLocalCentres.block_translate g hg hr x.2 a.2).1

theorem Q_add (φ : ℝ → ℝ) (hg : g.Legal) (hr : g.remainder = 0) (a Y : g.Y) (x : g.X) :
    g.Q φ (Y + a) (x + shift g a) = g.Q φ Y x :=
  congrFun (congrFun (CompactLocalCentres.regular_Q_translate g φ hg hr a) Y) x

/-- The blocks met by a fine patch of radius `m` are within `m / 2` of the block of its centre. -/
theorem index_mem_ball (hg : g.Legal) (hL : 10 ≤ g.L) {m : ℕ} (hm : 20 ≤ m) {x z : g.X}
    {y : g.Y} (hx : g.index x = y) (hz : z ∈ Compact.ball x m) :
    g.index z ∈ Compact.ball y (m / 2) := by
  have hd := dist_le_of_mem_ball hz
  have hk : siteDist x z ≤ g.L * (2 * m / g.L + 1) := by
    have h1 := Nat.lt_mul_div_succ (2 * m) (show 0 < g.L by omega)
    omega
  have h := GluedFineMatch.index_dist_mul hg hk
  have h2 : 2 * m / g.L ≤ 2 * m / 10 := Nat.div_le_div_left hL (by norm_num)
  rw [hx] at h
  exact mem_ball_of_dist (by omega)

end SigmaModel.CalCancelRecursion
