module

public import SigmaModel.Proofs.Cluster.Routing.GridRouting
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Relative arcs for ScreenHomotopy
The interpolation, vertex matching and variation in L6149–L6155.
-/

public section

namespace SigmaModel.ScreenRouting

open Bg.PathGeometry

variable {a b t w S : ℕ}

theorem relative_axis (o : Site t w) (S : ℕ) (old new : ScreenLabels (Site a b))
    (x : Site t w) : ∃ θ, screenRelativeArc o S old new x = screenAxisArc θ := by
  have h (θ φ : ℝ) :
      screenAxisArc θ * star (screenAxisArc φ) = screenAxisArc (θ - φ) := by
    ext <;> simp [screenAxisArc, Real.cos_sub, Real.sin_sub]; ring
  unfold screenRelativeArc screenArcAt screenEdgeArc
  dsimp only
  split_ifs <;> exact ⟨_, h _ _⟩

private theorem axis_variation (θ φ : ℝ) :
    ‖screenAxisArc θ - screenAxisArc φ‖ ≤ 2 * |θ - φ| := by
  let c := Real.cos θ - Real.cos φ
  let s := Real.sin θ - Real.sin φ
  have he : screenAxisArc θ - screenAxisArc φ =
      (c : Quaternion ℝ) + s • Bg.halfTurnLift := by
    ext <;> simp [screenAxisArc, Bg.halfTurnLift, c, s]
  calc
    _ ≤ |c| + |s| := by
      rw [he]
      simpa [Quaternion.norm_coe, norm_smul, Bg.Quaternion.proof.1, Real.norm_eq_abs]
        using norm_add_le (c : Quaternion ℝ) (s • Bg.halfTurnLift)
    _ ≤ _ := by
      dsimp [c, s]
      linarith [Real.abs_cos_sub_cos_le θ φ, Real.abs_sin_sub_sin_le θ φ]

private theorem edge_variation (g h : ZMod 4) (r s : ℝ) :
    ‖screenEdgeArc g h r - screenEdgeArc g h s‖ ≤ 4 * Real.pi * |r - s| := by
  have hθ : 0 ≤ screenLabelAngle (h - g) := by
    unfold screenLabelAngle
    positivity
  have hθ' : screenLabelAngle (h - g) ≤ 2 * Real.pi := by
    have hv : ((h - g).val : ℝ) ≤ 4 := by exact_mod_cast (ZMod.val_lt (h - g)).le
    unfold screenLabelAngle
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) Real.pi_pos.le]
  refine (axis_variation _ _).trans ?_
  rw [show screenLabelAngle g + r * screenLabelAngle (h - g) -
    (screenLabelAngle g + s * screenLabelAngle (h - g)) =
      (r - s) * screenLabelAngle (h - g) by ring, abs_mul, abs_of_nonneg hθ]
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (abs_nonneg (r - s))]

private theorem row_arc (o x : Site t w) (g : ScreenLabels (Site a b))
    (h : (x.2 - o.2).val % S = 0) :
    screenArcAt o S g x =
      screenEdgeArc (g (screenOwner a b o S x)) (g (screenOwner a b o S x + (1, 0)))
        ((↑((x.1 - o.1).val % S) : ℝ) / S) := by
  simp [screenArcAt, h]

private theorem column_arc (o x : Site t w) (g : ScreenLabels (Site a b))
    (h : (x.1 - o.1).val % S = 0) :
    screenArcAt o S g x =
      screenEdgeArc (g (screenOwner a b o S x)) (g (screenOwner a b o S x + (0, 1)))
        ((↑((x.2 - o.2).val % S) : ℝ) / S) := by
  by_cases h' : (x.2 - o.2).val % S = 0
  · rw [row_arc o x g h', h, h', Nat.cast_zero, zero_div,
      (ScreenLabelAction.proof.1 _ _).1, (ScreenLabelAction.proof.1 _ _).1]
  · simp [screenArcAt, h']

private theorem coordinate_step [NeZero t] (hd : S ∣ t) (u : ZMod t) :
    (u + 1).val % S = (u.val % S + 1) % S := by
  have he : u + 1 = ((u.val + 1 : ℕ) : ZMod t) := by simp
  rw [he, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]

private theorem owner_step [NeZero t] (hS : 0 < S) (hd : t = a * S) (u : ZMod t) :
    (((u + 1).val / S : ℕ) : ZMod a) =
      (↑(u.val / S) : ZMod a) + ↑((u.val % S + 1) / S) := by
  subst t
  have he : u + 1 = ((u.val + 1 : ℕ) : ZMod (a * S)) := by simp
  rw [he, ZMod.val_natCast, Nat.mod_mul_left_div_self, ZMod.natCast_mod]
  have hdecomp : u.val + 1 = S * (u.val / S) + (u.val % S + 1) := by
    have := Nat.mod_add_div u.val S
    omega
  have hdiv : (u.val + 1) / S = u.val / S + (u.val % S + 1) / S := by
    conv_lhs => rw [hdecomp, Nat.mul_add_div hS]
  rw [hdiv, Nat.cast_add]

private theorem fixed_grid_coordinate {r : ℕ} [NeZero t] (hd : S ∣ t)
    (u : ZMod t) (hx : u.val % S = 0 ∨ r = 0) (hy : (u + 1).val % S = 0 ∨ r = 0)
    (hr : r < S) : r = 0 := by
  by_contra hz
  have h₁ := hx.resolve_right hz
  have h₂ := hy.resolve_right hz
  rw [coordinate_step hd, h₁, zero_add] at h₂
  by_cases h : S = 1
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h₂
    omega

private theorem edge_sample {V : Type*} (g : V → ZMod 4) (f : V → V) (v : V)
    [NeZero t] (hS : 0 < S) (hd : t = a * S) (u : ZMod t) (v' : V)
    (hsame : u.val % S + 1 < S → v' = v) (hnext : u.val % S + 1 = S → v' = f v) :
    ‖screenEdgeArc (g v) (g (f v)) ((↑(u.val % S) : ℝ) / S) -
      screenEdgeArc (g v') (g (f v')) ((↑((u + 1).val % S) : ℝ) / S)‖ ≤
      4 * Real.pi / S := by
  let r := u.val % S
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have hr := Nat.mod_lt u.val hS
  have hmod := coordinate_step (show S ∣ t from hd ▸ dvd_mul_left S a) u
  change (u + 1).val % S = (r + 1) % S at hmod
  suffices h : ∀ s : ℕ, s = r + 1 →
      ‖screenEdgeArc (g v) (g (f v)) ((r : ℝ) / S) -
        screenEdgeArc (g v) (g (f v)) ((s : ℝ) / S)‖ ≤ 4 * Real.pi / S by
    by_cases hi : r + 1 < S
    · rw [hmod, Nat.mod_eq_of_lt hi, hsame hi]
      exact h _ rfl
    · have he : r + 1 = S := by omega
      rw [hmod, he, Nat.mod_self, hnext he, Nat.cast_zero, zero_div,
        (ScreenLabelAction.proof.1 _ _).1, ← (ScreenLabelAction.proof.1 (g v) (g (f v))).2.1]
      simpa [div_self hSr.ne'] using h S he.symm
  rintro s rfl
  refine (edge_variation _ _ _ _).trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← sub_div, sub_add_cancel_left, abs_div,
    abs_neg, abs_one, abs_of_pos hSr]
  ring_nf
  rfl

private theorem arc_step [NeZero t] [NeZero w] (hS : 0 < S)
    (ht : t = a * S) (hw : w = b * S) (o : Site t w) (g : ScreenLabels (Site a b))
    (x : Site t w) (i : Fin 2) (hx : onScreenGrid o S x)
    (hy : onScreenGrid o S (x + step t w i)) :
    ‖screenArcAt o S g x - screenArcAt o S g (x + step t w i)‖ ≤ 4 * Real.pi / S := by
  have hdt : S ∣ t := ht ▸ dvd_mul_left S a
  have hdw : S ∣ w := hw ▸ dvd_mul_left S b
  simp only [onScreenGrid, valMinAbs_mod_zero_iff hdt, valMinAbs_mod_zero_iff hdw] at hx hy
  have ha (u v : ZMod t) : u + 1 - v = (u - v) + 1 := by abel
  have hb (u v : ZMod w) : u + 1 - v = (u - v) + 1 := by abel
  fin_cases i
  · let y := x + step t w 0
    have h₁ : y.1 - o.1 = x.1 - o.1 + 1 := ha _ _
    have h₂ : y.2 - o.2 = x.2 - o.2 := by simp [y, step]
    change (y.1 - o.1).val % S = 0 ∨ (y.2 - o.2).val % S = 0 at hy
    rw [h₁, h₂] at hy
    have hr := fixed_grid_coordinate hdt (x.1 - o.1) hx hy (Nat.mod_lt _ hS)
    change ‖screenArcAt o S g x - screenArcAt o S g y‖ ≤ _
    rw [row_arc o x g hr, row_arc o y g (h₂ ▸ hr), h₁]
    apply edge_sample g (· + (1, 0)) _ hS ht
    · intro h
      simp [screenOwner, h₁, h₂, owner_step hS ht, Nat.div_eq_of_lt h]
    · intro h
      simp [screenOwner, h₁, h₂, owner_step hS ht, h, Nat.div_self hS, Prod.mk_add_mk]
  · let y := x + step t w 1
    have h₁ : y.1 - o.1 = x.1 - o.1 := by simp [y, step]
    have h₂ : y.2 - o.2 = x.2 - o.2 + 1 := hb _ _
    change (y.1 - o.1).val % S = 0 ∨ (y.2 - o.2).val % S = 0 at hy
    rw [h₁, h₂] at hy
    have hr := fixed_grid_coordinate hdw (x.2 - o.2) hx.symm hy.symm (Nat.mod_lt _ hS)
    change ‖screenArcAt o S g x - screenArcAt o S g y‖ ≤ _
    rw [column_arc o x g hr, column_arc o y g (h₁ ▸ hr), h₂]
    apply edge_sample g (· + (0, 1)) _ hS hw
    · intro h
      simp [screenOwner, h₁, h₂, owner_step hS hw, Nat.div_eq_of_lt h]
    · intro h
      simp [screenOwner, h₁, h₂, owner_step hS hw, h, Nat.div_self hS, Prod.mk_add_mk]

private theorem arc_norm (o x : Site t w) (g : ScreenLabels (Site a b)) :
    ‖screenArcAt o S g x‖ = 1 := by
  unfold screenArcAt
  dsimp only
  split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _

theorem norm_mul_sub_mul (a b c d : Quaternion ℝ) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by noncomm_ring]
  simpa only [norm_mul] using norm_add_le ((a - c) * b) (c * (b - d))

private theorem relative_step [NeZero t] [NeZero w] (hS : 0 < S)
    (ht : t = a * S) (hw : w = b * S) (o : Site t w) (old new : ScreenLabels (Site a b))
    (x : Site t w) (i : Fin 2) (hx : onScreenGrid o S x)
    (hy : onScreenGrid o S (x + step t w i)) :
    ‖screenRelativeArc o S old new x -
      screenRelativeArc o S old new (x + step t w i)‖ ≤ 8 * Real.pi / S := by
  have hv := norm_mul_sub_mul (screenArcAt o S new x) (star (screenArcAt o S old x))
    (screenArcAt o S new (x + step t w i)) (star (screenArcAt o S old (x + step t w i)))
  rw [Quaternion.norm_star, arc_norm, arc_norm, mul_one, one_mul, ← star_sub,
    Quaternion.norm_star] at hv
  have h := add_le_add (arc_step hS ht hw o new x i hx hy) (arc_step hS ht hw o old x i hx hy)
  exact hv.trans (h.trans_eq (by ring))

theorem unit_bond {x y : Site t w} (h : siteDist x y = 1) :
    (∃ i : Fin 2, y = x + step t w i) ∨ ∃ i : Fin 2, x = y + step t w i := by
  unfold siteDist at h
  have hc : ((x.1 - y.1).valMinAbs.natAbs = 1 ∧ (x.2 - y.2).valMinAbs.natAbs = 0) ∨
      ((x.1 - y.1).valMinAbs.natAbs = 0 ∧ (x.2 - y.2).valMinAbs.natAbs = 1) := by omega
  have hz {n : ℕ} (z : ZMod n) (h : z.valMinAbs.natAbs = 0) : z = 0 := by
    simpa using h
  have hsign {n : ℕ} (z : ZMod n) (h : z.valMinAbs.natAbs = 1) : z = 1 ∨ z = -1 := by
    have he := Int.natAbs_eq z.valMinAbs
    rw [h] at he
    rcases he with he | he
    · left
      simpa using congrArg (fun j : ℤ => (j : ZMod n)) he
    · right
      simpa using congrArg (fun j : ℤ => (j : ZMod n)) he
  rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h₂ := sub_eq_zero.mp (hz _ hy)
    rcases hsign _ hx with h₁ | h₁
    · exact Or.inr ⟨0, Prod.ext (sub_eq_iff_eq_add.mp h₁ |>.trans (add_comm _ _)) (by
        simpa [step] using h₂)⟩
    · refine Or.inl ⟨0, Prod.ext ?_ (by simpa [step] using h₂.symm)⟩
      change y.1 = x.1 + 1
      rw [← neg_sub, neg_eq_iff_eq_neg] at h₁
      simp [← sub_eq_iff_eq_add', h₁]
  · have h₁ := sub_eq_zero.mp (hz _ hx)
    rcases hsign _ hy with h₂ | h₂
    · exact Or.inr ⟨1, Prod.ext (by simpa [step] using h₁)
        (sub_eq_iff_eq_add.mp h₂ |>.trans (add_comm _ _))⟩
    · refine Or.inl ⟨1, Prod.ext (by simpa [step] using h₁.symm) ?_⟩
      change y.2 = x.2 + 1
      rw [← neg_sub, neg_eq_iff_eq_neg] at h₂
      simp [← sub_eq_iff_eq_add', h₂]

theorem relative_bond [NeZero t] [NeZero w] (hS : 0 < S)
    (ht : t = a * S) (hw : w = b * S) (o : Site t w) (old new : ScreenLabels (Site a b))
    {x y : Site t w} (hx : onScreenGrid o S x) (hy : onScreenGrid o S y)
    (h : siteDist x y = 1) :
    ‖screenRelativeArc o S old new x - screenRelativeArc o S old new y‖ ≤
      8 * Real.pi / S := by
  rcases unit_bond h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact relative_step hS ht hw o old new x i hx hy
  · rw [norm_sub_rev]
    exact relative_step hS ht hw o old new y i hy hx

end SigmaModel.ScreenRouting
