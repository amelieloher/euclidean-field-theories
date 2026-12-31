module

public import SigmaModel.Proofs.Del.ChildInsertionPath.Estimates

/-!
# The fields along the path

Every field of the path equals the first output outside the flattened square about the child
corner and has chords of order `1/s` on a larger square (P2:L4021–4045). Such a field lies in the
chart with a margin, all penalties of such fields agree, and the arcs between them satisfy the
speed bound of `compactArc`.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

variable {c : Consts} {s : ℝ} {g : Grid}

/-- A field of the path about the face `p`, with base `X`. -/
structure Tame (c : Consts) (s : ℝ) (g : Grid) (p : g.Y) (X q : Config g.X 3) : Prop where
  off : ∀ x, ¬ Near (refineCorner g p) (radO c s) x → q x = X x
  chords : ∀ e : Bond g.fine, Near (refineCorner g p) (radB c s) e.1 →
    Near (refineCorner g p) (radB c s) e.tip → chord q e ≤ c.kc / s

/-- The radius of the square on which a path may move the field. -/
@[expose] noncomputable def radP (c : Consts) (s : ℝ) : ℕ := Nat.ceil (6 * c.L * c.D * s) + 2

section

variable (hc : c.Good) (hL : Large c s)
include hc hL

theorem radO_bounds :
    5 * (c.L * c.D * s) ≤ radO c s ∧ (radO c s : ℝ) ≤ 5 * (c.L * c.D * s) + 1 := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have e : 5 * c.L * c.D * s = 5 * (c.L * c.D * s) := by ring
  unfold radO
  rw [e]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩

theorem radB_bounds :
    8 * (c.L * c.D * s) ≤ radB c s ∧ (radB c s : ℝ) ≤ 8 * (c.L * c.D * s) + 1 := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have e : 8 * c.L * c.D * s = 8 * (c.L * c.D * s) := by ring
  unfold radB
  rw [e]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩

theorem radP_bounds :
    6 * (c.L * c.D * s) + 2 ≤ radP c s ∧ (radP c s : ℝ) ≤ 6 * (c.L * c.D * s) + 3 := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have e : 6 * c.L * c.D * s = 6 * (c.L * c.D * s) := by ring
  unfold radP
  rw [e]
  have h3 := Nat.le_ceil (6 * (c.L * c.D * s))
  have h4 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 6 * (c.L * c.D * s) by linarith)
  push_cast
  constructor <;> linarith

theorem radO_succ_le : radO c s + 1 ≤ radB c s := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have h3 := (radO_bounds hc hL).2
  have h4 := (radB_bounds hc hL).1
  have key : ((radO c s + 1 : ℕ) : ℝ) ≤ radB c s := by
    push_cast
    linarith
  exact_mod_cast key

theorem radO_le_radP : radO c s ≤ radP c s := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have h3 := (radO_bounds hc hL).2
  have h4 := (radP_bounds hc hL).1
  have key : (radO c s : ℝ) ≤ radP c s := by linarith
  exact_mod_cast key

variable {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3} {U : Config g.X 3 → ℝ}
  {K : Matrix g.X g.X ℝ} {Sstar : Config g.Y 3 → Config g.X 3}
  (hd : Data c s g φ ψ frame U K Sstar)
include hd

theorem fine_big (n : ℕ) (h : (n : ℝ) ≤ 20 * (c.L * c.D * s)) : 1000 * n + 1000 < g.fine := by
  have h1 := coarse_big hc hL hd n h
  have h2 := coarse_le_fine hc hd
  omega

theorem radB_lt : 1000 * radB c s + 1000 < g.fine := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have h3 := (radB_bounds hc hL).2
  exact fine_big hc hL hd _ (by linarith)

omit hd in
/-- A bond which meets the flattened square has both ends in the large square. -/
theorem bond_near {p : g.Y} (e : Bond g.fine)
    (h : Near (refineCorner g p) (radO c s) e.1 ∨ Near (refineCorner g p) (radO c s) e.tip) :
    Near (refineCorner g p) (radB c s) e.1 ∧ Near (refineCorner g p) (radB c s) e.tip := by
  have h1 := radO_succ_le hc hL
  rcases h with h | h
  · exact ⟨near_mono h (by omega), near_mono (near_trans h (near_tip e)) h1⟩
  · exact ⟨near_mono (near_trans h (near_symm (near_tip e))) h1, near_mono h (by omega)⟩

variable {p : g.Y} {X q q' : Config g.X 3} (hX : Ecut c.tests.rate X < 3 * c.tests.T)
include hX

theorem Tame.chord_le (h : Tame c s g p X q) (e : Bond g.fine) : chord q e ≤ c.tests.τ / 8 := by
  by_cases hn : Near (refineCorner g p) (radB c s) e.1 ∧
      Near (refineCorner g p) (radB c s) e.tip
  · exact (small_of_theta hL (h.chords e hn.1 hn.2)).1
  · have h1 : ¬ Near (refineCorner g p) (radO c s) e.1 := fun h =>
      hn (bond_near hc hL e (Or.inl h))
    have h2 : ¬ Near (refineCorner g p) (radO c s) e.tip := fun h =>
      hn (bond_near hc hL e (Or.inr h))
    have e' : chord q e = chord X e := by
      unfold chord
      rw [h.off _ h1, h.off _ h2]
    rw [e']
    exact hd.chordX X hX e

theorem Tame.mem_chart (h : Tame c s g p X q) : q ∈ Compact.chart c.tests.τ := by
  intro e
  have := h.chord_le hc hL hd hX e
  have := hc.τ
  linarith

omit hd hX in
theorem Tame.V_eq (h : Tame c s g p X q) (h' : Tame c s g p X q') :
    c.tests.V q = c.tests.V q' := by
  have hθ : c.theta ≤ min c.tests.δ 1 := min_le_right _ _
  have hs := scale_pos hc hL
  refine V_eq_of_small c.tests hc.δ (Compact.ball (refineCorner g p) (radO c s))
    (fun x hx => ?_) (θ := c.theta) (hθ.trans (min_le_right _ _))
    (hθ.trans (min_le_left _ _)) (fun e he => ?_)
  · rw [mem_ball_iff] at hx
    rw [h.off x hx, h'.off x hx]
  · rw [mem_ball_iff, mem_ball_iff] at he
    have hn := bond_near hc hL e he
    exact ⟨(h.chords e hn.1 hn.2).trans hL.theta, (h'.chords e hn.1 hn.2).trans hL.theta⟩

/-- The margin of the path fields, P2:L4042–4045. -/
theorem Tame.margin (h : Tame c s g p X q) :
    Del.marginAt c.tests (Compact.ball (refineCorner g p) (radP c s))
      (min (c.tests.τ / 8) (c.tests.ε / 4)) q := by
  intro v hv
  have hτ := hc.τ
  have hε := hc.chordε
  have hδτ : min (c.tests.τ / 8) (c.tests.ε / 4) ≤ c.tests.τ / 8 := min_le_left _ _
  have hδε : min (c.tests.τ / 8) (c.tests.ε / 4) ≤ c.tests.ε / 4 := min_le_right _ _
  have hchord (e : Bond g.fine) : chord v e ≤ chord q e + 2 * dist q v := by
    have key (x : g.X) : ‖(v x : Amb 3) - q x‖ ≤ dist q v := by
      rw [← dist_eq_norm, ← Subtype.dist_eq, dist_comm]
      exact dist_le_pi_dist q v x
    have a := norm_sub_le_norm_sub_add_norm_sub (v e.1 : Amb 3) (q e.1 : Amb 3) (v e.tip : Amb 3)
    have b := norm_sub_le_norm_sub_add_norm_sub (q e.1 : Amb 3) (q e.tip : Amb 3)
      (v e.tip : Amb 3)
    have k1 := key e.1
    have k2 := key e.tip
    rw [norm_sub_rev] at k2
    unfold chord
    linarith
  refine ⟨fun e => ?_, fun x hx => ?_⟩
  · have h1 := hchord e
    have h2 := h.chord_le hc hL hd hX e
    linarith
  · have h0 : c.tests.Ezero v x = 0 := by
      unfold Tests.Ezero
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hxe
      swap
      · rfl
      obtain ⟨e', he', hxe'⟩ := hx
      have hrad : radP c s + 2 * c.tests.rcut + 3 ≤ radB c s := by
        have h1 := (radP_bounds hc hL).2
        have h2 := (radB_bounds hc hL).1
        have h3 := hL.rcut
        have h4 : s ≤ c.L * c.D * s := by
          refine le_mul_of_one_le_left (scale_pos hc hL).le ?_
          have h5 : (1 : ℝ) ≤ c.L := by
            have := hc.L
            exact_mod_cast (by omega : 1 ≤ c.L)
          exact one_le_mul_of_one_le_of_one_le h5 hc.D
        have key : ((radP c s + 2 * c.tests.rcut + 3 : ℕ) : ℝ) ≤ radB c s := by
          push_cast
          have := hL.hundred
          linarith
        exact_mod_cast key
      have near_end (x y : g.X) (f : Bond g.fine) (h : bondDistance x f ≤ c.tests.rcut)
          (hy : y = f.1 ∨ y = f.tip) : Near y (c.tests.rcut + 1) x := by
        unfold bondDistance at h
        rcases min_le_iff.mp h with h | h
        · have h1 := near_symm (near_of_siteDist_le h)
          rcases hy with rfl | rfl
          · exact near_mono h1 (by omega)
          · exact near_mono (near_trans (near_symm (near_tip f)) h1) (by omega)
        · have h1 := near_symm (near_of_siteDist_le h)
          rcases hy with rfl | rfl
          · exact near_mono (near_trans (near_tip f) h1) (by omega)
          · exact near_mono h1 (by omega)
      have hxc : Near (refineCorner g p) (radP c s + (c.tests.rcut + 1)) x := by
        rcases he' with he' | he'
        · rw [mem_ball_iff] at he'
          exact near_trans he' (near_end x e'.1 e' hxe' (Or.inl rfl))
        · rw [mem_ball_iff] at he'
          exact near_trans he' (near_end x e'.tip e' hxe' (Or.inr rfl))
      have hend (y : g.X) (hy : y = e.1 ∨ y = e.tip) :
          Near (refineCorner g p) (radB c s) y := by
        have h1 := near_trans hxc (near_symm (near_end x y e hxe hy))
        exact near_mono h1 (by omega)
      have hq := h.chords e (hend _ (Or.inl rfl)) (hend _ (Or.inr rfl))
      have h2 := (small_of_theta hL hq).2.1
      have h3 : chord v e ≤ c.tests.ε := by
        have h4 := hchord e
        linarith
      rw [c.tests.chordCut.one _ h3, sub_self, mul_zero]
    unfold Tests.χ
    rw [h0, zero_div]
    exact c.tests.cut.one _ zero_le_one

/-- A family of path fields with controlled speed is a compact arc. -/
theorem Tame.compactArc {γ : ℝ → Config g.X 3} {q₀ q₁ : Config g.X 3} {height : ℝ}
    (h0 : γ 0 = q₀) (h1 : γ 1 = q₁) (ht : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tame c s g p X (γ t))
    (hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, spinEnergy c.tests U (γ t) ≤ height)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(γ t x : Amb 3) - γ u x‖ ≤ c.arc / 2 * |t - u|)
    (harc : 0 < c.arc) :
    Del.compactArc c.tests (Compact.ball (refineCorner g p) (radP c s))
      (spinEnergy c.tests U) height (min (c.tests.τ / 8) (c.tests.ε / 4)) c.arc q₀ q₁ := by
  have mem (a : ℝ) (ha : a ∈ Set.Icc 0 c.arc) : a / c.arc ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 harc.le, (div_le_one harc).mpr ha.2⟩
  have zero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  refine ⟨harc.le, fun a => γ (a / c.arc), by simp [h0], by simp [div_self harc.ne', h1],
    fun a ha => ⟨fun x hx => ?_, (ht _ (mem a ha)).margin hc hL hd hX, hE _ (mem a ha)⟩,
    fun a ha b hb x => ?_⟩
  · rw [mem_ball_iff] at hx
    have hx' : ¬ Near (refineCorner g p) (radO c s) x := fun h =>
      hx (near_mono h (radO_le_radP hc hL))
    have e0 := (ht 0 zero_mem).off x hx'
    rw [h0] at e0
    change q₀ x = γ (a / c.arc) x
    rw [(ht _ (mem a ha)).off x hx', e0]
  · refine (angle_le_two_norm_sub _ _ (norm_eq_of_mem_sphere _)
      (norm_eq_of_mem_sphere _)).trans ?_
    have h2 := hspeed _ (mem a ha) _ (mem b hb) x
    have e : c.arc / 2 * |a / c.arc - b / c.arc| = |a - b| / 2 := by
      rw [← sub_div, abs_div, abs_of_pos harc]
      field_simp
    rw [e] at h2
    linarith

end

end SigmaModel.DelChildInsertionPath
