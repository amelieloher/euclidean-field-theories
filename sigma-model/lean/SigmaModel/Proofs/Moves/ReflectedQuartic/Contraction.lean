module

public import SigmaModel.Proofs.Moves.ReflectedQuartic.Geometry
public import SigmaModel.Proofs.Moves.ReflectedQuartic.Path
import SigmaModel.Proofs.Compact.Increment.Geometry
import SigmaModel.Proofs.Compact.Quartic.Geometry

/-! Uniform summation of the clamped reflected increments, P2:L1212–1221. -/

public section

namespace SigmaModel.ReflectedQuartic

open Compact CompactQuartic Set
open scoped BigOperators

noncomputable section

variable {R n : ℕ} [NeZero R]

def clampStep {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) (hR : 2 * m + 1 < R) (b₁ b₂ : Bool)
    (l k : ℕ) : SpinStep R n w where
  start := field q a m b₁ b₂ l k
  finish := field q a m b₁ b₂ (l + 1) k
  chords := field_chord h hR b₁ b₂ l k
  close := field_level h b₁ b₂ l k

omit [NeZero R] in
private theorem axis_triangle (x y z : ZMod R) :
    (x - z).valMinAbs.natAbs ≤ (x - y).valMinAbs.natAbs + (y - z).valMinAbs.natAbs := by
  rw [show x - z = (x - y) + (y - z) by abel]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

omit [NeZero R] in
private theorem far_second {o x y : Site R R} {m : ℕ}
    (hx : 12 * m < siteDist x o) (h₁ : (x.1 - o.1).valMinAbs.natAbs ≤ 2 * m)
    (hy : siteDist y x ≤ siteDist x o / 2) :
    2 * m < (y.2 - o.2).valMinAbs.natAbs := by
  have htri := axis_triangle x.2 y.2 o.2
  have he : (x.2 - y.2).valMinAbs.natAbs = (y.2 - x.2).valMinAbs.natAbs := by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  rw [he] at htri
  unfold siteDist at hx hy
  omega

private theorem clamp_fixed {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) (hR : 2 * m + 1 < R) (b₁ b₂ : Bool)
    (l k : ℕ) {x : Site R R}
    (hx : 2 * m < (x.1 - doubleStart a.1 m b₁).valMinAbs.natAbs) :
    (clampStep h hR b₁ b₂ l k).finish x = (clampStep h hR b₁ b₂ l k).start x := by
  simp only [clampStep, field_apply, axisPoint_exterior _ _ _ _ _ hx]

private theorem clamp_agree {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w : ℝ}
    (h : SquareChords q a m w) (hR : 2 * m + 1 < R) (b₁ b₂ : Bool)
    (l : ℕ) {x : Site R R}
    (hx : 2 * m < (x.2 - doubleStart a.2 m b₂).valMinAbs.natAbs) :
    (clampStep h hR b₁ b₂ l m).start x = (clampStep h hR b₁ b₂ l 0).start x ∧
    (clampStep h hR b₁ b₂ l m).finish x = (clampStep h hR b₁ b₂ l 0).finish x := by
  simp only [clampStep, field_apply, axisPoint_exterior _ _ _ _ _ hx, and_self]

private theorem tail_scale {m d : ℕ} (hm : 2 ≤ m) (hd : 12 * m < d) {r : ℝ}
    (hr : 0 < r) :
    Real.exp (-r * (↑(d / 2) : ℝ)) ≤ Real.exp (-r * m) * Real.exp (-(r / 6) * d) := by
  have hh : 6 * m + d ≤ 6 * (d / 2) := by omega
  have hh' : 6 * (m : ℝ) + d ≤ 6 * (↑(d / 2) : ℝ) := by exact_mod_cast hh
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

private theorem near_card (o : Site R R) {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ.filter fun x : Site R R => siteDist x o ≤ 12 * m).card : ℝ) ≤
      625 * (m : ℝ) ^ 2 := by
  have hs : Finset.univ.filter (fun x : Site R R => siteDist x o ≤ 12 * m) ⊆
      ball o (12 * m) := by
    intro x hx
    exact ball_contains_dist o x _ (by
      rw [Bg.PathGeometry.dist_comm]
      exact (Finset.mem_filter.mp hx).2)
  have hc := (Finset.card_le_card hs).trans (ball_card_le_square o (12 * m))
  have hc' : ((Finset.univ.filter fun x : Site R R => siteDist x o ≤ 12 * m).card : ℝ) ≤
      (24 * (m : ℝ) + 1) ^ 2 := by
    have h' : ((Finset.univ.filter fun x : Site R R => siteDist x o ≤ 12 * m).card : ℝ) ≤
        (2 * (12 * (m : ℝ)) + 1) ^ 2 := by exact_mod_cast hc
    convert h' using 1
    ring
  refine hc'.trans ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ (25 * (m : ℝ)) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- Split the site sum into a square of radius O(m) and a radial exponential tail. -/
private theorem budget_sum (o : Site R R) {m : ℕ} (hm : 1 ≤ m)
    {A E M r : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hM : ∑ x, Real.exp (-(r / 6) * siteDist o x) ≤ M) :
    (∑ x : Site R R, if siteDist x o ≤ 12 * m then A
      else E * Real.exp (-(r / 6) * siteDist o x)) ≤
      625 * (m : ℝ) ^ 2 * A + E * M := by
  calc
    _ ≤ ∑ x : Site R R, ((if siteDist x o ≤ 12 * m then A else 0) +
        E * Real.exp (-(r / 6) * siteDist o x)) := by
      apply Finset.sum_le_sum
      intro x _
      split
      · simp only [le_add_iff_nonneg_right]
        positivity
      · simp
    _ = ((Finset.univ.filter fun x : Site R R => siteDist x o ≤ 12 * m).card : ℝ) * A +
        E * ∑ x, Real.exp (-(r / 6) * siteDist o x) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      simp [Bg.PathGeometry.dist_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (near_card o hm) hA)
      (mul_le_mul_of_nonneg_left hM hE)

/-- Quantitative bound for a pair of clamp steps. -/
theorem clamp_increment {q : Config (Site R R) n} {a : Site R R} {m : ℕ} {w V : ℝ}
    (h : SquareChords q a m w) (hm : 2 ≤ m) (hR : 2 * m + 1 < R)
    (hf : FoldBounds n V) (hV : 0 < V) (b₁ b₂ : Bool) (l : ℕ)
    {τ B r A M : ℝ} (hB : 0 < B) (hr : 0 < r) (hA : 0 < A)
    (hwτ : 3 * w < τ) (hw : w ≤ 1 / 2)
    (W : Config (Site R R) n → ℝ) (hW : IsRegularEnergy τ B r W)
    (hj : ∀ p ∈ chart τ, (∀ e, chord p e ≤ 3 * w) →
      ∀ x v, ‖v‖ ≤ 1 → |jet W p ![x] ![v]| ≤ A * (3 * w) ^ 3)
    (hM : ∀ o : Site R R, ∑ x, Real.exp (-(r / 6) * siteDist o x) ≤ M) :
    |(W (field q a m b₁ b₂ (l + 1) m) - W (field q a m b₁ b₂ (l + 1) 0)) -
      (W (field q a m b₁ b₂ l m) - W (field q a m b₁ b₂ l 0))| ≤
      625 * (m : ℝ) ^ 2 * (2 * (A * (3 * w) ^ 3 * (V * w))) +
        (B * V * Real.exp (-r * m)) * M := by
  let P := clampStep h hR b₁ b₂ l m
  let Q := clampStep h hR b₁ b₂ l 0
  let o : Site R R := (doubleStart a.1 m b₁, doubleStart a.2 m b₂)
  let b (x : Site R R) := if siteDist x o ≤ 12 * m then 2 * (A * (3 * w) ^ 3 * (V * w))
    else (B * V * Real.exp (-r * m)) * Real.exp (-(r / 6) * siteDist o x)
  have hw₀ := h.nonneg
  have hlocal (T : SpinStep R n w) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      |T.contribution W t x| ≤ A * (3 * w) ^ 3 * (V * w) := by
    apply T.contribution_bound hf hV.le W t ht x (by positivity)
    exact hj _ (fun e => (T.config_chord hf t ht e).trans_lt hwτ)
      (T.config_chord hf t ht) x
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      |P.contribution W t x - Q.contribution W t x| ≤ b x := by
    by_cases hx : siteDist x o ≤ 12 * m
    · rw [show b x = 2 * (A * (3 * w) ^ 3 * (V * w)) by simp [b, hx]]
      exact (abs_sub _ _).trans (by linarith [hlocal P t ht x, hlocal Q t ht x])
    · have hx' : 12 * m < siteDist x o := by omega
      simp only [b, ite_eq_right hx]
      by_cases h₁ : (x.1 - o.1).valMinAbs.natAbs ≤ 2 * m
      · have hagree (y : Site R R) (hy : siteDist y x ≤ siteDist x o / 2) :=
          clamp_agree h hR b₁ b₂ l (far_second hx' h₁ hy)
        refine (P.contribution_agree Q hf hV.le hB.le W hW hwτ t ht x
          (siteDist x o / 2) hagree).trans ?_
        have hscale := tail_scale hm hx' hr
        have hscale' : Real.exp (-r * (↑(siteDist x o / 2) : ℝ)) ≤
            Real.exp (-r * m) * Real.exp (-(r / 6) * siteDist o x) := by
          rw [Bg.PathGeometry.dist_comm o x]
          exact hscale
        calc
          _ ≤ B * (Real.exp (-r * m) * Real.exp (-(r / 6) * siteDist o x)) * (V * w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' hB.le) (by positivity)
          _ ≤ _ := by
            have hw1 : w ≤ 1 := by linarith
            calc
              _ = (B * V * Real.exp (-r * m) * Real.exp (-(r / 6) * siteDist o x)) * w := by ring
              _ ≤ _ := mul_le_of_le_one_right (by positivity) hw1
      · have h₁' : 2 * m < (x.1 - o.1).valMinAbs.natAbs := by omega
        rw [P.contribution_zero W t x (clamp_fixed h hR b₁ b₂ l m h₁'),
          Q.contribution_zero W t x (clamp_fixed h hR b₁ b₂ l 0 h₁'), sub_zero, abs_zero]
        positivity
  have hi := P.paired_increment Q hf hW hwτ hw b hb
  refine hi.trans ?_
  exact budget_sum o (by omega) (by positivity) (by positivity) (hM o)

end

end SigmaModel.ReflectedQuartic
