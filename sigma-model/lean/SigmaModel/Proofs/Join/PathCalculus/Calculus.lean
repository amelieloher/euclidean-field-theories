module

public import SigmaModel.Statements.Join.PathCalculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# JoinPathCalculus (L4, P2:L4070–4074, L4156–4160, L4370–4372)
Reversal, concatenation and padding of local paths.
-/

public section

namespace SigmaModel
open Compact

namespace JoinPathCalculus

variable {p : ℕ} {Q P : Finset (Site p p)} {q v w : Config (Site p p) 3}
variable {l m h h' : ℝ}

private theorem reverse : JoinPath Q P q v l h → JoinPath Q P v q l h := by
  rintro ⟨hl, f, h0, h1, hs, ha, hE⟩
  refine ⟨hl, fun t => f (l - t), by simpa using h1, by simpa using h0, ?_, ?_, ?_⟩
  · intro t ht x hx
    show f (l - t) x = v x
    rw [hs (l - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x hx, ← h1, hs l ⟨hl, le_rfl⟩ x hx]
  · intro s hs' t ht x
    have := ha (l - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (l - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
    refine this.trans (le_of_eq ?_)
    rw [show l - s - (l - t) = -(s - t) by ring, abs_neg]
  · intro t ht; exact hE _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem concat :
    JoinPath Q P q v l h → JoinPath Q P v w m h → JoinPath Q P q w (l + m) h := by
  rintro ⟨hl, f, f0, f1, fs, fa, fE⟩ ⟨hm, g, g0, g1, gs, ga, gE⟩
  have hv : ∀ x ∉ P, v x = q x := fun x hx => by rw [← f1]; exact fs l ⟨hl, le_rfl⟩ x hx
  set F : ℝ → Config (Site p p) 3 := fun t => if t ≤ l then f t else g (t - l) with hF
  have cross : ∀ s ∈ Set.Icc 0 (l + m), ∀ t ∈ Set.Icc 0 (l + m), s ≤ t → ∀ x,
      InnerProductGeometry.angle (F s x : Amb 3) (F t x : Amb 3) ≤ t - s := by
    intro s hs t ht hst x
    by_cases h1 : t ≤ l
    · have h2 : s ≤ l := hst.trans h1
      simp only [hF, h1, h2, ite_true]
      refine (fa s ⟨hs.1, h2⟩ t ⟨ht.1, h1⟩ x).trans (le_of_eq ?_)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    · by_cases h2 : s ≤ l
      · simp only [hF, h1, h2, ite_true, ite_false]
        have a1 := fa s ⟨hs.1, h2⟩ l ⟨hl, le_rfl⟩ x
        have a2 := ga 0 ⟨le_rfl, hm⟩ (t - l) ⟨by linarith [not_le.1 h1], by linarith [ht.2]⟩ x
        rw [f1] at a1; rw [g0] at a2
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at a1
        rw [abs_sub_comm, abs_of_nonneg (by linarith [not_le.1 h1])] at a2
        have := InnerProductGeometry.angle_le_angle_add_angle
          (f s x : Amb 3) (v x : Amb 3) (g (t - l) x : Amb 3)
        linarith
      · simp only [hF, h1, h2, ite_false]
        refine (ga (s - l) ⟨by linarith [not_le.1 h2], by linarith [hs.2]⟩ (t - l)
          ⟨by linarith [not_le.1 h1], by linarith [ht.2]⟩ x).trans (le_of_eq ?_)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  refine ⟨by linarith, F, by simp [hF, hl, f0], ?_, ?_, ?_, ?_⟩
  · by_cases h1 : l + m ≤ l
    · have : m = 0 := by linarith
      subst this; simp only [hF, add_zero, le_refl, ite_true]; rw [f1, ← g0, g1]
    · simp only [hF, h1, ite_false]; rw [add_sub_cancel_left, g1]
  · intro t ht x hx
    by_cases h1 : t ≤ l
    · simp only [hF, h1, ite_true]; exact fs t ⟨ht.1, h1⟩ x hx
    · simp only [hF, h1, ite_false]
      rw [gs (t - l) ⟨by linarith [not_le.1 h1], by linarith [ht.2]⟩ x hx, hv x hx]
  · intro s hs t ht x
    rcases le_total s t with h1 | h1
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact cross s hs t ht h1 x
    · rw [abs_of_nonneg (by linarith), InnerProductGeometry.angle_comm]; exact cross t ht s hs h1 x
  · intro t ht
    by_cases h1 : t ≤ l
    · simp only [hF, h1, ite_true]; exact fE t ⟨ht.1, h1⟩
    · simp only [hF, h1, ite_false]
      exact gE (t - l) ⟨by linarith [not_le.1 h1], by linarith [ht.2]⟩

private theorem pad :
    JoinPath Q P q v l h → l ≤ m → h ≤ h' →
    ∀ P' : Finset (Site p p), P ⊆ P' → JoinPath Q P' q v m h' := by
  rintro ⟨hl, f, f0, f1, fs, fa, fE⟩ hlm hh P' hP
  refine ⟨hl.trans hlm, fun t => f (min t l), by simp [hl, f0], by simp [hlm, f1], ?_, ?_, ?_⟩
  · intro t ht x hx; exact fs _ ⟨le_min ht.1 hl, min_le_right _ _⟩ x (fun h => hx (hP h))
  · intro s hs t ht x
    exact (fa _ ⟨le_min hs.1 hl, min_le_right _ _⟩ _ ⟨le_min ht.1 hl, min_le_right _ _⟩ x).trans
      (abs_min_sub_min_le_max s l t l |>.trans (by simp))
  · intro t ht; exact (fE _ ⟨le_min ht.1 hl, min_le_right _ _⟩).trans hh

end JoinPathCalculus

theorem JoinPathCalculus.proof : JoinPathCalculus.Stmt := by
  intro p Q P q v w l m h h'
  exact ⟨JoinPathCalculus.reverse, JoinPathCalculus.concat, JoinPathCalculus.pad⟩

end SigmaModel
