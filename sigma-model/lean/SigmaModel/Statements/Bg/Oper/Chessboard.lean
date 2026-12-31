module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# b.chessboard

u.s89.chessboard-law supplies both inequalities from opposite cuts, using alternating mirror
orientations (L2799–L2803). The applications use tiles of side two (L2805) and side W
(L3220–L3229). See S89.chessboard.
There is no estimate constant. The half-periods are positive as in the tiling.
-/

@[expose] public section

open Finset

namespace SigmaModel.Bg

universe u

/-- Reflection in the opposite cuts just before columns c and c + a. -/
def Chessboard.reflect {a : ℕ} (c x : ZMod (2 * a)) : ZMod (2 * a) :=
  2 * c - 1 - x

/-- Disseminate the labels from the half starting at c. -/
def Chessboard.plus {a : ℕ} {F : Type*} (c : ZMod (2 * a)) (f : ZMod (2 * a) → F)
    (x : ZMod (2 * a)) : F :=
  if (x - c).val < a then f x else f (Chessboard.reflect c x)

/-- Disseminate the labels from the other half. -/
def Chessboard.minus {a : ℕ} {F : Type*} (c : ZMod (2 * a)) (f : ZMod (2 * a) → F)
    (x : ZMod (2 * a)) : F :=
  if (x - c).val < a then f (Chessboard.reflect c x) else f x

/-- Chessboard bound in integer-power form, including tests with zero expectation. -/
def Chessboard.Stmt : Prop :=
  ∀ (a b : ℕ) [NeZero a] [NeZero b] (F : Type u)
    (Φ : (ZMod (2 * a) → ZMod (2 * b) → F) → ℝ),
    (∀ f, 0 ≤ Φ f) →
    (∀ c f, Φ f ^ 2 ≤ Φ (Chessboard.plus c f) * Φ (Chessboard.minus c f)) →
    (∀ c f, Φ f ^ 2 ≤
      Φ (fun x => Chessboard.plus c (f x)) * Φ (fun x => Chessboard.minus c (f x))) →
    ∀ f, Φ f ^ (2 * a * (2 * b)) ≤ ∏ x, ∏ y, Φ (fun _ _ => f x y)

end SigmaModel.Bg

