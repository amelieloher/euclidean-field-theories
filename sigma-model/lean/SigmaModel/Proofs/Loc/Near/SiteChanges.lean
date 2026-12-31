module

public import SigmaModel.Statements.Loc.Differences
public import SigmaModel.Proofs.Loc.Near.FrozenMasks
import Mathlib.Tactic.Ring

/-! One-site comparisons and their telescoping for `LocDerivativeNear` (L2975–L2988,
L3002–L3006). -/

public section

namespace SigmaModel.LocNear

open Classical in
private theorem on_finset {G : Type} {n : ℕ} (S : Finset G) (base : Config G n)
    (Φ : Config G n → ℝ) (ε u err : ℝ)
    (hstep : ∀ x ∈ S, ∀ q v, LocRegionNear base q ε u →
      LocRegionNear base (Function.update q x v) ε u →
        |Φ (Function.update q x v) - Φ q| ≤ err)
    (q : Config G n) (hnear : LocRegionNear base q ε u)
    (hfix : ∀ x ∉ S, q x = base x) :
    |Φ q - Φ base| ≤ S.card * err := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty =>
    have heq : q = base := funext fun x => hfix x (by simp)
    simp [heq]
  | insert x S hx ih =>
    let p := Function.update q x (base x)
    have hp : LocRegionNear base p ε u := by
      intro y
      by_cases hy : y = x
      · have h0 : 0 ≤ ε * u / 8 := (norm_nonneg _).trans (hnear y)
        simpa [hy, p] using h0
      · simpa [p, Function.update_of_ne hy] using hnear y
    have hfixp : ∀ y ∉ S, p y = base y := by
      intro y hy
      by_cases he : y = x
      · simp [p, he]
      · simp [p, Function.update_of_ne he, hfix y (by simp [he, hy])]
    have heq : Function.update p x (q x) = q := by
      simp [p, Function.update_idem]
    have hn : LocRegionNear base (Function.update p x (q x)) ε u := by rwa [heq]
    have h := hstep x (Finset.mem_insert_self _ _) p (q x) hp hn
    rw [heq] at h
    have hp' := ih (fun y hy => hstep y (Finset.mem_insert_of_mem hy)) p hp hfixp
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc
      _ = |(Φ q - Φ p) + (Φ p - Φ base)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h hp').trans_eq (add_comm _ _))

open Classical in
theorem frozen_cover_change {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b u ε err : ℝ) (F : TermFamily ℝ n G)
    (V : WeightFamily ℝ n G) (S : Finset G) (base q : Config G n) (U : Config G n → ℝ)
    (hu : 0 ≤ u) (hε : ε ≤ 1) (hR : 0 < K.geom.rStar)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff base e‖ ≤ u / 2)
    (hcover : ∃ c : ℝ, ∀ z, T.coverSum V u z =
      Real.exp (c - U z - locExponent T K i b u F false 0 z z))
    (hstep : ∀ x ∈ S, ∀ q v, LocRegionNear base q ε u →
      LocRegionNear base (Function.update q x v) ε u →
      |Real.log (T.coverSum V u (Function.update q x v)) - Real.log (T.coverSum V u q)| ≤ err)
    (hnear : LocRegionNear base q ε u) (hfixed : ∀ x ∉ S, q x = base x) :
    |(U q + locExponent T K i b u F false 0 base q) -
      (U base + locExponent T K i b u F false 0 base base)| ≤ S.card * err := by
  classical
  have h := on_finset S base (fun z => Real.log (T.coverSum V u z)) ε u err hstep q hnear hfixed
  rcases hcover with ⟨c, hc⟩
  simp only [hc, Real.log_exp] at h
  rw [frozen_eq_pointwise T K i b u F base q hu hR
    (short_chord_after_changes T base q S u ε hu hε hnear hfixed hshort)]
  convert h using 1
  rw [← abs_neg ((c - U q - _) - (c - U base - _))]
  congr 1
  ring

end SigmaModel.LocNear
