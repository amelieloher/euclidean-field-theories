module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.RefinementEstimates.Patch
import SigmaModel.Proofs.Compact.Margins.Distance
import SigmaModel.Proofs.Hist.RateRows.Geometry

/-!
# DelRefinementEstimates: prediction in a tracked square
Use exact agreement of a reflected coarse sample in a larger square, P2:L4467–4474.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

private theorem minimum_agree_near {g : Grid} {n : ℕ}
    {τ C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    {S : Config g.Y n → Config g.X n}
    (hmin : ∀ V ∈ chart τ, ∀ W ∈ chart τ, ∀ A : Finset g.Y, A.Nonempty →
      (∀ y ∉ A, V y = W y) → ∀ x, dist (S V x) (S W x) ≤
        C*Real.exp (-a*Hist.setDistance {g.index x} A))
    {V W : Config g.Y n} (hV : V ∈ chart τ) (hW : W ∈ chart τ)
    (x : g.X) (m : ℕ) (heq : ∀ y, siteDist y (g.index x) ≤ m → V y = W y) :
    dist (S V x) (S W x) ≤ C*Real.exp (-a*m) := by
  classical
  let A := Finset.univ.filter fun y => V y ≠ W y
  by_cases hA : A.Nonempty
  · have hoff (y : g.Y) (hy : y ∉ A) : V y = W y := by simpa [A] using hy
    have hA₀ : ({g.index x} : Finset g.Y).Nonempty := Finset.singleton_nonempty _
    obtain ⟨u, hu, v, hv, he⟩ := HistoryRateRows.exists_siteDist_eq_setDistance hA₀ hA
    rw [Finset.mem_singleton] at hu
    subst u
    have hv' : m < siteDist v (g.index x) :=
      lt_of_not_ge fun hab => (Finset.mem_filter.mp hv).2 (heq v hab)
    have hh : m ≤ Hist.setDistance {g.index x} A := by
      rw [he, Bg.PathGeometry.dist_comm]
      exact hv'.le
    refine (hmin V hV W hW A hA hoff x).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hh) (neg_nonpos.mpr ha))) hC
  · have heq' : V = W := by
      funext y
      by_contra hne
      exact hA ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    rw [heq', dist_self]
    positivity

/-- A tracked fine sample is close to the linear predictor of a reflected coarse sample. -/
theorem local_prediction {g : Grid} {n r : ℕ} (hR : 4*r+1 ≤ g.coarse)
    (o : g.Y) (V : Config g.Y n) (U : Config g.X n) (xSet : Set g.X)
    {τ C a d acc : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hd : 0 ≤ d) (hdt : d < τ)
    (hV : V ∈ chart τ) (hchord : ∀ e : Bond g.coarse, e.1 ∈ ball o r → chord V e ≤ d)
    (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (S : Config g.Y n → Config g.X n)
    (hS : ∀ W ∈ chart τ, (∀ e : Bond g.coarse, chord W e ≤ d) →
      ∀ x, ‖(S W x : Amb n)-g.predict φ K W x‖ ≤ C/2*d^2)
    (hmin : ∀ W ∈ chart τ, ∀ W' ∈ chart τ, ∀ A : Finset g.Y, A.Nonempty →
      (∀ y ∉ A, W y = W' y) → ∀ x, dist (S W x) (S W' x) ≤
        C*Real.exp (-a*Hist.setDistance {g.index x} A))
    (m : ℕ) (htrack : ∀ x ∈ xSet, dist (U x) (S V x) ≤ acc)
    (hroom : ∀ x ∈ xSet, ∀ y, siteDist y (g.index x) ≤ m → y ∈ ball o r) :
    ∃ W : Config g.Y n,
      (∀ y ∈ ball o r, W y = V y) ∧ (∀ e : Bond g.coarse, chord W e ≤ d) ∧
      ∀ x ∈ xSet, ‖(U x : Amb n)-g.predict φ K W x‖ ≤ acc+C/2*d^2+C*Real.exp (-a*m) := by
  obtain ⟨W, hW, hw⟩ := exists_chord_extension hR o V hd hchord
  refine ⟨W, hW, hw, fun x hx => ?_⟩
  have hcw : W ∈ chart τ := fun e => (hw e).trans_lt hdt
  have hlocal := minimum_agree_near hC ha hmin hV hcw x m
    (fun y hy => (hW y (hroom x hx y hy)).symm)
  have h₀ : ‖(U x : Amb n)-(S V x : Amb n)‖ ≤ acc := htrack x hx
  have h₁ : ‖(S V x : Amb n)-(S W x : Amb n)‖ ≤ C*Real.exp (-a*m) := hlocal
  have h₂ := hS W hcw hw x
  calc
    _ ≤ ‖(U x : Amb n)-(S V x : Amb n)‖ +
          ‖(S V x : Amb n)-g.predict φ K W x‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (U x : Amb n) (S V x : Amb n) (g.predict φ K W x)
    _ ≤ _ := by
      have htriangle := dist_triangle (S V x : Amb n) (S W x : Amb n) (g.predict φ K W x)
      simp only [dist_eq_norm] at htriangle
      linarith

end SigmaModel.DelRefinementEstimates
