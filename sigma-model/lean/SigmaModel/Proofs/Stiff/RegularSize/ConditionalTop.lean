module

public import SigmaModel.Proofs.Stiff.RegularSize.ConditionalRead
public import SigmaModel.Proofs.Stiff.RegularSize.TopContraction

/-! # Uniform block-side gain in the highest term of RegularSizeEstimate
(P2:L2659–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

/-- The pointwise highest derivative with all the rotations subtracted has the
required side dependence before taking any conditional expectation. -/
theorem conditional_top_contraction (d n : ℕ) (hn : 1 ≤ n) {a B csp : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hcsp : 0 < csp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (D : ConditionalData g d), g.Legal →
      2*(n : ℝ)*a ≤ csp*g.L →
      (∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) →
      g.PredictionBound D.φ D.incoming.K a B →
      0 < D.tests.τ → D.tests.τ ≤ 1 → D.tests.τ ≤ (g.L : ℝ)⁻¹ →
      ∀ V : Config g.Y (d+1), (∀ e, chord V e ≤ D.tests.τ) →
      (∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) →
      ∀ (E : Frame d g.X), Stiff.IsFrame (D.pred V) E → ∀ (z : EuclidCoords g.X d),
      ∀ (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
      ∀ F : Config g.X (d+1) → ℝ, ∀ M : ℝ, 0 ≤ M →
      (∀ (Z : Fin (n+1) → g.X) (u : Fin (n+1) → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ M * Real.exp (-csp * diameter Z)) →
      ∀ (I : Fin (n+1) → g.Y) (v : Fin (n+1) → Amb (d+1)), (∀ i, ‖v i‖ ≤ 1) →
      let J (i : Fin (n+1)) (x : g.X) :=
        jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![I i] ![v i]
      let w (x : g.X) (i : Fin n) (y : g.X) :=
        J i.succ y - tangentGenerator (q x) (J i.succ x) (q y)
      (∑ x : g.X, |iteratedFDeriv ℝ (n+1) (normalizedExtension F)
        (fun y => (q y : Amb (d+1))) (Fin.cons (Pi.single x (J 0 x)) (w x))|) ≤
        C * M * (g.L : ℝ)^(3 - ((n+1 : ℕ) : ℤ)) * Real.exp (-(a/4) * diameter I) := by
  let c := csp/(2*(n : ℝ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have he : 2 * (n : ℝ) * c = csp := by dsimp [c]; field_simp
  obtain ⟨A, hA, hread⟩ := conditional_read_rotation_difference d ha hB
  obtain ⟨C, hC, hcontr⟩ := corrected_top_contraction n ha hc
  refine ⟨C*A^(n+1), by positivity, ?_⟩
  intro g D hg hscale hrow hP hτ hτ₁ hτL V hV hp E hE z q hq F M hM hjet I v hv J w
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hscale' : a/g.L ≤ c := by
    apply (div_le_iff₀ hL).mpr
    dsimp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))]
    convert hscale using 1
    ring
  have hread' := hread g D hg hrow hP hτ hτ₁ hτL V hV hp E hE z
  have hv' (x : g.X) : ‖J 0 x‖ ≤ A * Real.exp (-a * siteDist (g.index x) (I 0)) :=
    (hread' x x (I 0) (v 0) (hv 0)).1
  have hw (x : g.X) (i : Fin n) (y : g.X) :
      ‖w x i y‖ ≤ A * ((siteDist x y : ℝ) / g.L) *
        Real.exp (a * siteDist x y / g.L - a * siteDist (g.index x) (I i.succ)) := by
    dsimp only [w, J]
    rw [hq x, hq y]
    exact (hread' x y (I i.succ) (v i.succ) (hv i.succ)).2
  have h := hcontr g hg hscale' (d+1) F q I (J 0) w A M hA.le hM
    (by rw [he]; exact hjet) hv' hw
  refine h.trans_eq ?_
  rw [show (3 - ((n+1 : ℕ) : ℤ)) = (2 : ℤ) - (n : ℤ) by push_cast; ring]
  simp only [zpow_sub₀ hL.ne', zpow_natCast]
  rw [mul_comm M (A^(n+1)), ← mul_assoc C]
  norm_num

end SigmaModel.RegularSizeEstimate
