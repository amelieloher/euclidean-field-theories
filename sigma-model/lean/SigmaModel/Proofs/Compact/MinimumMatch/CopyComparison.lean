module

public import SigmaModel.Proofs.Compact.MinimumMatch.Setup
public import SigmaModel.Proofs.Compact.MinimumMatch.Copy
public import SigmaModel.Proofs.Compact.MinimumMatch.Differences
public import SigmaModel.Proofs.Compact.MinimumMatch.ResidualMass

/-! The copied-spin comparison for P2:L1069–1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- A copy can be made on any patch where the coordinate poles are close. -/
theorem copy_inner_patch {g g' : Grid} {n : ℕ}
    (T : Config g.X n) (T' : Config g'.X n) (u' : TangentCoords T')
    (f : g.X → g'.X) (P : g.X → Prop) [DecidablePred P]
    {τ h : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hh : 0 ≤ h) (hhτ : h ≤ τ / 1024)
    (hu' : ∀ y, ‖u' y‖ ≤ τ / 1024)
    (ht : ∀ y, P y → ‖(T y : Amb n) - T' (f y)‖ ≤ h ^ 2) :
    ∃ z : TangentCoords T, (∀ y, ‖z y‖ ≤ τ / 128) ∧
      ∀ y, P y → Bg.spinGraphChart (T y) (z y) =
        Bg.spinGraphChart (T' (f y)) (u' (f y)) := by
  let S' := graphConfig T' u' (fun y => by linarith [hu' y])
  let z : TangentCoords T := fun y =>
    if P y then SpinOutput.project (T y) (S' (f y)) else 0
  have hzclose (y : g.X) (hy : P y) :
      ‖(S' (f y) : Amb n) - T y‖ ≤ τ / 128 := by
    calc
      _ ≤ ‖(S' (f y) : Amb n) - T' (f y)‖ + ‖(T' (f y) : Amb n) - T y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖u' (f y)‖ + h ^ 2 := by
        rw [graphConfig_coe, norm_sub_rev (T' (f y) : Amb n) (T y : Amb n)]
        exact add_le_add (graph_chord _ _ (by linarith [hu' (f y)])) (ht y hy)
      _ ≤ _ := by
        have hh1 : h ≤ 1 := by linarith
        have hh2 : h ^ 2 ≤ h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr hh1)]
        linarith [hu' (f y)]
  refine ⟨z, ?_, ?_⟩
  · intro y
    by_cases hy : P y
    · simpa only [z, ite_eq_left hy] using (project_le_chord (T y) (S' (f y))).trans
        (hzclose y hy)
    · simpa [z, hy] using (show 0 ≤ τ / 128 by positivity)
  · intro y hy
    have he := (copy_spin (T y) (S' (f y)) (by linarith) (hzclose y hy)).2
    simpa only [z, ite_eq_left hy, S', graphConfig_coe] using he

/-- A one-site lower increment bound at a copied field implies a residual bound. -/
theorem copied_gradient_bound {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {I : Incoming g n}
    {b τ a ε G h K : ℝ} {V : Config g.Y n} {T : Config g.X n}
    (hc : ChartControl g φ I b τ a ε G V T)
    (hG : 0 ≤ G) (_hτ : 0 < τ) (hh : 0 < h) (hhτ : h ≤ τ / 1024)
    (z : TangentCoords T) (hz : ∀ y, ‖z y‖ ≤ τ / 128)
    (y : g.X) (v : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1)
    (hinc : ∀ p : Bg.SpinTangent (T y), ‖p‖ ≤ 1 →
      -(K * h ^ 2) ≤ g.W φ b I.U V (z + Pi.single y (h • p)) - g.W φ b I.U V z) :
    |fderiv ℝ (fun w : TangentCoords T => g.W φ b I.U V w) z (Pi.single y v)| ≤
      (K + G) * h := by
  have hseg (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      ∀ j, ‖(z + s • (h • (Pi.single y v : TangentCoords T))) j‖ ≤ τ / 32 := by
    intro j
    by_cases hj : j = y
    · subst hj
      change ‖z j + s • (h • (Pi.single j v : TangentCoords T) j)‖ ≤ _
      rw [Pi.single_eq_same]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.le]
      have hsa : |s| ≤ 1 := abs_le.mpr hs
      have hsm := mul_le_mul hsa (mul_le_mul_of_nonneg_left hv hh.le)
        (show 0 ≤ h * ‖v‖ by positivity) zero_le_one
      linarith [hz j]
    · change ‖z j + s • (h • (Pi.single y v : TangentCoords T) j)‖ ≤ _
      rw [Pi.single_eq_of_ne hj, smul_zero, smul_zero, add_zero]
      linarith [hz j]
  have hplus := hinc v hv
  have hminus := hinc (-v) (by simpa using hv)
  rw [Pi.single_smul] at hplus
  have hm : z + Pi.single y (h • -v) = z - h • (Pi.single y v : TangentCoords T) := by
    simp [Pi.single_smul, Pi.single_neg, smul_neg, sub_eq_add_neg]
  rw [hm] at hminus
  have hbound := gradient_from_increments (fun w : TangentCoords T => g.W φ b I.U V w)
    z (Pi.single y v) hh hG (fun s hs => hc.smooth _ (hseg s hs))
    (fun s hs => hc.diagonal _ (hseg s hs) y v hv) hplus hminus
  calc
    _ ≤ K * h ^ 2 / h + G * h := hbound
    _ = _ := by field_simp

/-- Weighted coercivity turns the inner-patch gradient estimate into a comparison
of the original and copied spin at the centre. -/
theorem copied_spin_bound {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {I : Incoming g n}
    {b τ a ε G h K B : ℝ} {V : Config g.Y n} {T : Config g.X n}
    (hc : ChartControl g φ I b τ a ε G V T)
    (ha : 0 < a) (hε : 0 < ε) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hτ : 0 < τ) (hτ1 : τ < 1) (hh : 0 < h) (hhτ : h ≤ τ / 1024)
    (u z : TangentCoords T) (hu : ∀ y, ‖u y‖ ≤ τ / 1024) (hz : ∀ y, ‖z y‖ ≤ τ / 128)
    (hmin : ∀ w : TangentCoords T, (∀ y, ‖w y‖ ≤ τ / 32) →
      g.W φ b I.U V u ≤ g.W φ b I.U V w)
    (x : g.X) (t : ℕ)
    (hMass : ∑ y, Real.exp (-ε * siteDist (g.index x) (g.index y)) ≤ B)
    (htail : ∀ y, t < siteDist (g.index x) (g.index y) →
      Real.exp (-ε * siteDist (g.index x) (g.index y)) ≤ h ^ 2)
    (hinc : ∀ y, siteDist (g.index x) (g.index y) ≤ t →
      ∀ p : Bg.SpinTangent (T y), ‖p‖ ≤ 1 →
        -(K * h ^ 2) ≤ g.W φ b I.U V (z + Pi.single y (h • p)) - g.W φ b I.U V z) :
    ‖Bg.spinGraphChart (T x) (u x) - Bg.spinGraphChart (T x) (z x)‖ ≤
      (3 * Real.sqrt (B * ((K + G) ^ 2 + G ^ 2)) / a) * h := by
  let R (y : g.X) := if siteDist (g.index x) (g.index y) ≤ t then (K + G) * h else G
  have hR (y : g.X) (v : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1) :
      |fderiv ℝ (fun w : TangentCoords T => g.W φ b I.U V w) z (Pi.single y v)| ≤ R y := by
    by_cases hy : siteDist (g.index x) (g.index y) ≤ t
    · simp only [R, ite_eq_left hy]
      exact copied_gradient_bound hc hG hτ hh hhτ z hz y v hv (hinc y hy)
    · simp only [R, ite_eq_right hy]
      exact hc.gradient z (fun j => by linarith [hz j]) y v hv
  have hres : ∑ y, (Real.exp (-ε * siteDist (g.index x) (g.index y)) * R y) ^ 2 ≤
      B * ((K + G) ^ 2 + G ^ 2) * h ^ 2 := by
    have hR0 (y : g.X) : 0 ≤ R y := by dsimp only [R]; split <;> positivity
    refine residual_mass (fun y : g.X => Real.exp (-ε * siteDist (g.index x) (g.index y)))
      R (fun y => siteDist (g.index x) (g.index y) ≤ t) (by positivity) hG hh.le
      (fun y => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by positivity))⟩)
      hR0 hMass (fun y hy => by simp [R, hy]) ?_
    intro y hy
    exact ⟨by simp [R, hy], htail y (Nat.lt_of_not_ge hy)⟩
  have hcompare := comparison_point_bound T ha hε (show 0 ≤ B * ((K + G) ^ 2 + G ^ 2)
    by positivity) hh.le u z (fun j => by linarith [hu j]) (fun j => by linarith [hz j])
    hmin hc.smooth x (hc.weighted (g.index x)) R hR hres
  have hch := graph_lipschitz (T x) (u x) (z x) (by linarith [hu x]) (by linarith [hz x])
  rw [norm_sub_rev (u x) (z x)] at hch
  exact hch.trans ((mul_le_mul_of_nonneg_left hcompare (by norm_num : (0 : ℝ) ≤ 3)).trans_eq
    (by ring))

end SigmaModel.CompactMinimumComparison
