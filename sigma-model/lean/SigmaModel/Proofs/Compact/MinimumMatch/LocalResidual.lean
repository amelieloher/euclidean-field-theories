module

public import SigmaModel.Proofs.Compact.MinimumMatch.Copy
public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementComparison
public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementLocality
public import SigmaModel.Proofs.Compact.MinimumMatch.NoiseIncrement
public import SigmaModel.Proofs.Compact.MinimumMatch.Differences
public import SigmaModel.Proofs.Compact.MinimumMatch.Setup

/-!
# Minimum comparison at a site in a common patch, P2:L1070–1074.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- Comparison of one feasible site displacement with the corresponding
displacement of the second minimum. -/
theorem local_increment_lower {g : Grid} {n : ℕ} (φ : ℝ → ℝ)
    (I : Incoming g n) {b τ C rate : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hC : 0 ≤ C) (hU : IsRegularEnergy τ C rate I.U)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (V V' : Config g.Y n) (hV : V ∈ chart (8 * τ)) (hV' : V' ∈ chart (8 * τ))
    (T T' : Config g.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (hT' : ∀ x, (T' x : Amb n) = g.T φ I.K V' x)
    (z : TangentCoords T) (z' : TangentCoords T')
    (hz : ∀ y, ‖z y‖ ≤ τ / 128) (hz' : ∀ y, ‖z' y‖ ≤ τ / 1024)
    (hmin : ∀ w : TangentCoords T', (∀ y, ‖w y‖ ≤ τ / 32) →
      g.W φ b I.U V' z' ≤ g.W φ b I.U V' w)
    (x : g.X) (s : ℕ) (hVeq : V (g.index x) = V' (g.index x))
    (hcopy : ∀ y, siteDist y x ≤ s ∨ g.index y = g.index x →
      Bg.spinGraphChart (T y) (z y) = Bg.spinGraphChart (T' y) (z' y))
    {δ h : ℝ} (hpole : ‖(T x : Amb n) - T' x‖ ≤ δ)
    (hh : 0 < h) (hhτ : h ≤ τ / 1024)
    (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    -(C * Real.exp (-rate * s) * (3 * h) + 4 * δ / b) ≤
      g.W φ b I.U V (z + Pi.single x (h • v)) - g.W φ b I.U V z := by
  classical
  let w (t : ℝ) : TangentCoords T := z + Pi.single x (t • (h • v))
  have hw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ y, ‖w t y‖ ≤ τ / 32 := by
    intro y
    by_cases hy : y = x
    · subst y
      change ‖z x + (Pi.single x (t • (h • v)) : TangentCoords T) x‖ ≤ _
      rw [Pi.single_eq_same]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1, abs_of_nonneg hh.le]
      have htv : t * (h * ‖v‖) ≤ h := by
        calc
          _ ≤ 1 * (h * 1) := mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hv hh.le)
            (by positivity) zero_le_one
          _ = _ := by ring
      linarith [hz x]
    · change ‖z y + (Pi.single x (t • (h • v)) : TangentCoords T) y‖ ≤ _
      rw [Pi.single_eq_of_ne hy, add_zero]
      linarith [hz y]
  let q₀ := graphConfig T z (fun y => by linarith [hz y])
  let q₀' := graphConfig T' z' (fun y => by linarith [hz' y])
  let q (t : ℝ) : Config g.X n :=
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      graphConfig T (w t) (fun y => by linarith [hw t ht y]) else q₀
  let q' (t : ℝ) : Config g.X n := Function.update q₀' x (q t x)
  have hqeq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      q t = graphConfig T (w t) (fun y => by linarith [hw t ht y]) := by
    dsimp only [q]
    rw [dite_eq_left ht]
  have hw₀ : w 0 = z := by
    ext y
    simp [w, zero_smul, Pi.single_zero]
  have hq₀ : q 0 = q₀ := by
    funext y
    apply Subtype.ext
    rw [hqeq 0 (by simp), graphConfig_coe, hw₀]
    rfl
  have hcopied (y : g.X) (hy : siteDist y x ≤ s ∨ g.index y = g.index x) :
      q₀ y = q₀' y := Subtype.ext (hcopy y hy)
  have hq₀' : q' 0 = q₀' := by
    simp [q', hq₀, hcopied x (Or.inr rfl)]
  have hqoff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : g.X) (hy : y ≠ x) :
      q t y = q₀ y := by
    rw [hqeq t ht]
    apply Subtype.ext
    rw [graphConfig_coe, graphConfig_coe]
    simp [w, Pi.single_eq_of_ne hy]
  have hqchart (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q t ∈ chart (τ / 2) := by
    obtain ⟨Q, hQ, hc, _⟩ := (hdom V hV).2 T hT (w t) (hw t ht)
    have he : q t = Q := by
      funext y
      apply Subtype.ext
      rw [hqeq t ht, graphConfig_coe]
      exact (hQ y).symm
    rwa [he]
  have hqclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖(q t x : Amb n) - q₀ x‖ ≤ 3 * h := by
    rw [hqeq t ht, graphConfig_coe, graphConfig_coe]
    refine (graph_lipschitz (T x) (w t x) (z x) (by linarith [hw t ht x])
      (by linarith [hz x])).trans ?_
    simp only [w, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg hh.le]
    have htv : t * (h * ‖v‖) ≤ h := by
      calc
        _ ≤ 1 * (h * 1) := mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hv hh.le)
          (by positivity) zero_le_one
        _ = _ := by ring
    linarith
  let w' (t : ℝ) : TangentCoords T' :=
    Function.update z' x (SpinOutput.project (T' x) (q t x))
  have hclose (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖(q t x : Amb n) - T' x‖ ≤ τ / 32 := by
    calc
      _ ≤ ‖(q t x : Amb n) - q₀ x‖ + ‖(q₀ x : Amb n) - T' x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * h + 2 * ‖z' x‖ := by
        apply add_le_add (hqclose t ht)
        rw [hcopied x (Or.inr rfl), graphConfig_coe]
        exact graph_chord (T' x) (z' x) (by linarith [hz' x])
      _ ≤ _ := by linarith [hz' x]
  have hw' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ y, ‖w' t y‖ ≤ τ / 32 := by
    intro y
    by_cases hy : y = x
    · subst y
      rw [show w' t x = SpinOutput.project (T' x) (q t x) by simp [w']]
      exact (project_le_chord _ _).trans (hclose t ht)
    · simp only [w', Function.update_of_ne hy]
      linarith [hz' y]
  have hq' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      q' t = graphConfig T' (w' t) (fun y => by linarith [hw' t ht y]) := by
    funext y
    apply Subtype.ext
    rw [graphConfig_coe]
    by_cases hy : y = x
    · subst y
      simp only [q', w', Function.update_self]
      exact ((copy_spin (T' x) (q t x) (by linarith) (hclose t ht)).2).symm
    · simp [q', w', Function.update_of_ne hy, q₀', graphConfig_coe]
  have hqchart' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q' t ∈ chart (τ / 2) := by
    obtain ⟨Q, hQ, hc, _⟩ := (hdom V' hV').2 T' hT' (w' t) (hw' t ht)
    have he : q' t = Q := by
      rw [hq' t ht]
      funext y
      apply Subtype.ext
      simpa [graphConfig_coe, movingChart] using (hQ y).symm
    rwa [he]
  have hmatch (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : g.X)
      (hy : siteDist y x ≤ s ∨ g.index y = g.index x) : q t y = q' t y := by
    by_cases hxy : y = x
    · subst hxy
      simp [q']
    · rw [hqoff t ht y hxy, show q' t y = q₀' y by simp [q', Function.update_of_ne hxy]]
      exact hcopied y hy
  let p (t : ℝ) := Bg.spinGraphChart (T x) (z x + t • (h • v))
  let d (t : ℝ) := fderiv ℝ (Bg.spinGraphChart (T x)) (z x + t • (h • v)) (h • v)
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt p (d t) t ∧ ‖d t‖ ≤ 3 * h := by
    have hzsmall : ‖z x + t • (h • v)‖ < 1 / 2 := by
      have h := hw t ht x
      simpa only [w, Pi.add_apply, Pi.single_eq_same] using (h.trans_lt (by linarith))
    obtain ⟨hd, hn⟩ := graph_line_velocity (T x) (z x) (h • v) t hzsmall
    refine ⟨hd, hn.trans ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le]
    nlinarith
  have hpx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (q t x : Amb n) = p t ∧ (q' t x : Amb n) = p t := by
    have he : (q t x : Amb n) = p t := by
      rw [hqeq t ht, graphConfig_coe]
      simp [p, w]
    exact ⟨he, by simpa [q'] using he⟩
  have hΔU := common_site_path hU x s p d q q'
    (fun t ht e => (hqchart t ht e).trans (by linarith))
    (fun t ht e => (hqchart' t ht e).trans (by linarith))
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2) hC hpx
    (fun t ht y hy => ⟨by rw [hqoff t ht y hy, hq₀],
      by simp [q', Function.update_of_ne hy]⟩)
    (fun t ht y hy => hmatch t ht y (Or.inl hy))
  have hΔN := Wzero_increment_agree φ V V' (q 0) (q 1) (q' 0) (q' 1) x hVeq
    (fun y hy => by rw [hq₀, hqoff 1 (by simp) y hy])
    (fun y hy => by simp [q', Function.update_of_ne hy])
    (fun y hy => hmatch 0 (by simp) y (Or.inr hy))
    (fun y hy => hmatch 1 (by simp) y (Or.inr hy))
  have he₁ : q 1 = graphConfig T (w 1) (fun y => by linarith [hw 1 (by simp) y]) :=
    hqeq 1 (by simp)
  have he₀ : q 0 = graphConfig T z (fun y => by linarith [hz y]) := hq₀
  have he₀' : q' 0 = graphConfig T' z' (fun y => by linarith [hz' y]) := hq₀'
  rw [he₀, he₁, he₀', hq' 1 (by simp)] at hΔU hΔN
  have hΔ := W_increment_compare φ (show 0 < b by linarith) I.U I.U V V' T T'
    z (w 1) z' (w' 1) (fun y => by linarith [hz y])
    (fun y => by linarith [hw 1 (by simp) y]) (fun y => by linarith [hz' y])
    (fun y => by linarith [hw' 1 (by simp) y]) x x
    (fun y hy => by simp [w, Pi.single_eq_of_ne hy])
    (fun y hy => by simp [w', Function.update_of_ne hy]) hpole
    (hcopy x (Or.inr rfl))
    (by
      have he := congrArg Subtype.val (hmatch 1 (by simp) x (Or.inr rfl))
      rw [he₁, hq' 1 (by simp)] at he
      simpa only [graphConfig_coe] using he)
    hΔU hΔN
  have hnon := hmin (w' 1) (hw' 1 (by simp))
  have hl := (abs_le.mp hΔ).1
  simp only [w, one_smul] at hl
  linarith

end SigmaModel.CompactMinimumComparison

