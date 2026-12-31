module

public import SigmaModel.Proofs.Compact.MinimumMatch.IncrementComparison
public import SigmaModel.Proofs.Compact.MinimumMatch.NoiseIncrement

/-!
# One-site increment comparison on matched grids, P2:L1070–1073.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- A matched displacement of a minimizing spin can be tested in the second
coordinate ball while preserving the copy on the matched neighbourhood. -/
theorem matched_increment_lower {g g' : Grid} {n : ℕ} (φ : ℝ → ℝ)
    (I : Incoming g n) (I' : Incoming g' n) {b τ C agr : ℝ} (hb : 1 ≤ b)
    (_hτ : 0 < τ) (hτ1 : τ < 1)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (hdom' : g'.CoordinateDomain (n := n) φ I'.K τ)
    (V : Config g.Y n) (V' : Config g'.Y n) (hV : V ∈ chart (8 * τ))
    (hV' : V' ∈ chart (8 * τ))
    (T : Config g.X n) (T' : Config g'.X n) (hT : ∀ x, (T x : Amb n) = g.T φ I.K V x)
    (hT' : ∀ x, (T' x : Amb n) = g'.T φ I'.K V' x)
    (z : TangentCoords T) (z' : TangentCoords T')
    (hz : ∀ y, ‖z y‖ ≤ τ / 128) (hz' : ∀ y, ‖z' y‖ ≤ τ / 1024)
    (hmin : ∀ w : TangentCoords T', (∀ y, ‖w y‖ ≤ τ / 32) →
      g'.W φ b I'.U V' z' ≤ g'.W φ b I'.U V' w)
    (x : g.X) (x' : g'.X) (s s₀ : ℕ) (hs : s₀ ≤ s) (sameGrid : Bool)
    (m : Match ({x} : Finset g.X) ({x'} : Finset g'.X) s) (hm : m.sameGrid = sameGrid)
    (hinc : IncrementMatch sameGrid τ C agr s₀ I.U I'.U)
    (hcopy : ∀ y : neighbourhood ({x} : Finset g.X) s,
      Bg.spinGraphChart (T y) (z y) =
        Bg.spinGraphChart (T' (m.equiv y)) (z' (m.equiv y)))
    (hnoise : ∀ q₀ q₁ : Config g.X n, ∀ q₀' q₁' : Config g'.X n,
      (∀ y ≠ x, q₀ y = q₁ y) → (∀ y ≠ x', q₀' y = q₁' y) →
      m.agree q₀ q₀' → m.agree q₁ q₁' →
        g.Wzero φ q₁ V - g.Wzero φ q₀ V = g'.Wzero φ q₁' V' - g'.Wzero φ q₀' V')
    {δ h : ℝ} (hpole : ‖(T x : Amb n) - T' x'‖ ≤ δ)
    (hh : 0 < h) (hhτ : h ≤ τ / 1024)
    (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    -(C * Real.exp (-agr * s) + 4 * δ / b) ≤
      g.W φ b I.U V (z + Pi.single x (h • v)) - g.W φ b I.U V z := by
  classical
  let w : TangentCoords T := z + Pi.single x (h • v)
  have hw (y : g.X) : ‖w y‖ ≤ τ / 32 := by
    by_cases hy : y = x
    · subst y
      change ‖z x + (Pi.single x (h • v) : TangentCoords T) x‖ ≤ _
      rw [Pi.single_eq_same]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le]
      have hv' := mul_le_mul_of_nonneg_left hv hh.le
      linarith [hz x]
    · change ‖z y + (Pi.single x (h • v) : TangentCoords T) y‖ ≤ _
      rw [Pi.single_eq_of_ne hy, add_zero]
      linarith [hz y]
  let q₀ := graphConfig T z (fun y => by linarith [hz y])
  let q₀' := graphConfig T' z' (fun y => by linarith [hz' y])
  let q₁ := graphConfig T w (fun y => by linarith [hw y])
  have hx : x ∈ neighbourhood ({x} : Finset g.X) s := by simp [neighbourhood, siteDist]
  have hxx' : (m.equiv ⟨x, hx⟩ : g'.X) = x' :=
    Finset.mem_singleton.mp ((m.changed ⟨x, hx⟩).mp (Finset.mem_singleton_self _))
  have hcopy₀ : m.agree q₀ q₀' := fun y => Subtype.ext (hcopy y)
  have hq₀x : q₀ x = q₀' x' := by
    have h := hcopy₀ ⟨x, hx⟩
    rwa [hxx'] at h
  have hqclose : ‖(q₁ x : Amb n) - q₀ x‖ ≤ 3 * h := by
    rw [graphConfig_coe, graphConfig_coe]
    refine (graph_lipschitz (T x) (w x) (z x) (by linarith [hw x])
      (by linarith [hz x])).trans ?_
    simp only [w, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le]
    nlinarith [mul_le_mul_of_nonneg_left hv hh.le]
  have hclose : ‖(q₁ x : Amb n) - T' x'‖ ≤ τ / 32 := by
    calc
      _ ≤ ‖(q₁ x : Amb n) - q₀ x‖ + ‖(q₀ x : Amb n) - T' x'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 * h + 2 * ‖z' x'‖ := by
        apply add_le_add hqclose
        rw [hq₀x, graphConfig_coe]
        exact graph_chord (T' x') (z' x') (by linarith [hz' x'])
      _ ≤ _ := by linarith [hz' x']
  let w' : TangentCoords T' := Function.update z' x' (SpinOutput.project (T' x') (q₁ x))
  have hw' (y : g'.X) : ‖w' y‖ ≤ τ / 32 := by
    by_cases hy : y = x'
    · subst y
      simp only [w', Function.update_self]
      exact (project_le_chord _ _).trans hclose
    · simp only [w', Function.update_of_ne hy]
      linarith [hz' y]
  let q₁' := graphConfig T' w' (fun y => by linarith [hw' y])
  have hq₁x : q₁' x' = q₁ x := by
    apply Subtype.ext
    rw [graphConfig_coe]
    simp only [w', Function.update_self]
    exact (copy_spin (T' x') (q₁ x) (by linarith) hclose).2
  have hqoff (y : g.X) (hy : y ≠ x) : q₀ y = q₁ y := by
    apply Subtype.ext
    simp [q₀, q₁, graphConfig_coe, w, Pi.single_eq_of_ne hy]
  have hqoff' (y : g'.X) (hy : y ≠ x') : q₀' y = q₁' y := by
    apply Subtype.ext
    simp [q₀', q₁', graphConfig_coe, w', Function.update_of_ne hy]
  have hcopy₁ : m.agree q₁ q₁' := by
    intro y
    by_cases hy : (y : g.X) = x
    · have hes : y = ⟨x, hx⟩ := Subtype.ext hy
      rw [hes, hxx']
      exact hq₁x.symm
    · have hy' : (m.equiv y : g'.X) ≠ x' := by
        intro he
        exact hy (Finset.mem_singleton.mp ((m.changed y).mpr (Finset.mem_singleton.mpr he)))
      rw [← hqoff _ hy, ← hqoff' _ hy']
      exact hcopy₀ y
  have chart_of_coords (w : TangentCoords T) (hw : ∀ y, ‖w y‖ ≤ τ / 32) :
      graphConfig T w (fun y => by linarith [hw y]) ∈ chart τ := by
    obtain ⟨q, hq, hc, _⟩ := (hdom V hV).2 T hT w hw
    have he : graphConfig T w (fun y => by linarith [hw y]) = q := by
      funext y
      exact Subtype.ext (hq y).symm
    rw [he]
    exact fun e => (hc e).trans (by linarith)
  have chart_of_coords' (w : TangentCoords T') (hw : ∀ y, ‖w y‖ ≤ τ / 32) :
      graphConfig T' w (fun y => by linarith [hw y]) ∈ chart τ := by
    obtain ⟨q, hq, hc, _⟩ := (hdom' V' hV').2 T' hT' w hw
    have he : graphConfig T' w (fun y => by linarith [hw y]) = q := by
      funext y
      exact Subtype.ext (hq y).symm
    rw [he]
    exact fun e => (hc e).trans (by linarith)
  have hΔU := hinc {x} {x'} s hs m hm q₀ q₁ q₀' q₁'
    (chart_of_coords z (fun y => by linarith [hz y])) (chart_of_coords w hw)
    (chart_of_coords' z' (fun y => by linarith [hz' y])) (chart_of_coords' w' hw')
    (by simpa only [Finset.mem_singleton] using hqoff)
    (by simpa only [Finset.mem_singleton] using hqoff') hcopy₀ hcopy₁
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hΔU
  have hΔN := hnoise q₀ q₁ q₀' q₁' hqoff hqoff' hcopy₀ hcopy₁
  have hΔ := W_increment_compare φ (show 0 < b by linarith) I.U I'.U V V' T T'
    z w z' w' (fun y => by linarith [hz y])
    (fun y => by linarith [hw y]) (fun y => by linarith [hz' y])
    (fun y => by linarith [hw' y]) x x'
    (fun y hy => by simp [w, Pi.single_eq_of_ne hy])
    (fun y hy => by simp [w', Function.update_of_ne hy]) hpole
    (congrArg Subtype.val hq₀x) (congrArg Subtype.val hq₁x.symm) hΔU hΔN
  have hn := hmin w' hw'
  have hl := (abs_le.mp hΔ).1
  linarith

end SigmaModel.CompactMinimumComparison
