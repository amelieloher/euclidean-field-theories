module

public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets
public import SigmaModel.Proofs.Stiff.Interpolation.Core
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# ConditionalInverse: the wall jets as force and Hessian moments
P2:L2559–2562 and P2:L2570–2577.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ}

/-- The wall after extending the coarse variables, in the shortest-transport frame. -/
abbrev transportedWall (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (m : ℕ) (V' : Config g.Y (d+1)) :
    EuclidCoords g.X d → ℝ :=
  D.J V' (D.localFrame V E V') m

/-- The first two jet moments of the wall in the modified law. -/
structure WallJetMoments (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (m : ℕ) (p : ℝ≥0) (A r : ℝ) : Prop where
  smooth : ∀ z, ContDiffAt ℝ 2
    (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => transportedWall D V E m V' q.2) q.1)
    ((fun Y => (V Y : Amb (d+1))), z)
  moments : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1)),
    (∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1) →
    let f := fun z => conditionalJet (transportedWall D V E m) V z I v
    let μ := euclidLaw D.b (D.WM V E m)
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤
      A * Real.exp (-r * diameter (blockLabel g ∘ I))

private theorem diameter_one (x : g.X) :
    diameter (blockLabel g ∘ ![Sum.inl x]) = 0 := by
  unfold diameter
  have h : ∀ i j : Fin 1,
      siteDist ((blockLabel g ∘ ![Sum.inl x]) i) ((blockLabel g ∘ ![Sum.inl x]) j) = 0 := by
    intro i j
    rw [Subsingleton.elim j i]
    exact (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl
  simp only [h, ciSup_const]

private theorem wall_eq_sub (hE : Stiff.IsFrame (D.pred V) E) :
    transportedWall D V E m V = D.WM V E m - D.W V E := by
  funext z
  unfold transportedWall
  rw [ConditionalInterpolation.localFrame_self hE]
  change D.J V E m z = D.W V E z + D.J V E m z - D.W V E z
  ring

/-- The pure first wall jet is the force in the stationary coordinate comparison. -/
theorem wall_force_moment {p : ℝ≥0} {A r : ℝ} (hp : 1 ≤ p)
    (hE : Stiff.IsFrame (D.pred V) E) (h : WallJetMoments D V E m p A r) (x : g.X) :
    let μ := euclidLaw D.b (D.WM V E m)
    let f := fun z => euclidSite (euclidGrad (D.WM V E m - D.W V E) z) x
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (d : ℝ) * A := by
  have hh := force_lp_of_jets (F := transportedWall D V E m) (V := V) hp x A
    (fun z => (h.smooth z).of_le (by norm_num)) (fun v hv => by
      have hh := h.moments 1 (by decide) (by decide) ![Sum.inl x] ![(v, 0)]
        (by intro i; fin_cases i; simpa using hv)
      simpa only [diameter_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using hh)
  rwa [wall_eq_sub hE] at hh

/-- The pure second wall jet retains spatial decay in the coarse labels. -/
theorem wall_hessian_moment {p : ℝ≥0} {A r : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hE : Stiff.IsFrame (D.pred V) E) (h : WallJetMoments D V E m p A r) (x y : g.X) :
    let μ := euclidLaw D.b (D.WM V E m)
    let f := fun z => euclidHessianBlock (D.WM V E m - D.W V E) z x y
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤
      (d : ℝ)^2 * (A * Real.exp (-r * siteDist (g.index x) (g.index y))) := by
  have hh := hessian_lp_of_jets (F := transportedWall D V E m) (V := V) hp x y
    (A * Real.exp (-r * siteDist (g.index x) (g.index y))) h.smooth (fun v w hv hw => by
      let I : Fin 2 → g.X ⊕ g.Y := ![Sum.inl y, Sum.inl x]
      have hh := h.moments 2 (by decide) (by decide) I ![(v, 0), (w, 0)]
        (by intro i; fin_cases i <;> simp [hv, hw])
      have hd : siteDist (g.index x) (g.index y) ≤ diameter (blockLabel g ∘ I) :=
        ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 1 0
      refine ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)⟩
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (neg_nonpos.mpr hr))
  rwa [wall_eq_sub hE] at hh

end

end SigmaModel.ConditionalInverse
