module

public import SigmaModel.Statements.Moves.Normalization
public import SigmaModel.Proofs.Compact.PassExtension.Ambient
public import SigmaModel.Proofs.Moves.RatioJets.Smooth

/-!
`CompactPassRatioJets` (P2:L1166, L1510–1512, L1760, L1815). The trial ratio occurs only in the
pass of the remainder bond, which does not read the centres. Its guarded pass has the ambient
formula `1 - G + G exp (-b ζ (θ - 1/4 - ∑ H) B)`, smooth jointly in the ratio and the spins.
All other passes do not depend on the ratio.
-/

public section

open SigmaModel.Compact Set Filter

namespace SigmaModel.CompactPassRatioJets

variable {g : Grid} {n : ℕ}

/-- The pass of the remainder bond as a function of the ratio and the ambient spins. -/
private noncomputable def remainderPass (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (b : ℝ) (e : Bond g.coarse)
    (p : ℝ × ((g.X ⊕ g.Y) → Amb n)) : ℝ :=
  let G := CompactPass.ambientGuard (φ := φ) cτ cm r (.inr (.inl (.inr (.inl e)))) p.2
  1 - G + G * Real.exp (-b * d.ζ * (p.1 - 1 / 4 - ∑ a, A.H a e) *
    d.B d.δ ‖CompactPass.coarseSpin p.2 e.1 - CompactPass.coarseSpin p.2 e.tip‖)

private theorem remainderPass_smooth (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (hτ : 0 < d.τ) (hδ : 0 < d.δ)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (b : ℝ) (e : Bond g.coarse) (p : ℝ × ((g.X ⊕ g.Y) → Amb n))
    (hp : ∀ i, p.2 i ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (remainderPass A φ d cτ cm r b e) p := by
  have hG : ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun q : ℝ × ((g.X ⊕ g.Y) → Amb n) => CompactPass.ambientGuard (φ := φ) cτ cm r
        (.inr (.inl (.inr (.inl e)))) q.2) p :=
    (CompactPass.ambientGuard_smooth hτ cτ cm r _ p.2 hp).comp p contDiffAt_snd
  have hB : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun q : ℝ × ((g.X ⊕ g.Y) → Amb n) =>
      d.B d.δ ‖CompactPass.coarseSpin q.2 e.1 - CompactPass.coarseSpin q.2 e.tip‖) p := by
    have h : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : (g.X ⊕ g.Y) → Amb n =>
        d.B d.δ ‖CompactPass.coarseSpin w e.1 - CompactPass.coarseSpin w e.tip‖) p.2 :=
      (CompactPass.penalty_norm_smooth d hδ n).contDiffAt.comp p.2
        ((CompactPass.coarseSpin_at hp e.1).sub (CompactPass.coarseSpin_at hp e.tip))
    exact h.comp p contDiffAt_snd
  have hc : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun q : ℝ × ((g.X ⊕ g.Y) → Amb n) =>
      -b * d.ζ * (q.1 - 1 / 4 - ∑ a, A.H a e)) p :=
    contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).sub contDiffAt_const)
  unfold remainderPass
  exact (contDiffAt_const.sub hG).add (hG.mul (hc.mul hB).exp)

private theorem remainderPass_eq (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (b θ : ℝ) (S : Config g.Y n → Config g.X n) (e : Bond g.coarse)
    (w : (g.X ⊕ g.Y) → Amb n) (hw : ∀ i, w i ≠ 0) :
    A.extendedPass φ d cτ cm r b θ S (.inr (.inl (.inr (.inl e))))
        (splitState (fun x => unitSpin (w x) (hw x))).1
        (splitState (fun x => unitSpin (w x) (hw x))).2 =
      remainderPass A φ d cτ cm r b e (θ, w) := by
  have hG := CompactPass.ambientGuard_eq (φ := φ) cτ cm r (.inr (.inl (.inr (.inl e)))) w hw
  have hV : (splitState (fun x => unitSpin (w x) (hw x))).2 =
      fun Y => unitSpin (w (.inr Y)) (hw _) := rfl
  have hq : (splitState (fun x => unitSpin (w x) (hw x))).1 =
      fun X => unitSpin (w (.inl X)) (hw _) := rfl
  have hc : chord (fun Y => unitSpin (w (.inr Y)) (hw _)) e =
      ‖CompactPass.coarseSpin w e.1 - CompactPass.coarseSpin w e.tip‖ := by
    simp [chord, unitSpin, CompactPass.coarseSpin]
  simp only [remainderPass, Allocation.extendedPass, extendPass, Allocation.pass, hq, hV, hc,
    ← hG]

/-- Passes of all labels but the remainder bond do not depend on the trial ratio. -/
private theorem extendedPass_const (A : Allocation g) (φ : ℝ → ℝ) (d : Tests)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (b θ θ' : ℝ) (S : Config g.Y n → Config g.X n) (j : g.TestLabel)
    (hj : ∀ e : Bond g.coarse, j ≠ .inr (.inl (.inr (.inl e))))
    (q : Config g.X n) (V : Config g.Y n) :
    A.extendedPass φ d cτ cm r b θ S j q V = A.extendedPass φ d cτ cm r b θ' S j q V := by
  match j with
  | .inl _ => rfl
  | .inr (.inl (.inl _)) => rfl
  | .inr (.inl (.inr (.inl e))) => exact absurd rfl (hj e)
  | .inr (.inl (.inr (.inr _))) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr _)) => rfl

end SigmaModel.CompactPassRatioJets

namespace SigmaModel

open CompactPassRatioJets in
theorem CompactPassRatioJets.proof : CompactPassRatioJets.Stmt := by
  intro n _ φ d hd cτ cm a b Cpass k₀ _ _ hext j
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let F : ℝ → Config (a.g.X ⊕ a.g.Y) n → ℝ := fun θ =>
    (a.g.movePassData φ d cτ cm b θ a.A a.S a.j₀ a.M).pass j ∘ splitState
  have hfam : (∀ m : ℕ, ∃ D : ℝ, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, smoothBound (F θ) m D) ∧
      ∀ (m : ℕ) (r : Config (a.g.X ⊕ a.g.Y) n), ContinuousOn (fun θ =>
        iteratedFDeriv ℝ m (normalizedExtension (F θ)) (fun x => (r x : Amb n)))
          (Set.Icc (1 / 2 : ℝ) 2) := by
    by_cases hj : ∃ e : Bond a.g.coarse, j = .inr (.inl (.inr (.inl e)))
    · obtain ⟨e, rfl⟩ := hj
      refine family_of_formula F (remainderPass a.A φ d cτ cm
        (passRadius a.M a.j₀ d.rcut) b e) (fun p hp => ?_) (fun θ _ w hw => ?_)
      · exact remainderPass_smooth a.A φ d hτ hδ cτ cm _ b e p hp
      · exact remainderPass_eq a.A φ d cτ cm _ b θ a.S e w hw
    · have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
      refine family_of_const F (F 1) (hext 1 h1 j).2.2.1 (fun θ _ => ?_)
      funext r
      exact extendedPass_const a.A φ d cτ cm _ b θ 1 a.S j (fun e h => hj ⟨e, h⟩) _ _
  exact ⟨fun θ hθ => ⟨fun r => (hext θ hθ j).1 r, (hext θ hθ j).2.2.1⟩, hfam.1, hfam.2⟩

end SigmaModel
