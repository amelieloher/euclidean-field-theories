module

public import SigmaModel.Proofs.Step.OrbitSupport.Geometry
public import SigmaModel.Proofs.Step.OrbitSupport.Integration
public import SigmaModel.Proofs.Step.OrbitSupport.Scales

/-! MovedOrbitSupport (L1804, L1818–L1823, L1826): containment and integration of the orbit. -/

public section

namespace SigmaModel

open MeasureTheory OrbitSupport

private theorem plane_coarse (g : StepGrid) :
    Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  constructor
  · intro hx
    change x = 0 at hx
    exact ⟨0, rfl, by simp [hx]⟩
  · rintro ⟨Y, hY, rfl⟩
    change Y = 0 at hY
    simp [Periods.plane, hY]

private theorem orbit_integrals {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}
    (X₀ : StepData) {A₀ : ℕ → ℝ} (hg : X₀.g.IsRegular A₀) (hu : 0 < X₀.u)
    (hK : 0 < X₀.Kc * X₀.u) (hcap : 3 * X₀.Kc * X₀.u ≤ 1 / 8)
    (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (f : Config Lattice n → 𝕜) (N : ℝ) (hf : Periods.plane.IsTermAt r X₀.u x Q E f N) :
    let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
    ∀ γ V m (A : Fin m → Lattice → Skew n),
      let Qγ := Q.image (turnAt γ x)
      let Eγ := E.image (turnEdgeAt γ x)
      let fγ := fun q => f fun y => q (turnAt γ x y)
      Integrable (X.movedIntegrand x Qγ Eγ fγ V) (X.noise n (X.regionOf x Qγ) ∅) ∧
        ContDiffAt ℝ r
          (fun z : Fin m → ℝ => X.moved x Qγ Eγ fγ Set.univ (rotateSpins A z V)) 0 := by
  classical
  intro X γ V m A Qγ Eγ fγ
  exact moved_integrable_smooth X x Qγ hg (plane_coarse X₀.g)
    hu hK hcap Eγ fγ N (turn_term hf γ) V m A

theorem MovedOrbitSupport.proof : MovedOrbitSupport.Stmt := by
  classical
  intro n Cl hn _
  obtain ⟨C, hC, hsize⟩ := LoadSize.proof
  let L₀ := max 2 ⌈(8 * (20 + 4 * C)) ^ 2⌉₊
  refine ⟨0, L₀, 0, fun L hL σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc hKc => ⟨1, le_rfl, fun P _ => ?_⟩⟩⟩⟩
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨H₀, hscales⟩ := orbit_scale_threshold hn hL₁ P Kc hKc
  refine ⟨H₀, fun H hH k hk X₀ hX₀ hu 𝕜 _ r hr x Q E f N hf hload _ => ?_⟩
  obtain ⟨hMfine, hM', hMM, _, hcap⟩ := hscales H hH k hk
  rw [← hX₀.scaleM.1] at hMfine
  rw [← hX₀.scaleM.2] at hM'
  rw [← hX₀.scaleM.1, ← hX₀.scaleM.2] at hMM
  rw [← hX₀.scaleU.1, ← hX₀.scaleK] at hcap
  have hM : 1 ≤ X₀.M := by exact_mod_cast (show (1 : ℝ) ≤ X₀.M by linarith [hMfine])
  have hK : 0 < X₀.Kc * X₀.u := by
    rw [hX₀.scaleK]
    exact mul_pos (by linarith) hu
  obtain ⟨ε, κ, D, hS, hg, hs⟩ := hX₀.kernels
  have hg' := hg.grid
  have hside : (8 * (20 + 4 * C)) ^ 2 ≤ (X₀.g.side : ℝ) := by
    have h₁ : (8 * (20 + 4 * C)) ^ 2 ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hL)
    have h₂ : L ≤ X₀.g.side := by rcases hX₀.side with h | h <;> omega
    exact h₁.trans (by exact_mod_cast h₂)
  have hx : x ∈ Q := hf.supp.2.1 hf.supp.1
  have hdiam := (hsize Lattice Periods.plane X₀.M Q hM).2.2.2.2 x hx
  let X : StepOn 𝕜 n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
  have hi := orbit_integrals X₀ hg' hu hK hcap x Q E f N hf
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro γ _
    exact orbit_region_subset X₀ hg'.lawful x Q hM' (by exact_mod_cast hMM)
      hC hdiam hside hload γ
  · intro V _ m A
    unfold StepOn.movedOrbit
    exact ContDiffAt.sum fun γ _ => (hi γ V m A).2
  · intro γ _ V _
    have h := (hi γ V 0 (fun i _ => Fin.elim0 i)).1
    exact ⟨h, fun K => ⟨h.integrableOn, h.integrableOn⟩⟩

end SigmaModel
