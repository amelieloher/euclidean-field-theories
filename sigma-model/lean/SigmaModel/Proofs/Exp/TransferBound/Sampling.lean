module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-!
# Restriction of the local sample in DensityTransferBound (L1507–L1514)

Only the fixed spins and the coordinates read by the test enter the local expectation.
-/

public section

namespace SigmaModel.DensityTransferBound

open MeasureTheory GaussianCoordinates

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (μ : Finset (Mark G G'))

theorem fixed_free_disjoint : Disjoint (X.fixed B μ) (X.free B μ) := by
  classical
  refine Finset.disjoint_left.mpr fun x hfix hfree => ?_
  exact (Finset.mem_filter.mp hfree).2 (Finset.mem_filter.mp hfix).2

theorem affine_depends_fixed {s s' : StepState n G G'} (hB : s.B = s'.B)
    (hm : s.m = s'.m) (hV : s.V = s'.V)
    (hq : ∀ x ∈ X.fixed s.B s.m, s.q x = s'.q x) (h : RowOf G ⊕ G') :
    X.affine s h = X.affine s' h := by
  unfold StepOn.affine
  rw [← hB, ← hm, ← hV]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [StepOn.turnSq, StepOn.coord, hq x hx]

theorem mu_depends_fixed {s s' : StepState n G G'} (hB : s.B = s'.B)
    (hm : s.m = s'.m) (hV : s.V = s'.V)
    (hq : ∀ x ∈ X.fixed s.B s.m, s.q x = s'.q x) (x : G) :
    X.mu s x = X.mu s' x := by
  rcases s with ⟨B₁,m₁,V₁,q₁⟩
  rcases s' with ⟨B₂,m₂,V₂,q₂⟩
  change B₁ = B₂ at hB
  change m₁ = m₂ at hm
  change V₁ = V₂ at hV
  subst B₂
  subst m₂
  subst V₂
  have ha (h : RowOf G ⊕ G') :
      X.affine ⟨B₁,m₁,V₁,q₁⟩ h = X.affine ⟨B₁,m₁,V₁,q₂⟩ h :=
    affine_depends_fixed X (s := ⟨B₁,m₁,V₁,q₁⟩) (s' := ⟨B₁,m₁,V₁,q₂⟩)
      rfl rfl rfl hq h
  unfold StepOn.mu
  split
  · congr 1
    funext h
    exact ha h
  · rfl

theorem mu_withFixed (V V₀ : Config G' n) (η : Config (X.fixed B μ) n) (x : G) :
    X.mu ⟨B, μ, V, X.withFixed B μ V η⟩ x =
      X.mu ⟨B, μ, V, X.withFixed B μ V₀ η⟩ x := by
  refine mu_depends_fixed X (s := ⟨B, μ, V, X.withFixed B μ V η⟩)
    (s' := ⟨B, μ, V, X.withFixed B μ V₀ η⟩) rfl rfl rfl ?_ x
  intro y hy
  simp [StepOn.withFixed, hy]

open Classical in
/-- Replace unread free-site values by their parents while retaining all fixed spins. -/
@[expose] noncomputable def restrictedInput (I : Finset G) (V : Config G' n)
    (η : Config (X.fixed B μ) n) (q : Config I n) : Config G n :=
  fun x => if h : x ∈ I then q ⟨x, h⟩ else X.withFixed B μ V η x

open Classical in
theorem restrictedInput_depends (I : Finset G) (V : Config G' n)
    (η : Config (X.fixed B μ) n) (Ψ : Config G n → 𝕜)
    (hΨ : DependsOn Ψ ((I ∪ X.fixed B μ : Finset G) : Set G))
    (Z : X.free B μ × Fin n → ℝ) :
    Ψ (X.sample B μ V η Z) =
      Ψ (restrictedInput X B μ I V η (fun x => X.sample B μ V η Z x)) := by
  classical
  apply hΨ
  intro x hx
  change x ∈ I ∪ X.fixed B μ at hx
  by_cases h : x ∈ I
  · simp [restrictedInput, h]
  have hfix : x ∈ X.fixed B μ := (Finset.mem_union.mp hx).resolve_left h
  have hfree : x ∉ X.free B μ :=
    fun h' => Finset.disjoint_left.mp (fixed_free_disjoint X B μ) hfix h'
  simp [restrictedInput, h, StepOn.sample, hfree]

end SigmaModel.DensityTransferBound
