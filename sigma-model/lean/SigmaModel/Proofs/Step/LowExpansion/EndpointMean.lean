module

public import SigmaModel.Proofs.Step.LowExpansion.EndpointOut

/-! The complete-window regional mean (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} (X₀ : StepData)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable {X₀} {Y : Lattice} {V : Config Lattice n} {B : Finset Lattice}
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

/-- The short mean and physical sample agree at any site with a complete interior window. -/
theorem endpoint_mean (h : FormalInput.PathValues I (readLegs X₀ Y V (B := B) Z) X₀.eps)
    (q : Config Lattice n) (o : Lattice)
    (D : ReadoutContext X (⟨B,∅,V,q⟩ : StepState n Lattice Lattice) o (endpointOut (X₀ := X₀)
        (B := B) Z h))
    {A : ℕ → ℝ} (hg : X₀.g.IsRegular A)
    (hCov : ∀ x y : Lattice, planeBall x (3*(X).range+3) ⊆ (X).free B ∅ →
      y ∈ (X).free B ∅ → (X).covK B ∅ x y = (I).ops.cov x y)
    (x : Lattice) (ho : (X).T.blockOf (X).g (X).T' x = o) :
    (X).mu ⟨B,∅,V,q⟩ x = FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  have hx : planeBall x (3*(X).range+3) ⊆ (X).free B ∅ := by
    intro y hy
    have hxy := (Tools.mem_plane_ball _ _ _).mp hy
    have hp := site_parent_within D.lawful D.coarse x
    rw [ho] at hp
    have hnear : PlaceWithin (X).T (3*(X).range+3) ((X).T.sitePlace x) ((X).T.sitePlace y) := by
      apply site_within
      change Periods.plane.dist x y ≤ _
      rw [FormalContraction.plane_dist_eq]
      exact hxy
    apply free_of_close X _ o D.lawful D.coarse D.region D.far (by linarith [D.scale])
    exact (hp.symm.trans hnear).mono (by linarith [range_le X,D.scale])
  have he := regional_mean D hg (I).ops.cov x ho
    (covariance_read hCov x hx)
  rw [he]
  unfold FormalInput.pathMean pathApply act
  rw [short_full_eq]
  simp only [endpoint_affine (X₀ := X₀) (B := B) Z h]
  rfl


end SigmaModel.LowExpansionAux
