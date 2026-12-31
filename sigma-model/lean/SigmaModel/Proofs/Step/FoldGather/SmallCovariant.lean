module

public import SigmaModel.Proofs.Step.FoldGather.Transport

/-! FoldSmallCovariant: reading a small lifted key by translation covariance
(L1048, L1055, L2108–L2114). -/

public section

namespace SigmaModel

open scoped Classical

theorem FoldSmallCovariant.proof : FoldSmallCovariant.Stmt := by
  classical
  intro 𝕜 _ n _ G _ T r M u s δ w F _ _ hw hT hF hcov Y P E V hY hsites hP _ _
  let a := T.lift (T.proj Y) - Y
  let B := P.image (· + a)
  let D := E.image (fun e => (e.1 + a, e.2))
  have ha : T.proj a = 0 := by simp [a, T.proj_lift]
  have hYa : Y + a = T.lift (T.proj Y) := by dsimp [a]; abel
  have hB : IsSmallSet w B := by
    obtain ⟨c, hc⟩ := hP
    refine ⟨c + a, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [add_sub_add_right_eq_sub] using hc y hy
  have hBY : T.lift (T.proj Y) ∈ B := hYa ▸ Finset.mem_image_of_mem (· + a) hY
  have hD : D ⊆ Periods.plane.bondsIn B := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₁, h₂⟩ := FoldGather.mem_bonds.mp (FoldGather.bonds_of_sites hsites hf)
    refine FoldGather.mem_bonds.mpr ⟨Finset.mem_image_of_mem (· + a) h₁, ?_⟩
    change f.1 + a + unitStep f.2 ∈ B
    rw [add_right_comm f.1 a]
    exact Finset.mem_image_of_mem (· + a) h₂
  have hBim : B.image T.proj = P.image T.proj := by
    rw [show B = P.image (· + a) from rfl, Finset.image_image]
    simp [Function.comp_def, ha]
  have hDim : D.image T.projEdge = E.image T.projEdge := by
    rw [show D = E.image (fun e => (e.1 + a, e.2)) from rfl, Finset.image_image]
    simp [Function.comp_def, Periods.projEdge, ha]
    rfl
  rw [← hBim, ← hDim,
    FoldGather.fold_eq_small hF hw hT hB hBY (Finset.Subset.refl B) hD V, ← hYa]
  change F (Y + a) (P.image (· + a)) (E.image fun e => (e.1 + a, e.2))
      (fun x => V (T.proj x)) = _
  rw [hcov]
  simp [map_add, ha]

end SigmaModel
