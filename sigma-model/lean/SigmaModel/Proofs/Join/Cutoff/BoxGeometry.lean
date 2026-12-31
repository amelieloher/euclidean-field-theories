module

public import SigmaModel.Statements.Join.PathCalculus

/-! JoinBoxGeometry, L4 (P2:L4370–4372). -/

public section

namespace SigmaModel

open Compact

theorem JoinBoxGeometry.proof : JoinBoxGeometry.Stmt := by
  intro p o r s hrs x hx
  simp only [ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx ⊢
  obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hx
  refine ⟨a + (s - r), b + (s - r), ⟨by omega, by omega⟩, ?_⟩
  ext <;> simp [Nat.cast_sub hrs] <;> ring

end SigmaModel
