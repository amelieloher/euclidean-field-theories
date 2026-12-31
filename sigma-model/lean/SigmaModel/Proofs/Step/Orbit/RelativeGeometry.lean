module

public import SigmaModel.Proofs.Step.Orbit.RelativeExpansion
public import SigmaModel.Statements.Step.Contract

/-! Chord margins in relative tangent coordinates, used along the zero/noisy segment
(L1831–L1835, L1842–L1859). -/

public section

namespace SigmaModel.Orbit

open DensityTransferBound

open Classical in
/-- The weighted relative tangent coordinates of a close configuration lie in the chart
half-ball. Their edge differences are bounded by the physical chord differences. -/
theorem relative_geometry {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) (E : Finset (EdgeOf G)) (x : G) (q : Config G n)
    (e : Sph n) (w : G → ℝ) (hx : x ∈ T.sites E)
    (hw : ∀ y ∈ T.sites E, 0 < w y)
    (hq : ∀ y ∈ T.sites E, ‖(q y : Amb n) - e‖ ≤ 1 / 4) :
    let I := T.sites E
    let z := fun i : I => (w i)⁻¹ • tang (e : Amb n) (poleRotation (q x) e (q i : Amb n))
    (∀ i : I, ‖w i • tang (e : Amb n) (z i)‖ ≤ 1 / 2) ∧
      ∀ k, ∀ hk : k ∈ E,
        let i : I := ⟨k.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)⟩
        let i' : I := ⟨T.tip k, Finset.mem_union_right _
          (Finset.mem_image_of_mem T.tip hk)⟩
        ‖w i' • tang (e : Amb n) (z i') - w i • tang (e : Amb n) (z i)‖ ≤ ‖T.diff q k‖ := by
  classical
  intro I z
  let R := poleRotation (q x) e
  have hdot : -1 < inner ℝ (q x : Amb n) (e : Amb n) := by
    rw [real_inner_comm, inner_eq_one_sub_chord]
    nlinarith [hq x hx, norm_nonneg ((q x : Amb n) - e)]
  have hsends : R (q x : Amb n) = (e : Amb n) :=
    congrArg Subtype.val (poleRotation_sends (q x) e hdot)
  have hread (i : I) : w i • tang (e : Amb n) (z i) = tangL (e : Amb n) (R (q i : Amb n)) := by
    change w i • tangL (e : Amb n) ((w i)⁻¹ • tangL (e : Amb n) (R (q i : Amb n))) = _
    rw [map_smul, tangL_idem, smul_smul, mul_inv_cancel₀ (hw i i.property).ne', one_smul]
  have hL0 : tangL (e : Amb n) (e : Amb n) = 0 := by
    change tang (e : Amb n) (e : Amb n) = 0
    simp [tang]
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · rw [hread]
    have heq : tangL (e : Amb n) (R (q i : Amb n)) =
        tangL (e : Amb n) (R ((q i : Amb n) - q x)) := by
      rw [map_sub, hsends, map_sub, hL0, sub_zero]
    rw [heq]
    refine (tang_norm_le e _).trans ?_
    rw [R.norm_map]
    rw [show (q i : Amb n) - q x = ((q i : Amb n) - e) - ((q x : Amb n) - e) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hq i i.property, hq x hx])
  · let i : I := ⟨k.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)⟩
    let i' : I := ⟨T.tip k, Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk)⟩
    change ‖w i' • tang (e : Amb n) (z i') - w i • tang (e : Amb n) (z i)‖ ≤ _
    rw [hread, hread, ← map_sub, ← map_sub]
    exact (tang_norm_le e _).trans_eq (R.norm_map _)

end SigmaModel.Orbit
