module

public import SigmaModel.Proofs.Step.Contraction.Budget
public import SigmaModel.Proofs.Step.Contraction.Square

/-! Sum of the short orbits in the plane ball, L1826–L1868. -/

@[expose] public section

namespace SigmaModel.Contraction

open Classical OrbitSupport

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} {δ C κ : ℝ} {m : ℕ}
  {X₀ : StepData} {D : BulkPart 𝕜 n}

/-- Short keys in a single plane block's gathered ball. -/
noncomputable def shortKeys (X : StepOn 𝕜 n Lattice Lattice) (x Y : Lattice) :
    Finset (Key Lattice) :=
  (ballKeys X x (X.T'.ball X.M' Y)).filter fun k =>
    (X.T.load X.M k.1 : ℝ) ≤ (X.g.side : ℝ) ^ (1 / 4 : ℝ)

private theorem shortKeys_mem (I : InputBudget (X₀.onPlane D) r δ C m)
    {x Y : Lattice} {k : Key Lattice} :
    k ∈ shortKeys (X₀.onPlane D) x Y ↔
      ValidKey Periods.plane x k ∧
      (X₀.onPlane D).regionOf x k.1 ⊆ Periods.plane.ball X₀.M' Y ∧
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) := by
  rw [shortKeys, Finset.mem_filter, ballKeys_mem _ I.lawful I.coarse]
  tauto

private theorem shortKeys_turn (I : InputBudget (X₀.onPlane D) r δ C m)
    (x Y : Lattice) (hpos : 1 ≤ X₀.M) (γ : Bool × Bool × Bool)
    (hregion : ∀ k : Key Lattice, ValidKey Periods.plane x k →
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
        (X₀.onPlane D).regionOf x k.1 ⊆ Periods.plane.ball X₀.M' Y)
    {k : Key Lattice} (hk : k ∈ shortKeys (X₀.onPlane D) x Y) :
    turnKey γ x k ∈ shortKeys (X₀.onPlane D) x Y := by
  obtain ⟨hv, _, hl⟩ := (shortKeys_mem I).mp hk
  have hl' : (Periods.plane.load X₀.M (turnKey γ x k).1 : ℝ) ≤
      (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.cast_le.mpr (Orbit.turn_load_le X₀.M hpos γ x k.1)).trans hl
  exact (shortKeys_mem I).mpr ⟨turnKey_valid γ x k hv,
    hregion _ (turnKey_valid γ x k hv) hl', hl'⟩

private theorem shortKeys_image (I : InputBudget (X₀.onPlane D) r δ C m)
    (x Y : Lattice) (hpos : 1 ≤ X₀.M) (γ : Bool × Bool × Bool)
    (hregion : ∀ k : Key Lattice, ValidKey Periods.plane x k →
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
        (X₀.onPlane D).regionOf x k.1 ⊆ Periods.plane.ball X₀.M' Y) :
    (shortKeys (X₀.onPlane D) x Y).image (turnKey γ x) = shortKeys (X₀.onPlane D) x Y := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    exact shortKeys_turn I x Y hpos γ hregion hl
  · rw [Finset.card_image_of_injective _ (turnKey_inj γ x)]

private theorem movedOrbit_eq_sum (hD : D.IsRegular X₀.sym r X₀.M X₀.u 32 δ κ)
    (x : Lattice) (k : Key Lattice) (V : Config Lattice n) :
    (X₀.onPlane (⟨0, 0, 0⟩ : BulkPart 𝕜 n)).movedOrbit x k.1 k.2
      (D.smooth x k.1 k.2) V =
        ∑ γ ∈ X₀.sym, moveKey (X₀.onPlane D) x (turnKey γ x k) V := by
  unfold StepOn.movedOrbit
  apply Finset.sum_congr rfl
  intro γ hγ
  have hf : (fun q => D.smooth x k.1 k.2 (fun y => q (turnAt γ x y))) =
      D.smooth x (turnKey γ x k).1 (turnKey γ x k).2 := by
    funext q
    exact (old_covariant hD γ hγ x k q).symm
  rw [hf]
  rfl

/-- Averaging the rotated short keys preserves their sum, before taking the norm. -/
private theorem short_sum_orbit (I : InputBudget (X₀.onPlane D) r δ C m)
    (hD : D.IsRegular X₀.sym r X₀.M X₀.u 32 δ κ)
    (hpos : 1 ≤ X₀.M) (hSym : X₀.sym.Nonempty) (x Y : Lattice)
    (hregion : ∀ k : Key Lattice, ValidKey Periods.plane x k →
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
        (X₀.onPlane D).regionOf x k.1 ⊆ Periods.plane.ball X₀.M' Y)
    (V : Config Lattice n) :
    (∑ k ∈ shortKeys (X₀.onPlane D) x Y, moveKey (X₀.onPlane D) x k V) =
      (X₀.sym.card : ℝ)⁻¹ • ∑ k ∈ shortKeys (X₀.onPlane D) x Y,
        (X₀.onPlane (⟨0,0,0⟩ : BulkPart 𝕜 n)).movedOrbit x k.1 k.2
          (D.smooth x k.1 k.2) V := by
  simp only [movedOrbit_eq_sum hD]
  rw [Finset.sum_comm]
  have ht (γ : Bool × Bool × Bool) :
      ∑ k ∈ shortKeys (X₀.onPlane D) x Y,
        moveKey (X₀.onPlane D) x (turnKey γ x k) V =
      ∑ k ∈ shortKeys (X₀.onPlane D) x Y, moveKey (X₀.onPlane D) x k V := by
    rw [← Finset.sum_image (f := fun k => moveKey (X₀.onPlane D) x k V)
      (turnKey_inj γ x).injOn, shortKeys_image I x Y hpos γ hregion]
  simp only [ht, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp [smul_smul, Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hSym)]

theorem short_sum_bound (I : InputBudget (X₀.onPlane D) r δ C m)
    (hD : D.IsRegular X₀.sym r X₀.M X₀.u 32 δ κ)
    (hpos : 1 ≤ X₀.M) (hSym : X₀.sym.Nonempty) (x Y : Lattice)
    (hregion : ∀ k : Key Lattice, ValidKey Periods.plane x k →
      (Periods.plane.load X₀.M k.1 : ℝ) ≤ (X₀.g.side : ℝ) ^ (1 / 4 : ℝ) →
        (X₀.onPlane D).regionOf x k.1 ⊆ Periods.plane.ball X₀.M' Y)
    {A : ℝ} (hA : 0 ≤ A)
    (hOrbit : ∀ k ∈ shortKeys (X₀.onPlane D) x Y,
      Periods.plane.SmoothLe r X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        ((X₀.onPlane (⟨0,0,0⟩ : BulkPart 𝕜 n)).movedOrbit x k.1 k.2 (D.smooth x k.1 k.2))
        (A / (X₀.g.side : ℝ) ^ 4 * I.N x k.1 k.2)) :
    Periods.plane.SmoothLe r X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
      (fun V => ∑ k ∈ shortKeys (X₀.onPlane D) x Y, moveKey (X₀.onPlane D) x k V)
      (A / (X₀.g.side : ℝ) ^ 4 * δ) := by
  let S := shortKeys (X₀.onPlane D) x Y
  have h := Tools.smoothLe_sum S hOrbit
  have hp : 0 ≤ (X₀.sym.card : ℝ)⁻¹ := by positivity
  have hq : (X₀.sym.card : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Finset.card_pos.mpr hSym
  have he := short_sum_orbit I hD hpos hSym x Y hregion
  refine ⟨?_, ?_⟩
  · intro V hV j Z
    simp only [he]
    exact (h.1 V hV j Z).const_smul _
  · have hj := Tools.jetLe_smul hp h.2 h.1
    refine Tools.jetLe_mono (Tools.jetLe_congr_test I.hu' hj (fun V _ => (he V).symm)) ?_
    rw [← Finset.mul_sum]
    have hn : 0 ≤ ∑ k ∈ S, I.N x k.1 k.2 := Finset.sum_nonneg fun k _ => I.nonneg ..
    refine (mul_le_of_le_one_left (mul_nonneg (by positivity) hn) hq).trans ?_
    exact mul_le_mul_of_nonneg_left (I.sum_N x S) (by positivity)

end SigmaModel.Contraction
