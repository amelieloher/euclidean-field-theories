module

public import SigmaModel.Defs.Obs.Edges
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Grid.Geometry
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The principal zero of the stream function (L965–L973, L6715–L6727) in
real-space moment form. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- Invariance under both backward unit shifts gives invariance under translations. -/
theorem invariant_of_unit_shifts {V : Type} (f : Lattice → V)
    (h : ∀ x μ, f (x - unitStep μ) = f x) (x d : Lattice) :
    f (x + d) = f x := by
  have hl (y : Lattice) (μ : Fin 2) (n : ℤ) :
      f (y + Pi.single μ n) = f y := by
    have he (k : ℤ) : y + Pi.single μ (k - 1) = y + Pi.single μ k - unitStep μ := by
      simp only [Pi.single_sub, unitStep, add_sub_assoc]
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hh := h (y + Pi.single μ ((n : ℤ) + 1)) μ
      rw [← he, add_sub_cancel_right, ih] at hh
      exact hh.symm
    | pred n ih =>
      rw [he, h, ih]
  have hd : Pi.single 0 (d 0) + Pi.single 1 (d 1) = d := by
    funext μ; fin_cases μ <;> simp
  rw [← hd, ← add_assoc, hl, hl]

/-- For a translation-covariant kernel, the total of a column is the sum of the
row masses over one cell. This also applies to signed kernels. -/
theorem covariant_column_mass {G X R : Type} [AddCommGroup G] [Fintype R]
    (e : G × R ≃ X) (K : X → G → ℝ)
    (hcov : ∀ a b t r, K (e (a + t, r)) (b + t) = K (e (a,r)) b)
    (hs : Summable (fun x => K x 0)) :
    (∑' x, K x 0) = ∑ r : R, ∑' y, K (e (0, r)) y := by
  let e' := (Equiv.prodComm R G).trans e
  have h : Summable (fun p : R × G => K (e' p) 0) := hs.comp_injective e'.injective
  rw [← e'.tsum_eq (fun x => K x 0), h.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  have he (y : G) : K (e' (r, y)) 0 = K (e (0, r)) (-y) := by
    change K (e (y,r)) 0 = _
    simpa only [zero_add, neg_add_cancel] using hcov 0 (-y) y r
  change (∑' y : G, K (e' (r, y)) 0) = _
  simp_rw [he]
  exact (Equiv.neg G).tsum_eq (fun y => K (e (0,r)) y)

/-- Summing the first coordinate moment of a backward difference gives the
mass of its potential. -/
theorem backward_moment_mass (f : Lattice → ℝ) (μ : Fin 2) (hf : Summable f)
    (hm : Summable (fun x => f x * (x μ : ℝ))) :
    (∑' x : Lattice, (f (x - unitStep μ) - f x) * (x μ : ℝ)) = ∑' x, f x := by
  let e : Lattice ≃ Lattice := Equiv.addRight (unitStep μ)
  have he (x : Lattice) :
      f (e x - unitStep μ) * ((e x) μ : ℝ) = f x * (x μ : ℝ) + f x := by
    change f (x + unitStep μ - unitStep μ) * ((x + unitStep μ) μ : ℝ) = _
    rw [add_sub_cancel_right, Pi.add_apply, Int.cast_add]
    simp only [unitStep, Pi.single_eq_same, Int.cast_one, mul_add, mul_one]
  have hs : Summable (fun x => f (x - unitStep μ) * (x μ : ℝ)) := by
    apply e.summable_iff.mp
    change Summable (fun x => f (e x - unitStep μ) * ((e x) μ : ℝ))
    simp_rw [he]
    exact hm.add hf
  simp_rw [sub_mul]
  rw [hs.tsum_sub hm, ← e.tsum_eq (fun x => f (x - unitStep μ) * (x μ : ℝ))]
  simp_rw [he]
  rw [hm.tsum_add hf]
  ring

/-- A block-covariant stream with constant row mass and zero column mass has zero
row mass. The zero column mass can be proved by the first moment of the residual. -/
theorem stream_mass_zero_of_column {g : StepGrid} (hg : g.IsLawful)
    (G : Lattice → Lattice → ℝ) (hs : ∀ x, Summable (G x))
    (hshift : ∀ x Y Z, G (x + g.mat *ᵥ Z) (Y + Z) = G x Y)
    (hdiv : ∀ x μ, (∑' Y, (G (x - unitStep μ) Y - G x Y)) = 0)
    (hcol : HasSum (fun x => G x 0) 0) :
    ∀ x, (∑' Y, G x Y) = 0 := by
  let M (x : Lattice) := ∑' Y, G x Y
  have hM (x : Lattice) (μ : Fin 2) : M (x - unitStep μ) = M x := by
    have h := hdiv x μ
    rw [(hs (x - unitStep μ)).tsum_sub (hs x)] at h
    exact sub_eq_zero.mp h
  have hc (x : Lattice) : M x = M 0 := by
    simpa only [zero_add] using invariant_of_unit_shifts M hM 0 x
  have hp : Periods.plane.IsCoarse g Periods.plane := by
    intro z
    change z = 0 ↔ ∃ Y : Lattice, Y = 0 ∧ z = g.mat *ᵥ Y
    constructor
    · rintro rfl
      exact ⟨0, rfl, by simp⟩
    · rintro ⟨Y, rfl, h⟩
      simpa using h
  let e := ObsEnergy.blockSiteEquiv hg hp
  have he (Y : Lattice) (k : g.block) : e (Y,k) = g.mat *ᵥ Y + k := by
    dsimp only [e]
    rw [ObsEnergy.blockSiteEquiv_apply]
    rfl
  have hcov (a b t : Lattice) (r : g.block) :
      G (e (a + t,r)) (b + t) = G (e (a,r)) b := by
    rw [he, he, Matrix.mulVec_add]
    rw [show g.mat *ᵥ a + g.mat *ᵥ t + (r : Lattice) =
      g.mat *ᵥ a + r + g.mat *ᵥ t by abel]
    exact hshift _ _ _
  have hsum := covariant_column_mass e G hcov hcol.summable
  rw [hcol.tsum_eq] at hsum
  change (0 : ℝ) = ∑ r : g.block, M (e (0,r)) at hsum
  have hmass : (Fintype.card g.block : ℝ) * M 0 = 0 := by
    simpa only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum.symm
  have hmem : (0 : Lattice) ∈ g.block := (ObsGrid.mem_block_iff_index hg 0).mpr hg.origin
  have : Nonempty g.block := ⟨⟨0,hmem⟩⟩
  have hcpos : (0 : ℝ) < Fintype.card g.block := by exact_mod_cast Fintype.card_pos
  have hz := (mul_eq_zero.mp hmass).resolve_left hcpos.ne'
  exact fun x => (hc x).trans hz

end SigmaModel.ObsEdgeMap
