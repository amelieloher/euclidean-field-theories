module

public import SigmaModel.Proofs.Tools.Kernels.Schur
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Drift.Schur.AliasGeometry

/-!
Column bounds for covariant site and tagged-site kernels on compatible periods (L4164,
L4194, L4211). The plane is included; use `ObsEnergy.blockSiteEquiv` to decompose
into a coarse site and block offset, and `DriftSchur.ordinaryBlock_card` for
the exact number of ordinary-grid offsets.
-/

public section

namespace SigmaModel.Tools

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- Translating an offset site by a coarse increment translates its fine representative. -/
theorem siteOf_translate (hT : T.IsCoarse g T') (Y : G') (k z : Lattice) :
    T.siteOf g T' (Y + T'.proj z) k = T.siteOf g T' Y k + T.proj (g.mat *ᵥ z) := by
  have hp : T'.proj (T'.lift (Y + T'.proj z) - (T'.lift Y + z)) = 0 := by
    simp [T'.proj_lift]
  have hq := (hT _).mpr ⟨_, hp, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero, Matrix.mulVec_add, map_add] at hq
  simp only [Periods.siteOf, map_add, hq]
  abel

/-- Column mass from block-translation covariance on compatible period groups. -/
theorem column_sum_le_of_block_covariant {r : ℝ}
    (hg : g.IsLawful) (hT : T.IsCoarse g T') (K : G → G' → ℝ)
    (hn : ∀ x Y, 0 ≤ K x Y)
    (hcov : ∀ x Y z, K (x + T.proj (g.mat *ᵥ z)) (Y + T'.proj z) = K x Y)
    (hr : ∀ x, Summable (K x) ∧ (∑' Y, K x Y) ≤ r) (Y : G') :
    Summable (fun x => K x Y) ∧ (∑' x, K x Y) ≤ (g.block.card : ℝ) * r := by
  have h := column_sum_le_of_covariant (ObsEnergy.blockSiteEquiv hg hT)
    (Equiv.prodUnique G' Unit) K hn (fun t a b k l => ?_) hr Y
  · simpa only [Fintype.card_coe] using h
  · simp only [ObsEnergy.blockSiteEquiv_apply]
    change K (T.siteOf g T' (a + t) k) (b + t) = K (T.siteOf g T' a k) b
    simpa only [← siteOf_translate hT, T'.proj_lift] using
      hcov (T.siteOf g T' a k) b (T'.lift t)

/-- For an ordinary grid the column mass is at most the row bound times the square of the side. -/
theorem ordinary_column_sum_le_of_covariant {φ : ℝ → ℝ} {L : ℕ} {r : ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) (hT : T.IsCoarse (ordinaryGrid φ L) T')
    (K : G → G' → ℝ) (hn : ∀ x Y, 0 ≤ K x Y)
    (hcov : ∀ x Y z, K (x + T.proj ((ordinaryGrid φ L).mat *ᵥ z)) (Y + T'.proj z) = K x Y)
    (hr : ∀ x, Summable (K x) ∧ (∑' Y, K x Y) ≤ r) (Y : G') :
    Summable (fun x => K x Y) ∧ (∑' x, K x Y) ≤ (L : ℝ) ^ 2 * r := by
  simpa only [DriftSchur.ordinaryBlock_card hg, Nat.cast_pow] using
    column_sum_le_of_block_covariant hg hT K hn hcov hr Y

/-- Column bounds for site labels carrying independent finite orientation or plane tags. -/
theorem column_sum_le_of_block_covariant_tagged
    {I J : Type} [Fintype I] {r : ℝ}
    (hg : g.IsLawful) (hT : T.IsCoarse g T') (K : G × I → G' × J → ℝ)
    (hn : ∀ x Y, 0 ≤ K x Y)
    (hcov : ∀ x Y z, K (x.1 + T.proj (g.mat *ᵥ z), x.2) (Y.1 + T'.proj z, Y.2) = K x Y)
    (hr : ∀ x, Summable (K x) ∧ (∑' Y, K x Y) ≤ r) (Y : G' × J) :
    Summable (fun x => K x Y) ∧
      (∑' x, K x Y) ≤ (g.block.card : ℝ) * (Fintype.card I : ℝ) * r := by
  let e := (Equiv.prodAssoc G' g.block I).symm.trans
    ((ObsEnergy.blockSiteEquiv hg hT).prodCongr (Equiv.refl I))
  have h := column_sum_le_of_covariant e (Equiv.refl (G' × J)) K hn
    (fun t a b k l => ?_) hr Y
  · simpa only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul] using h
  · change K ((ObsEnergy.blockSiteEquiv hg hT) (a + t, k.1), k.2) (b + t, l) =
      K ((ObsEnergy.blockSiteEquiv hg hT) (a, k.1), k.2) (b, l)
    simp only [ObsEnergy.blockSiteEquiv_apply]
    simpa only [← siteOf_translate hT, T'.proj_lift] using
      hcov (T.siteOf g T' a k.1, k.2) (b, l) (T'.lift t)

/-- Exact ordinary-block column factor including the number of receiving tags. -/
theorem ordinary_column_sum_le_of_covariant_tagged
    {I J : Type} [Fintype I] {φ : ℝ → ℝ} {L : ℕ} {r : ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) (hT : T.IsCoarse (ordinaryGrid φ L) T')
    (K : G × I → G' × J → ℝ) (hn : ∀ x Y, 0 ≤ K x Y)
    (hcov : ∀ x Y z, K (x.1 + T.proj ((ordinaryGrid φ L).mat *ᵥ z), x.2)
      (Y.1 + T'.proj z, Y.2) = K x Y)
    (hr : ∀ x, Summable (K x) ∧ (∑' Y, K x Y) ≤ r) (Y : G' × J) :
    Summable (fun x => K x Y) ∧
      (∑' x, K x Y) ≤ (L : ℝ) ^ 2 * (Fintype.card I : ℝ) * r := by
  simpa only [DriftSchur.ordinaryBlock_card hg, Nat.cast_pow] using
    column_sum_le_of_block_covariant_tagged hg hT K hn hcov hr Y

/-- Weighted row bounds on ordinary grids give two-sided bounds with the exact column factor. -/
theorem ordinary_kernelLe_of_covariant_row_sums {φ : ℝ → ℝ} {L : ℕ} {a r : ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) (hT : T.IsCoarse (ordinaryGrid φ L) T')
    (d : G → G' → ℝ) (K : G → G' → ℝ)
    (hcov : ∀ x Y z,
      Real.exp (a * d (x + T.proj ((ordinaryGrid φ L).mat *ᵥ z)) (Y + T'.proj z)) *
        ‖K (x + T.proj ((ordinaryGrid φ L).mat *ᵥ z)) (Y + T'.proj z)‖ =
          Real.exp (a * d x Y) * ‖K x Y‖)
    (hr : ∀ x, Summable (fun Y => Real.exp (a * d x Y) * ‖K x Y‖) ∧
      (∑' Y, Real.exp (a * d x Y) * ‖K x Y‖) ≤ r) :
    KernelLe d a K r ((L : ℝ) ^ 2 * r) :=
  ⟨hr, ordinary_column_sum_le_of_covariant hg hT
    (fun x Y => Real.exp (a * d x Y) * ‖K x Y‖) (fun _ _ => by positivity) hcov hr⟩

end SigmaModel.Tools
