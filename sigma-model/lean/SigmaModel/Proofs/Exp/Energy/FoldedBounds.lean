module

public import SigmaModel.Proofs.Exp.Energy.KernelGeometry

/-!
# Folded midpoint cuts for EnergyLowerAt (L1237, L1262–L1265)

The weighted norms use fine units for the fine root, and coarse units for the other maps.
-/

public section

open scoped Matrix

namespace SigmaModel.EnergyLowerAt

open ObsTorus

private theorem weighted_change_distance {I J : Type} {K : I → J → ℝ}
    {d d' : I → J → ℝ} {a b r c v : ℝ} (h : KernelLe d a K r c)
    (hd : ∀ i j, b * d' i j ≤ a * d i j + v) :
    KernelLe d' b K (Real.exp v * r) (Real.exp v * c) := by
  have hp (i : I) (j : J) : Real.exp (b * d' i j) * ‖K i j‖ ≤
      Real.exp v * (Real.exp (a * d i j) * ‖K i j‖) := by
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [hd i j])) (norm_nonneg _)
  constructor
  · intro i
    have ht := (h.1 i).1.mul_left (Real.exp v)
    have hs := ht.of_nonneg_of_le (fun _ => by positivity) (hp i)
    refine ⟨hs, (hs.tsum_le_tsum (hp i) ht).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.1 i).2 (Real.exp_pos _).le
  · intro j
    have ht := (h.2 j).1.mul_left (Real.exp v)
    have hs := ht.of_nonneg_of_le (fun _ => by positivity) (fun i => hp i j)
    refine ⟨hs, (hs.tsum_le_tsum (fun i => hp i j) ht).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.2 j).2 (Real.exp_pos _).le

variable {Γ I J I' J' G : Type} [AddGroup Γ] [AddCommGroup G]
  (T : Periods G)

theorem folded_place_cut
    (U : PeriodQuotient Γ I I') (V : PeriodQuotient Γ J J') (p : I → Lattice)
    (q : J → Lattice) (period : Γ → T.proj.ker)
    (hp : ∀ γ i, p (U.shift γ i) = p i + 2 • (period γ).val)
    (hq : ∀ γ j, q (V.shift γ j) = q j + 2 • (period γ).val)
    {K : I → J → ℝ} {a r c s : ℝ} (ha : 0 ≤ a)
    (hK : U.Invariant V K) (h : KernelLe (fun i j => placeDist (p i) (q j)) a K r c) :
    KernelLe (fun i j => T.placeDist (p (U.lift i)) (q (V.lift j))) a
      (U.fold V (restrictKernel (fun i j => placeDist (p i) (q j) ≤ s) K)) r c ∧
    KernelLe (fun _ _ => 0) 0
      (fun i j => U.fold V K i j -
        U.fold V (restrictKernel (fun i j => placeDist (p i) (q j) ≤ s) K) i j)
      (Real.exp (-a * s) * r) (Real.exp (-a * s) * c) := by
  apply folded_cut_bounds U V (d := fun i j => placeDist (p i) (q j)) ha
  · intro i j
    exact div_nonneg (ObsTorus.euclNorm_nonneg _) two_pos.le
  · intro i j
    obtain ⟨γ, hg⟩ := (U.orbit (U.lift (U.proj i)) i).mp (U.proj_lift _)
    obtain ⟨δ, hd⟩ := (V.orbit (V.lift (V.proj j)) j).mp (V.proj_lift _)
    have hi := hp γ (U.lift (U.proj i))
    have hj := hq δ (V.lift (V.proj j))
    rw [hg] at hi
    rw [hd] at hj
    rw [← place_shift T (p (U.lift (U.proj i))) _ (period γ), ← hi,
      ← place_shift_right T _ (q (V.lift (V.proj j))) (period δ), ← hj]
    exact place_plane_le T _ _
  · exact hK
  · intro γ i j
    rw [hp, hq, plane_place_shift]
  · exact h
  · exact fun _ _ hh => le_of_not_ge hh

theorem folded_place_range
    (U : PeriodQuotient Γ I I') (V : PeriodQuotient Γ J J')
    (p : I → Lattice) (q : J → Lattice) (period : Γ → T.proj.ker)
    (hq : ∀ γ j, q (V.shift γ j) = q j + 2 • (period γ).val)
    (K : I → J → ℝ) (s : ℝ) (i : I') (j : J')
    (h : U.fold V (restrictKernel (fun i j => placeDist (p i) (q j) ≤ s) K) i j ≠ 0) :
    T.placeDist (p (U.lift i)) (q (V.lift j)) ≤ s := by
  obtain ⟨z, hz, hz'⟩ := ObsEnergy.foldKernel_ne_zero h
  obtain ⟨γ, hγ⟩ := (V.orbit (V.lift j) z).mp ((V.proj_lift _).trans hz.symm)
  have hq' := hq γ (V.lift j)
  rw [hγ] at hq'
  rw [← place_shift_right T _ _ (period γ), ← hq']
  refine (place_plane_le T _ _).trans ?_
  by_contra! he
  exact hz' (by simp [restrictKernel, he.not_ge])

private theorem root_place_weight {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    KernelLe (fun e f => placeDist (edgePlace e) (edgePlace f)) c O.root
      (Real.exp c * B) (Real.exp c * B) := by
  apply weighted_change_distance h.root
  intro e f
  linarith only [mul_le_mul_of_nonneg_left (fine_place_bound e f) hc]

private theorem coarse_root_place_weight {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    KernelLe (fun e f => placeDist (g.coarsePlace e) (g.coarsePlace f))
      (c / g.side) O.root' (Real.exp c * B) (Real.exp c * B) := by
  apply weighted_change_distance h.root'
  intro e f
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he := mul_le_mul_of_nonneg_left (coarse_place_bound g hg e f) (div_nonneg hc hl.le)
  calc
    _ ≤ (c / g.side) * (g.side * (euclNorm (e.1 - f.1) + 1)) := he
    _ = _ := by field_simp

private theorem fine_M_place_weight {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    KernelLe (fun (ρ : RowOf Lattice) (r : RowOf Lattice) =>
      placeDist (edgePlace ρ.2) (g.coarsePlace r.2)) (c / g.side)
      (fun ρ r => O.isoM (Sum.inl ρ) r)
      (Real.exp c * (B / g.side)) (Real.exp c * (B * g.side)) := by
  apply weighted_change_distance h.isoM_fine
  intro e f
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he := mul_le_mul_of_nonneg_left (isoM_fine_place_bound g hg e.2 f.2)
    (div_nonneg hc hl.le)
  calc
    _ ≤ (c / g.side) * (g.centreDist e.2.1 f.2.1 + g.side) := he
    _ = _ := by unfold rowSite; field_simp

private theorem coarse_M_place_weight {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    KernelLe (fun Y (r : RowOf Lattice) => placeDist (g.blockPlace Y) (g.coarsePlace r.2))
      (c / g.side) (fun Y r => O.isoM (Sum.inr Y) r)
      (Real.exp c * B) (Real.exp c * B) := by
  apply weighted_change_distance h.isoM_coarse
  intro Y f
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he := mul_le_mul_of_nonneg_left (isoM_coarse_place_bound g hg Y f.2)
    (div_nonneg hc hl.le)
  calc
    _ ≤ (c / g.side) * (g.side * (euclNorm (Y - f.2.1) + 1)) := he
    _ = _ := by unfold rowSite; field_simp

private theorem N_place_weight {O : StepOps Lattice Lattice} {g : StepGrid} {c B : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (h : O.IsBounded g c B) :
    KernelLe (fun (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) =>
      placeDist (Sum.elim (fun h => g.coarsePlace h.2) g.plaquettePlace h)
        (g.coarsePlace r.2)) (c / g.side) O.isoN
      (Real.exp (2 * c) * B) (Real.exp (2 * c) * B) := by
  apply weighted_change_distance h.isoN
  intro e f
  have hl : 0 < (g.side : ℝ) := by exact_mod_cast hg.side_pos
  have he₀ : placeDist (Sum.elim (fun h => g.coarsePlace h.2) g.plaquettePlace e)
      (g.coarsePlace f.2) ≤ g.side * (euclNorm (Sum.elim rowSite id e - rowSite f) + 2) := by
    cases e with
    | inl e =>
      exact (coarse_place_bound g hg e.2 f.2).trans (by
        simp only [Sum.elim_inl, rowSite]
        gcongr
        norm_num)
    | inr Y => exact isoN_plaquette_place_bound g hg Y f.2
  have he := mul_le_mul_of_nonneg_left he₀ (div_nonneg hc hl.le)
  calc
    _ ≤ _ := he
    _ = _ := by field_simp

/-- Bound of the cut map, its discarded part, and the exact range of the cut. -/
structure CutBounds {I J : Type} (d : I → J → ℝ) (K K' : I → J → ℝ)
    (a r c s : ℝ) : Prop where
  kept : KernelLe d a K' r c
  tail : KernelLe (fun _ _ => 0) 0 (fun i j => K i j - K' i j)
    (Real.exp (-a * s) * r) (Real.exp (-a * s) * c)
  range : ∀ i j, K' i j ≠ 0 → d i j ≤ s

private theorem place_cut_bounds
    (U : PeriodQuotient Γ I I') (V : PeriodQuotient Γ J J') (p : I → Lattice)
    (q : J → Lattice) (period : Γ → T.proj.ker)
    (hp : ∀ γ i, p (U.shift γ i) = p i + 2 • (period γ).val)
    (hq : ∀ γ j, q (V.shift γ j) = q j + 2 • (period γ).val)
    {K : I → J → ℝ} {a r c s : ℝ} (ha : 0 ≤ a)
    (hK : U.Invariant V K) (h : KernelLe (fun i j => placeDist (p i) (q j)) a K r c) :
    CutBounds (fun i j => T.placeDist (p (U.lift i)) (q (V.lift j))) (U.fold V K)
      (U.fold V (restrictKernel (fun i j => placeDist (p i) (q j) ≤ s) K)) a r c s := by
  obtain ⟨h₁, h₂⟩ := folded_place_cut T U V p q period hp hq ha hK h
  exact ⟨h₁, h₂, folded_place_range T U V p q period hq K s⟩

variable {G' : Type} [AddCommGroup G'] (T' : Periods G') {g : StepGrid}

private def finePeriod (hc : T.IsCoarse g T') (γ : T'.proj.ker) : T.proj.ker :=
  ⟨g.mat *ᵥ γ.val, (hc _).mpr ⟨γ.val, γ.property, rfl⟩⟩

private theorem fine_place_shift (hg : g.IsLawful) (hc : T.IsCoarse g T')
    (γ : T'.proj.ker) (e : EdgeOf Lattice) :
    edgePlace ((fineSites T T' hg hc).edges.shift γ e) =
      edgePlace e + 2 • (finePeriod T T' hc γ).val := by
  change edgePlace (g.mat *ᵥ γ.val + e.1, e.2) = _
  rw [add_comm, edgePlace_add]
  rfl

private theorem coarse_place_shift (hc : T.IsCoarse g T') (γ : T'.proj.ker)
    (f : EdgeOf Lattice) :
    g.coarsePlace ((coarseSites T').edges.shift γ f) =
      g.coarsePlace f + 2 • (finePeriod T T' hc γ).val := by
  change g.coarsePlace (γ.val + f.1, f.2) = _
  rw [add_comm, coarsePlace_add]
  rfl

private theorem block_place_shift (hc : T.IsCoarse g T') (γ : T'.proj.ker)
    (Y : Lattice) :
    g.blockPlace ((coarseSites T').shift γ Y) =
      g.blockPlace Y + 2 • (finePeriod T T' hc γ).val := by
  change g.blockPlace (γ.val + Y) = _
  rw [add_comm, blockPlace_add]
  rfl

private theorem root_invariant {Γ G : Type} [AddGroup Γ] (P : PeriodQuotient Γ Lattice G)
    (s : Γ → Lattice) (hs : ∀ γ x, P.shift γ x = s γ + x) (ε : EdgeCoef) :
    P.edges.Invariant P.edges (edgeKer ε) := by
  intro γ e f
  change ε (P.shift γ f.1 - P.shift γ e.1) e.2 f.2 = _
  simp [hs, edgeKer]

/-- Fine-root cutoff expense, preserving the rate needed for the fine mask. -/
theorem fine_root_cut (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {O : StepOps Lattice Lattice} {ε : EdgeCoef} {c B s : ℝ}
    (he : O.root = edgeKer ε) (ha : 0 ≤ c) (hb : O.IsBounded g c B) :
    CutBounds (fun e f => T.placeDist (T.bondPlace e) (T.bondPlace f))
      (O.fold T T').root ((O.cut g s).fold T T').root
      c (Real.exp c * B) (Real.exp c * B) s := by
  let P := fineSites T T' hg hc
  have hi : P.edges.Invariant P.edges O.root := by
    rw [he]
    exact root_invariant P (fun γ => g.mat *ᵥ γ.val) (fun _ _ => rfl) ε
  exact place_cut_bounds T P.edges P.edges edgePlace edgePlace (finePeriod T T' hc)
    (fine_place_shift T T' hg hc) (fine_place_shift T T' hg hc) ha hi (root_place_weight ha hb)

/-- Coarse-root cutoff expense. -/
theorem coarse_root_cut (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {O : StepOps Lattice Lattice} {ε : EdgeCoef} {c B s : ℝ}
    (he : O.root' = edgeKer ε) (ha : 0 ≤ c) (hb : O.IsBounded g c B) :
    CutBounds (fun e f => T.placeDist (g.coarsePlace (T'.lift e.1, e.2))
      (g.coarsePlace (T'.lift f.1, f.2)))
      (O.fold T T').root' ((O.cut g s).fold T T').root'
      (c / g.side) (Real.exp c * B) (Real.exp c * B) s := by
  let Q := coarseSites T'
  have hi : Q.edges.Invariant Q.edges O.root' := by
    rw [he]
    exact root_invariant Q Subtype.val (fun _ _ => rfl) ε
  exact place_cut_bounds T Q.edges Q.edges g.coarsePlace g.coarsePlace (finePeriod T T' hc)
    (coarse_place_shift T T' hc) (coarse_place_shift T T' hc) (by positivity)
    hi (coarse_root_place_weight hg ha hb)

/-- Fine isometry cutoff expense, with its inverse-side row norm. -/
theorem fine_M_cut (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {O : StepOps Lattice Lattice} {c B s : ℝ}
    (hi : O.IsCovariant g) (ha : 0 ≤ c) (hb : O.IsBounded g c B) :
    CutBounds (fun (ρ : RowOf G) (r : RowOf G') =>
      T.placeDist (T.bondPlace ρ.2) (g.coarsePlace (T'.lift r.2.1, r.2.2)))
      (fun ρ r => (O.fold T T').isoM (Sum.inl ρ) r)
      (fun ρ r => ((O.cut g s).fold T T').isoM (Sum.inl ρ) r)
      (c / g.side) (Real.exp c * (B / g.side)) (Real.exp c * (B * g.side)) s := by
  let P := fineSites T T' hg hc
  let Q := coarseSites T'
  have hI : P.rows.Invariant Q.rows (fun ρ r => O.isoM (Sum.inl ρ) r) := by
    intro γ ρ r
    rcases ρ with ⟨i, x, j⟩
    change O.isoM (Sum.inl (i, (g.mat *ᵥ γ.val + x, j)))
        (r.1, (γ.val + r.2.1, r.2.2)) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm γ.val r.2.1]
    exact hi.isoM_shift γ i x j r
  exact place_cut_bounds T P.rows Q.rows (fun ρ => edgePlace ρ.2)
    (fun r => g.coarsePlace r.2) (finePeriod T T' hc)
    (fun γ ρ => fine_place_shift T T' hg hc γ ρ.2)
    (fun γ r => coarse_place_shift T T' hc γ r.2) (by positivity) hI
    (fine_M_place_weight hg ha hb)

/-- Coarse isometry cutoff expense. -/
theorem coarse_M_cut (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {O : StepOps Lattice Lattice} {ε : EdgeCoef} {c B s c₀ : ℝ}
    (he : O.root' = edgeKer ε) (hex : O.IsExact unitStep unitStep c₀)
    (ha : 0 ≤ c) (hb : O.IsBounded g c B) :
    CutBounds (fun Y (r : RowOf G') =>
      T.placeDist (g.blockPlace (T'.lift Y)) (g.coarsePlace (T'.lift r.2.1, r.2.2)))
      (fun Y r => (O.fold T T').isoM (Sum.inr Y) r)
      (fun Y r => ((O.cut g s).fold T T').isoM (Sum.inr Y) r)
      (c / g.side) (Real.exp c * B) (Real.exp c * B) s := by
  let Q := coarseSites T'
  have hE : Q.edges.Invariant Q.edges O.root' := by
    rw [he]
    exact root_invariant Q Subtype.val (fun _ _ => rfl) ε
  have hM : (fun Y r => O.isoM (Sum.inr Y) r) = kerT (rowKer unitStep c₀ O.root') :=
    funext fun Y => funext fun r => hex.isoM_coarse Y r
  have hI : Q.Invariant Q.rows (fun Y r => O.isoM (Sum.inr Y) r) := by
    rw [hM]
    exact (row_invariant Q hE (grad_invariant Q T'.proj.ker.subtype (fun _ _ => rfl))).transpose
  exact place_cut_bounds T Q Q.rows g.blockPlace (fun r => g.coarsePlace r.2)
    (finePeriod T T' hc) (block_place_shift T T' hc)
    (fun γ r => coarse_place_shift T T' hc γ r.2) (by positivity) hI
    (coarse_M_place_weight hg ha hb)

/-- Defect-map cutoff expense, covering both its bond and plaquette rows. -/
theorem N_cut (hg : g.IsLawful) (hc : T.IsCoarse g T')
    {O : StepOps Lattice Lattice} {c B s : ℝ}
    (hi : O.IsCovariant g) (ha : 0 ≤ c) (hb : O.IsBounded g c B) :
    CutBounds (fun h (r : RowOf G') =>
      T.placeDist (Sum.elim (fun h : RowOf G' => g.coarsePlace (T'.lift h.2.1, h.2.2))
        (fun Y => g.plaquettePlace (T'.lift Y)) h) (g.coarsePlace (T'.lift r.2.1, r.2.2)))
      (O.fold T T').isoN ((O.cut g s).fold T T').isoN
      (c / g.side) (Real.exp (2 * c) * B) (Real.exp (2 * c) * B) s := by
  let Q := coarseSites T'
  let U := Q.rows.sum Q
  let p : RowOf Lattice ⊕ Lattice → Lattice :=
    Sum.elim (fun h => g.coarsePlace h.2) g.plaquettePlace
  have hp (γ : T'.proj.ker) (h : RowOf Lattice ⊕ Lattice) :
      p (U.shift γ h) = p h + 2 • (finePeriod T T' hc γ).val := by
    cases h with
    | inl h => exact coarse_place_shift T T' hc γ h.2
    | inr Y =>
      change g.plaquettePlace (γ.val + Y) = _
      rw [add_comm, plaquettePlace_add]
      rfl
  have hI : U.Invariant Q.rows O.isoN := by
    intro γ h r
    cases h with
    | inl h =>
      change O.isoN (Sum.inl (h.1, (γ.val + h.2.1, h.2.2)))
        (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val h.2.1, add_comm γ.val r.2.1]
      exact hi.isoN_shift γ h r
    | inr Y =>
      change O.isoN (Sum.inr (γ.val + Y)) (r.1, (γ.val + r.2.1, r.2.2)) = _
      rw [add_comm γ.val Y, add_comm γ.val r.2.1]
      exact hi.isoN_shift' γ Y r
  have h := place_cut_bounds T U Q.rows p (fun r => g.coarsePlace r.2)
    (finePeriod T T' hc) hp (fun γ r => coarse_place_shift T T' hc γ r.2)
    (s := s) (by positivity : 0 ≤ c / (g.side : ℝ)) hI (N_place_weight hg ha hb)
  have he : (fun h (r : RowOf G') => T.placeDist (p (U.lift h))
      (g.coarsePlace (Q.rows.lift r).2)) =
      fun h r => T.placeDist
        (Sum.elim (fun h : RowOf G' => g.coarsePlace (T'.lift h.2.1, h.2.2))
          (fun Y => g.plaquettePlace (T'.lift Y)) h)
        (g.coarsePlace (T'.lift r.2.1, r.2.2)) := by
    funext h r
    cases h <;> rfl
  rw [he] at h
  exact h

end SigmaModel.EnergyLowerAt

