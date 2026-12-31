module

public import SigmaModel.Proofs.Count.TransferSmooth.BasisJets
public import SigmaModel.Proofs.Count.TransferSmooth.Graph
public import SigmaModel.Proofs.Count.TransferSmooth.Polynomial

/-! # Retained kinetic coefficient differences (L7010–L7019, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical LocSiteSums

abbrev RootLabel := EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice

@[expose] noncomputable def rootCoefficient {n : ℕ} (R : Restoration ℂ n)
    (Y : Lattice) (l : RootLabel) : ℝ :=
  coarseEndWeight Periods.plane l.1 Y / 2 *
    (R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
      R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2)

private theorem squareAvg_sub {n : ℕ} (R S : Restoration ℂ n)
    (hsym : R.sym = S.sym) (hc₀ : R.geom.c₀ = S.geom.c₀)
    (Y : Lattice) (l : RootLabel) (q : Config Lattice n) :
    ((R.squareAvg Y l.1 l.2.1 l.2.2 q - S.squareAvg Y l.1 l.2.1 l.2.2 q : ℝ) : ℂ) =
      ((rootCoefficient R Y l - rootCoefficient S Y l : ℝ) : ℂ) *
        rootBasis R.sym (fun j => (q (rootRead Y l.2.1 l.2.2 j) : Amb n)) := by
  unfold Restoration.squareAvg
  rw [← hsym, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [Restoration.squarePart, hc₀, add_sub_add_left_eq_sub]
  unfold Restoration.rootPart rootBasis rootCoefficient
  push_cast
  -- expand each common rotated chord; its prefactor is the only change
  have he (g : Bool × Bool × Bool) :
      inner ℝ (Periods.plane.diff (Restoration.turned g Y q) l.2.1)
        (Periods.plane.diff (Restoration.turned g Y q) l.2.2) =
      inner ℝ ((q (rootRead Y l.2.1 l.2.2 (g, 1)) : Amb n) -
          (q (rootRead Y l.2.1 l.2.2 (g, 0)) : Amb n))
        ((q (rootRead Y l.2.1 l.2.2 (g, 3)) : Amb n) -
          (q (rootRead Y l.2.1 l.2.2 (g, 2)) : Amb n)) := by
    simp [Periods.diff, Periods.tip, Periods.step, Periods.plane, Restoration.turned, rootRead]
  simp_rw [he]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  ring

private theorem root_endpoints {n : ℕ} (R : Restoration ℂ n)
    (hs : (false, false, false) ∈ R.sym) (Y : Lattice) (f h : EdgeOf Lattice)
    (E : Finset (EdgeOf Lattice)) (he : R.squareGraph Y f h = E) :
    f.1 ∈ Periods.plane.sites E ∧ f.1 + unitStep f.2 ∈ Periods.plane.sites E ∧
      h.1 ∈ Periods.plane.sites E ∧ h.1 + unitStep h.2 ∈ Periods.plane.sites E := by
  let d : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
      (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]
  have he' : R.graph Y d = E := he
  have h1 := (restoration_graph_reads R Y d).2.2 _ hs 0
  have h2 := (restoration_graph_reads R Y d).2.2 _ hs 1
  rw [he'] at h1 h2
  exact ⟨by simpa [d, sqMap, toLattice_toPlane] using h1.1,
    by simpa [d, sqMap, toLattice_toPlane] using h1.2,
    by simpa [d, sqMap, toLattice_toPlane] using h2.1,
    by simpa [d, sqMap, toLattice_toPlane] using h2.2⟩

private noncomputable def incidentEdges (Y : Lattice) : Finset (EdgeOf Lattice) :=
  (Finset.univ.image fun μ : Fin 2 => (Y, μ)) ∪
    (Finset.univ.image fun μ : Fin 2 => (Y - unitStep μ, μ))

private theorem incidentEdges_card (Y : Lattice) : (incidentEdges Y).card ≤ 4 := by
  unfold incidentEdges
  have h₁ : (Finset.univ.image fun μ : Fin 2 => (Y, μ)).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  have h₂ : (Finset.univ.image fun μ : Fin 2 => (Y - unitStep μ, μ)).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem squareAvg_eq_zero {n : ℕ} (R : Restoration ℂ n) (Y : Lattice)
    (l : RootLabel) (hl : l.1 ∉ incidentEdges Y) (q : Config Lattice n) :
    R.squareAvg Y l.1 l.2.1 l.2.2 q = 0 := by
  have h₁ : l.1.1 ≠ Y := by
    intro h
    apply hl
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l.1.2, Finset.mem_univ _, by
      exact Prod.ext h.symm rfl⟩)
  have h₂ : Periods.plane.tip l.1 ≠ Y := by
    intro h
    apply hl
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l.1.2, Finset.mem_univ _, ?_⟩)
    apply Prod.ext
    · change l.1.1 + unitStep l.1.2 = Y at h
      rw [← h]
      abel_nf
    · rfl
  simp [Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart, coarseEndWeight,
    h₁, h₂]

private theorem energyRaw_finite {n : ℕ} (R : Restoration ℂ n)
    (hs : (false, false, false) ∈ R.sym) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (q : Config Lattice n) :
    let S := incidentEdges Y ×ˢ
      ((Periods.plane.sites E ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ
        (Periods.plane.sites E ×ˢ (Finset.univ : Finset (Fin 2))))
    R.energyRaw Y P E q =
      ∑ l ∈ S, if Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E then
        (R.squareAvg Y l.1 l.2.1 l.2.2 q : ℂ) else 0 := by
  intro S
  unfold Restoration.energyRaw
  rw [tsum_eq_sum (s := S)]
  · push_cast
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp
  · intro l hl
    split_ifs with he
    · have hp := root_endpoints R hs Y l.2.1 l.2.2 E he.2
      have hne : l.1 ∉ incidentEdges Y := fun h => hl (Finset.mem_product.mpr
        ⟨h, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp.1, Finset.mem_univ _⟩,
          Finset.mem_product.mpr ⟨hp.2.2.1, Finset.mem_univ _⟩⟩⟩)
      exact squareAvg_eq_zero R Y l hne q
    · rfl

/-- The retained kinetic coefficient difference is linear in the products of the root entries. -/
theorem energyRaw_data_jet (n r : ℕ) (sym : Finset (Bool × Bool × Bool))
    (u : ℝ) (hu : 0 < u) (D N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S : Restoration ℂ n),
      R.sym = sym → S.sym = sym → (false, false, false) ∈ sym →
      R.geom.c₀ = S.geom.c₀ →
      ∀ t : ℝ, 0 ≤ t →
      (∀ Y l, |rootCoefficient R Y l - rootCoefficient S Y l| ≤ t) →
      ∀ (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)),
      (Periods.plane.sites E).card ≤ N →
      (∀ x ∈ Periods.plane.sites E, stepNorm (x - Y) ≤ D) →
      Periods.plane.JetLe r u Y E ((R.energyRaw - S.energyRaw) Y P E) (C * t) := by
  obtain ⟨K, hK, hjet⟩ := rootBasis_jet n r sym u hu D
  let C : ℝ := 4 * ((N : ℝ) * 2) ^ 2 * K
  refine ⟨C, by positivity, ?_⟩
  intro R S hR hS hid hc₀ t ht hcoef Y P E hN hD
  have hs : R.sym = S.sym := hR.trans hS.symm
  let Z := incidentEdges Y ×ˢ
    ((Periods.plane.sites E ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ
      (Periods.plane.sites E ×ˢ (Finset.univ : Finset (Fin 2))))
  let f (l : RootLabel) (q : Config Lattice n) : ℂ :=
    if Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E then
      ((rootCoefficient R Y l - rootCoefficient S Y l : ℝ) : ℂ) *
        rootBasis sym (fun j => (q (rootRead Y l.2.1 l.2.2 j) : Amb n))
    else 0
  have he : (R.energyRaw - S.energyRaw) Y P E = fun q => ∑ l ∈ Z, f l q := by
    funext q
    simp only [Pi.sub_apply]
    rw [energyRaw_finite R (hR.symm ▸ hid) Y P E q,
      energyRaw_finite S (hS.symm ▸ hid) Y P E q]
    change (∑ l ∈ Z, _) - ∑ l ∈ Z, _ = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have he : R.squareGraph Y l.2.1 l.2.2 = S.squareGraph Y l.2.1 l.2.2 := by
      unfold Restoration.squareGraph
      rw [restoration_graph_eq_of_sym R S hs]
    rw [← he]
    unfold f
    split_ifs
    · rw [← Complex.ofReal_sub, squareAvg_sub R S hs hc₀ Y l q, hR]
    · simp
  have hjet' (l : RootLabel) : Periods.plane.JetLe r u Y E (f l) (t * K) := by
    unfold f
    by_cases h : Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E
    · simp only [ite_eq_left h]
      obtain ⟨h1,h2,h3,h4⟩ := root_endpoints R (hR.symm ▸ hid) Y l.2.1 l.2.2 E h.2
      apply Tools.jetLe_mono (Tools.jetLe_const_mul _
        (hjet Y l.2.1 l.2.2 E ⟨hD _ h1, hD _ h2⟩ ⟨hD _ h3, hD _ h4⟩)
        (fun q _ m A => rootBasis_rotation_smooth sym Y l.2.1 l.2.2 A q))
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcoef Y l) hK.le
    · simp only [ite_eq_right h]
      exact Tools.jetLe_mono Tools.jetLe_zero (mul_nonneg ht hK.le)
  have hsm (l : RootLabel) (q : Config Lattice n) (m : ℕ) (A : Fin m → Lattice → Skew n) :
      ContDiffAt ℝ r (fun z => f l (rotateSpins A z q)) 0 := by
    unfold f
    split_ifs
    · exact contDiffAt_const.mul (rootBasis_rotation_smooth sym Y l.2.1 l.2.2 A q)
    · exact contDiffAt_const
  rw [he]
  apply Tools.jetLe_mono (Tools.jetLe_sum Z (fun l _ => hjet' l)
    (fun l _ q _ m A => hsm l q m A))
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Z.card : ℝ) ≤ 4 * ((N : ℝ) * 2) ^ 2 := by
    have h : Z.card ≤ 4 * (N * 2) ^ 2 := by
      dsimp only [Z]
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, pow_two]
      gcongr
      exact incidentEdges_card Y
    exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg ht hK.le)).trans_eq (by dsimp [C]; ring)

end SigmaModel.CountTransfer

