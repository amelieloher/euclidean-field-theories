module

public import SigmaModel.Proofs.Step.Long.Prediction
public import SigmaModel.Proofs.Obs.Loads.LoadProjection
public import SigmaModel.Proofs.Exp.IntegralBase.SizeBounds
public import SigmaModel.Proofs.Step.NominalFold.Ball

/-! Region and anchor counting estimates for Contract (L1804, L1826, L1879–L1883). -/

public section

namespace SigmaModel.Contraction

open scoped Classical
open ObsLoads ResidualWalks

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G')

theorem place_subset_region (x : G) (Q : Finset G) :
    X.placeOf x Q ⊆ X.regionOf x Q := by
  intro Y hY
  apply Finset.mem_biUnion.mpr
  refine ⟨Y, hY, Finset.mem_image.mpr ⟨X.T'.lift Y, ?_, X.T'.proj_lift Y⟩⟩
  apply (Tools.mem_plane_ball ..).mpr
  simp [euclNorm]
  positivity

theorem region_anchor (x : G) (Q : Finset G) :
    X.T.blockOf X.g X.T' x ∈ X.regionOf x Q :=
  place_subset_region X x Q (Finset.mem_insert_self ..)

theorem support_in_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x : G) (Q : Finset G) : Q ⊆ X.sites (X.regionOf x Q) := by
  intro y hy
  apply (Tools.step_mem_sites_iff X hg hc _ _).mpr
  apply place_subset_region
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)

theorem bonds_mono (T : Periods G) {P Q : Finset G} (h : P ⊆ Q) :
    T.bondsIn P ⊆ T.bondsIn Q := by
  intro e he
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at he ⊢
  exact ⟨h he.1, h he.2⟩

theorem sites_mono {P Q : Finset G'} (h : P ⊆ Q) : X.sites P ⊆ X.sites Q := by
  intro y hy
  obtain ⟨Y, hY, hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨Y, h hY, hy⟩

theorem graph_in_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x : G) (Q : Finset G) (E : Finset (EdgeOf G)) (he : X.T.sites E ⊆ Q) :
    E ⊆ X.edges (X.regionOf x Q) := by
  intro e hem
  have h₁ := he (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hem))
  have h₂ := he (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip hem))
  simp only [StepOn.edges, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  exact ⟨support_in_region X hg hc x Q h₁, support_in_region X hg hc x Q h₂⟩

theorem region_load : ∃ C : ℝ, 0 < C ∧
    ∀ (𝕜 G G' : Type) [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] (n : ℕ)
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G), X.g.IsLawful →
      X.T.IsCoarse X.g X.T' → 1 ≤ X.M → 1 ≤ X.M' → X.M ≤ 2 * X.M' → x ∈ Q →
      (X.T'.load X.M' (X.regionOf x Q) : ℝ) ≤ C * (1 + X.T.load X.M Q / X.g.side) := by
  obtain ⟨C, hC, h⟩ := LoadProjection.proof 100
  refine ⟨C, hC, fun 𝕜 G G' _ _ _ n X x Q hg hc hM hM' hMM hx => ?_⟩
  apply h X.g G G' X.T X.T' X.M X.M' Q (X.regionOf x Q) hg hc hM hM' hMM
  intro Y hY
  obtain ⟨Z, hZ, hd⟩ := wide_near X.T' X.g X.M X.M' hg.side_pos hM' hMM _ Y hY
  rcases Finset.mem_insert.mp hZ with rfl | hZ
  · exact ⟨x, hx, hd⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hZ
    exact ⟨y, hy, hd⟩

/-- The widened region of a short term is contained in the gathered ball, including on tori. -/
theorem region_subset_ball {C : ℝ} (hC : 0 < C) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hM' : (20 : ℝ) ≤ X.M')
    (hMM : (X.M : ℝ) ≤ 2 * X.M') (x : G) (Q : Finset G)
    (hdiam : ∀ y ∈ Q, (X.T.graphDist x y : ℝ) ≤ C * X.M * X.T.load X.M Q)
    (hside : (16 * (40 + 4 * C)) ^ 2 ≤ (X.g.side : ℝ))
    (hload : (X.T.load X.M Q : ℝ) ≤ (X.g.side : ℝ) ^ (1 / 4 : ℝ)) :
    X.regionOf x Q ⊆ X.T'.ball X.M' (X.T.blockOf X.g X.T' x) := by
  let ℓ := (X.g.side : ℝ)
  let h := (X.T.load X.M Q : ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; exact_mod_cast hg.side_pos
  have hℓ₁ : 1 ≤ ℓ := by dsimp [ℓ]; exact_mod_cast hg.side_pos
  have hh : h ≤ Real.sqrt ℓ := hload.trans (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hℓ₁ (by norm_num))
  have hs : 16 * (40 + 4 * C) ≤ Real.sqrt ℓ := by
    rw [Real.le_sqrt (by positivity) hℓ.le]; exact hside
  have hr : 1 ≤ Real.sqrt ℓ := by simpa using Real.sqrt_le_sqrt hℓ₁
  have hb : 40 + 4 * C * h ≤ ℓ / 16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * C by positivity),
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg ℓ),
      mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 40 by norm_num), Real.sq_sqrt hℓ.le]
  intro Y hY
  obtain ⟨Z, hZ, hZY⟩ := Finset.mem_biUnion.mp hY
  have hZY' := projected_ball_distance X.T' hZY
  have hZX : (X.T'.graphDist (X.T.blockOf X.g X.T' x) Z : ℝ) ≤
      4 * (1 + C * X.M * h / ℓ) := by
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · rw [graphDist_self, Nat.cast_zero]; positivity
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hZ
      exact (MovedLongAux.block_dist_le hg hc x y).trans (by gcongr; exact hdiam y hy)
  have htri : (X.T'.graphDist (X.T.blockOf X.g X.T' x) Y : ℝ) ≤
      (X.T'.graphDist (X.T.blockOf X.g X.T' x) Z : ℝ) +
      X.T'.graphDist Z Y := by exact_mod_cast graphDist_triangle X.T' _ _ _
  have hdiv : (40 * (X.M : ℝ) + 4 * (C * X.M * h)) / ℓ ≤ X.M' / 8 := by
    apply (div_le_iff₀ hℓ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) X.M),
      mul_le_mul_of_nonneg_right hMM hℓ.le]
  apply projected_ball_mem X.T'
  change _ ≤ 2 * (20 * (X.M : ℝ) / ℓ + 3) at hZY'
  have he : 4 * (1 + C * X.M * h / ℓ) + 2 * (20 * (X.M : ℝ) / ℓ + 3) =
      10 + (40 * (X.M : ℝ) + 4 * (C * X.M * h)) / ℓ := by ring
  linarith only [htri, hZX, hZY', hdiv, hM', he]

theorem anchor_card (hg : X.g.IsLawful) (Y : G') :
    ((X.sites {Y}).card : ℝ) ≤ 441 * (X.g.side : ℝ) ^ 2 := by
  have hc := IntegralBase.region_site_card X {Y}
  simp only [Finset.card_singleton, one_mul] at hc
  have h := hc.trans (IntegralBase.block_card_bound X hg X.g.side (Or.inl rfl))
  have h' : ((X.sites {Y}).card : ℝ) ≤ (20 * (X.g.side : ℝ) + 1) ^ 2 := by exact_mod_cast h
  refine h'.trans ?_
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  nlinarith

end SigmaModel.Contraction
