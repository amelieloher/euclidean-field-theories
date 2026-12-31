module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Exp.Marks.Partitions
import SigmaModel.Proofs.Exp.Marks.Integrability
import SigmaModel.Proofs.Bg.Sphere.Polar.Polar
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# MarkExpansion: finite partitions of the observation integrand

The draw, profile and signed-cover partitions in L1444, L1485 and L1494–L1499.
-/

public section

open MeasureTheory
open scoped Matrix
open Classical

namespace SigmaModel.ExpMarks

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']

private theorem outNorm_eq (hn : 0 < n) (b : ℝ) (e : Sph n) :
    outNorm n b = ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n := by
  let := isProbabilityMeasure_sphUnif hn
  let f (e : Sph n) := ∫ v : Sph n, Real.exp (-b * dist e v ^ 2 / 2) ∂sphUnif n
  have hd (v u : Sph n) : ‖(v : Amb n) - u‖ = dist u v := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]
  simp only [outNorm, hd]
  change (∫ v, f v ∂sphUnif n) = f e
  have he : ∀ e', f e' = f e := by
    intro e'
    obtain ⟨g, hg⟩ := Bg.SpherePolar.exists_spinRotation e e'
    have h := (Bg.SpherePolar.spinRotation_measurePreserving g).integral_comp
      (Bg.SpherePolar.spinRotation g).measurableEmbedding
      (fun v : Sph n => Real.exp (-b * dist e' v ^ 2 / 2))
    simpa only [f, ← hg, Bg.SpherePolar.spinRotation_dist] using h.symm
  simp [he]

theorem edges_univ {A : ℕ → ℝ} (X : StepOn 𝕜 n G G') (hg : X.g.IsRegular A)
    (hc : Periods.IsCoarse X.g X.T X.T') :
    X.edges Finset.univ = Finset.univ := by
  have hs : X.sites Finset.univ = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨⟨k, y⟩, hy⟩ := (FreeStep.block_digits hg.lawful).2 (X.T.lift x)
    change X.g.mat *ᵥ y + k.val = X.T.lift x at hy
    have hz : X.T.proj (X.g.mat *ᵥ (X.T'.lift (X.T'.proj y) - y)) = 0 :=
      (hc _).2 ⟨_, by simp [X.T'.proj_lift], rfl⟩
    rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hz
    refine Finset.mem_biUnion.mpr ⟨X.T'.proj y, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨k.val, k.property, ?_⟩
    rw [Periods.siteOf, map_add, hz, ← map_add, hy, X.T.proj_lift]
  rw [StepOn.edges, hs]
  ext e
  simp [Periods.bondsIn]

private noncomputable def draw (X : StepOn 𝕜 n G G') (σ : G' → Option X.g.block) :
    G' → Option Lattice := fun Y => (σ Y).map Subtype.val

omit [Fintype G] [Fintype G'] in
private theorem blockKernel_eq (hn : 0 < n) (X : StepOn 𝕜 n G G')
    (q : Config G n) (V : Config G' n) (Y : G') :
    X.g.blockKernel X.b (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) (V Y) =
      ∑ a : Option X.g.block, X.choiceWeight (draw X (fun _ => a)) q Y *
        Real.exp (-X.b * ‖(V Y : Amb n) - X.chosen (draw X (fun _ => a)) q Y‖ ^ 2 / 2) *
        (outNorm n X.b)⁻¹ := by
  rw [Fintype.sum_option]
  let v := X.g.mean (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n))
  let E (z : Amb n) := Real.exp (-X.b * ‖(V Y : Amb n) - z‖ ^ 2 / 2)
  let N (z : Amb n) := ∫ v' : Sph n, Real.exp (-X.b * ‖(v' : Amb n) - z‖ ^ 2 / 2) ∂sphUnif n
  let s (k : Lattice) := q (X.T.siteOf X.g X.T' Y k)
  change selector ‖v‖ * (E _ / N _) +
      (1 - selector ‖v‖) * ∑ k ∈ X.g.block, X.g.weight k * (E (s k) / N (s k)) =
    selector ‖v‖ * E (‖v‖⁻¹ • v) * (outNorm n X.b)⁻¹ +
      ∑ k : X.g.block, (1 - selector ‖v‖) * X.g.weight k * E (s k) * (outNorm n X.b)⁻¹
  congr 1
  · by_cases hv : v = 0
    · simp [hv, selector]
    · let e : Sph n := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      rw [show N (‖v‖⁻¹ • v) = outNorm n X.b from (outNorm_eq hn X.b e).symm, div_eq_mul_inv,
        mul_assoc]
  · rw [Finset.mul_sum, ← Finset.sum_subtype X.g.block (fun _ => Iff.rfl)
      (fun k => (1 - selector ‖v‖) * X.g.weight k * E (s k) * (outNorm n X.b)⁻¹)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show N (s k) = outNorm n X.b from (outNorm_eq hn X.b (s k)).symm, div_eq_mul_inv]
    ring

omit [Fintype G] in
private theorem kernel_product_eq (hn : 0 < n) (X : StepOn 𝕜 n G G')
    (q : Config G n) (V : Config G' n) :
    (∏ Y, X.g.blockKernel X.b (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) (V Y)) =
      ∑ σ : G' → Option X.g.block,
        (∏ Y, X.choiceWeight (draw X σ) q Y) *
        Real.exp (-X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen (draw X σ) q Y‖ ^ 2) *
        (outNorm n X.b)⁻¹ ^ Fintype.card G' := by
  simp_rw [blockKernel_eq hn X q V]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.mul_sum, Real.exp_sum]
  congr 2
  apply Finset.prod_congr rfl
  intro Y _
  congr 1
  simp only [draw, StepOn.chosen]
  ring

private theorem sum_patterns (X : StepOn 𝕜 n G G') (he : X.edges Finset.univ = Finset.univ)
    (hu : 0 < X.u) {M : ℕ} {s κ : ℝ} (hK : X.K.IsRegular X.T M X.u s κ)
    (vol : 𝕜) (V : Config G' n) (q : Config G n) (A : G' → Option Lattice) :
    (∑ m : Finset (Mark G G'), if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
      then ∑ Γ ∈ X.patternCovers m, X.patternIntegrand vol V m Γ A q else 0) =
    X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K q *
      (((∏ Y, X.choiceWeight A q Y) *
        Real.exp (-X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) *
        (outNorm n X.b)⁻¹ ^ Fintype.card G' : ℝ) : 𝕜) := by
  let E := -X.b * X.T.energy X.S X.lvl X.u q - X.T.polySum X.sym X.poly X.b X.u q
  let N := -X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2
  let F := NormedSpace.exp (vol * Fintype.card G -
    ∑ o, ∑ P, ∑ J, if X.T.Short X.u J q then X.F o P J q else 0)
  let Z : ℝ := (outNorm n X.b)⁻¹
  let c : 𝕜 := (Real.exp E : 𝕜) * (Real.exp N : 𝕜) * F * (Z : 𝕜) ^ Fintype.card G'
  have hfactor (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G))) :
      X.patternIntegrand vol V m Γ A q =
        ((X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
          ∏ α ∈ Γ, X.K α.1 α.2 q) * c := by
    have hEN : E - X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2 = E + N := by
      dsimp only [N]
      ring
    change ((X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A *
      Real.exp (E - X.b / 2 * ∑ Y, ‖(V Y : Amb n) - X.chosen A q Y‖ ^ 2) : ℝ) : 𝕜) *
      F * (∏ α ∈ Γ, X.K α.1 α.2 q) * (Z : 𝕜) ^ Fintype.card G' = _
    rw [hEN]
    simp only [Real.exp_add, RCLike.ofReal_mul, c]
    ring
  have hsum (m : Finset (Mark G G')) :
      (if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
        then ∑ Γ ∈ X.patternCovers m, X.patternIntegrand vol V m Γ A q else 0) =
      (if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
        then ∑ Γ ∈ X.patternCovers m,
          (X.allTests ⟨Finset.univ, m, V, q⟩ (Γ.biUnion Prod.snd) A : 𝕜) *
            ∏ α ∈ Γ, X.K α.1 α.2 q else 0) * c := by
    simp_rw [hfactor, ← Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [hsum]
  rw [← Finset.sum_mul, tests_cover_sum_eq X he hu hK q V A]
  change _ = (Real.exp E : 𝕜) * F * X.T.coverSum X.K X.u q *
    (((∏ Y, X.choiceWeight A q Y) * Real.exp N * Z ^ Fintype.card G' : ℝ) : 𝕜)
  simp only [c, RCLike.ofReal_mul, RCLike.ofReal_pow]
  ring

private theorem observe_integrand (hn : 0 < n) (X : StepOn 𝕜 n G G')
    (he : X.edges Finset.univ = Finset.univ) (hu : 0 < X.u)
    {M : ℕ} {s κ : ℝ} (hK : X.K.IsRegular X.T M X.u s κ)
    (vol : 𝕜) (V : Config G' n) (q : Config G n) :
    X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K q *
        ((∏ Y, X.g.blockKernel X.b
          (fun k => (q (X.T.siteOf X.g X.T' Y k) : Amb n)) (V Y) : ℝ) : 𝕜) =
      ∑ σ : G' → Option X.g.block, ∑ m : Finset (Mark G G'),
        if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
        then ∑ Γ ∈ X.patternCovers m, X.patternIntegrand vol V m Γ (draw X σ) q else 0 := by
  rw [kernel_product_eq hn X q V, RCLike.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => (sum_patterns X he hu hK vol V q (draw X σ)).symm

private theorem mark_expansion : MarkExpansion.Stmt := by
  intro 𝕜 _ n G G' _ _ _ _ X A r K δ κ hn hg hu _ hD hX vol V
  have he := edges_univ X hg hX.coarse
  have hI := patternIntegrand_integrable X hD hX vol V
  let valid (m : Finset (Mark G G')) := ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
  let f (σ : G' → Option X.g.block) (m : Finset (Mark G G')) (q : Config G n) : 𝕜 :=
    if valid m then ∑ Γ ∈ X.patternCovers m, X.patternIntegrand vol V m Γ (draw X σ) q else 0
  have hf (σ : G' → Option X.g.block) (m : Finset (Mark G G')) :
      Integrable (f σ m) (productUnif G n) := by
    by_cases hm : valid m
    · simpa only [f, hm, ite_true] using integrable_finsetSum (X.patternCovers m)
        (fun Γ _ => hI m Γ (draw X σ))
    · simp [f, hm]
  unfold StepGrid.observe
  rw [integral_congr_ae (Filter.Eventually.of_forall
    (observe_integrand (by omega) X he hu hX.cover vol V))]
  change (∫ q, ∑ σ, ∑ m, f σ m q ∂productUnif G n) = _
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun m _ => hf σ m))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun m _ => hf σ m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (∫ q, f σ m q ∂productUnif G n) =
    if valid m then ∑ Γ ∈ X.patternCovers m, X.patternInput vol V m Γ (draw X σ) else 0
  by_cases hm : valid m
  · rw [ite_eq_left hm]
    simp only [f, hm, ite_true, StepOn.patternInput]
    exact integral_finsetSum _ (fun Γ _ => hI m Γ (draw X σ))
  · simp [f, hm]

end SigmaModel.ExpMarks

namespace SigmaModel

theorem MarkExpansion.proof : MarkExpansion.Stmt := ExpMarks.mark_expansion

end SigmaModel
