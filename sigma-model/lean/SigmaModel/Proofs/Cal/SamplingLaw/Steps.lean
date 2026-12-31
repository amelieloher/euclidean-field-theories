module

public import SigmaModel.Proofs.Cal.SamplingLaw.Draws
public import SigmaModel.Proofs.Cal.SamplingLaw.Uniform

/-!
# Cancellation of the normalisers, P2:L4586–4592

For fixed sides the face normalisers cancel, then for fixed corners the side normalisers cancel.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalSamplingLaw

open Compact Cal

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

attribute [local instance] isProbabilityMeasure_productUnif

-- These are only compared by their names; unification need not unfold them.
attribute [local irreducible] sideLen pieceZ pieceWeight productUnif

/-- The product of the side normalisers. -/
@[expose] noncomputable def sideNorm [NeZero (R / K)] (a₂ : ℝ) (cut : PassProfile 1 2)
    (c : Site (R / K) (R / K) → Sph n) : ℝ :=
  ∏ y : Site (R / K) (R / K), ∏ i : Fin 2, pieceZ K a₂ cut (sideBd c y i)

/-- The product of the face normalisers. -/
@[expose] noncomputable def faceNorm [NeZero (R / K)] (a₂ : ℝ) (cut : PassProfile 1 2)
    (c : Site (R / K) (R / K) → Sph n) (a : Sides R K n) : ℝ :=
  ∏ y : Site (R / K) (R / K), pieceZ K a₂ cut (faceBd c a y)

/-- The integral over the faces with their piece weights, for given corners and sides. -/
@[expose] noncomputable def faceInt [NeZero (R / K)] (a₂ : ℝ) (cut : PassProfile 1 2)
    (g : Config (Site R R) n → ℝ≥0∞) (c : Site (R / K) (R / K) → Sph n)
    (a : Sides R K n) : ℝ≥0∞ :=
  ∫⁻ uf, ENNReal.ofReal (∏ y, pieceWeight K a₂ cut (fill (faceBd c a y) (uf y))) *
    g (outF c fun y => fill (faceBd c a y) (uf y)) ∂facesUnif R K n

theorem measurable_faceInt [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)]
    {g : Config (Site R R) n → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : (Site (R / K) (R / K) → Sph n) × Sides R K n =>
      faceInt a₂ cut g p.1 p.2 := by
  have mfill : Measurable fun q : ((Site (R / K) (R / K) → Sph n) × Sides R K n) ×
      Faces R K n => (fun y => fill (faceBd q.1.1 q.1.2 y) (q.2 y) : Faces R K n) :=
    Measurable.of_eval fun y => measurable_fill.comp
      (((measurable_faceBd y).comp measurable_fst).prodMk
        ((measurable_pi_apply y).comp measurable_snd))
  unfold faceInt
  refine Measurable.lintegral_prod_right' (ν := facesUnif R K n)
    (f := fun q : ((Site (R / K) (R / K) → Sph n) × Sides R K n) × Faces R K n =>
      ENNReal.ofReal (∏ y, pieceWeight K a₂ cut (fill (faceBd q.1.1 q.1.2 y) (q.2 y))) *
        g (outF q.1.1 fun y => fill (faceBd q.1.1 q.1.2 y) (q.2 y))) ?_
  refine Measurable.mul (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun y _ => ?_))
    (hg.comp (measurable_outF.comp (measurable_fst.fst.prodMk mfill)))
  exact measurable_pieceWeight.comp ((measurable_pi_apply y).comp mfill)

theorem face_step [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)] (hK : 0 < K)
    (hcK : 0 < cK) (hS : S.PiecesValid K a₂ cut cK)
    {g : Config (Site R R) n → ℝ≥0∞} (hg : Measurable g)
    (c : Site (R / K) (R / K) → Sph n) (a : Sides R K n)
    (had : ∀ y, boundaryAdmissible K (faceBd c a y)) :
    ENNReal.ofReal (faceNorm a₂ cut c a) *
        ∫⁻ τ, g (outF c (faceDraw S c a τ))
          ∂(Measure.pi fun _ : Site (R / K) (R / K) => (volume : Measure unitInterval)) =
      faceInt a₂ cut g c a := by
  have width (y : Site (R / K) (R / K)) (i : Fin 2) := width_bounds hK y i
  have data (y : Site (R / K) (R / K)) :=
    (hS _ _ (width y 0).1 (width y 0).2 (Or.inr (width y 1))).2 _ (had y)
  have mF : Measurable fun b : Faces R K n => g (outF c b) :=
    hg.comp (measurable_outF.comp measurable_prodMk_left)
  exact lintegral_pieces (K := K) (a₂ := a₂) (cut := cut) (S := S)
    (fun y : Site (R / K) (R / K) => sideLen y 0) (fun y => sideLen y 1)
    (fun y => faceBd c a y)
    (fun y => (hS _ _ (width y 0).1 (width y 0).2 (Or.inr (width y 1))).1.comp
      measurable_prodMk_left)
    (fun y => hcK.trans_le (data y).1)
    (fun y => (data y).2.2.1) (fun b => g (outF c b)) mF

theorem side_cancel [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)] (hK : 2 ≤ K)
    (hcK : 0 < cK) (hS : S.PiecesValid K a₂ cut cK) (c : Site (R / K) (R / K) → Sph n)
    (Ψ : Sides R K n → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ENNReal.ofReal (sideNorm a₂ cut c) *
        ∫⁻ σ, Ψ (sideDraw S c σ)
          ∂(Measure.pi fun _ : Site (R / K) (R / K) =>
            Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) =
      ∫⁻ u, ENNReal.ofReal (∏ y, ∏ i, pieceWeight K a₂ cut (fill (sideBd c y i) (u y i))) *
        Ψ (sideFill c u) ∂sidesUnif R K n := by
  have width (y : Site (R / K) (R / K)) (i : Fin 2) := width_bounds (by omega : 0 < K) y i
  have data (y : Site (R / K) (R / K)) (i : Fin 2) :=
    (hS _ 0 (width y i).1 (width y i).2 (Or.inl rfl)).2 _ (side_admissible hK c y i)
  exact lintegral_pieces_nested (K := K) (a₂ := a₂) (cut := cut) (S := S)
    (fun (y : Site (R / K) (R / K)) (i : Fin 2) => sideLen y i) (fun _ _ => 0)
    (fun y i => sideBd c y i)
    (fun y i => (hS _ 0 (width y i).1 (width y i).2 (Or.inl rfl)).1.comp
      measurable_prodMk_left)
    (fun y i => hcK.trans_le (data y i).1)
    (fun y i => (data y i).2.2.1) Ψ hΨ

theorem sideNorm_nonneg [NeZero (R / K)] (hK : 2 ≤ K) (hcK : 0 < cK)
    (hS : S.PiecesValid K a₂ cut cK) (c : Site (R / K) (R / K) → Sph n) :
    0 ≤ sideNorm a₂ cut c := by
  unfold sideNorm
  refine Finset.prod_nonneg fun y _ => Finset.prod_nonneg fun i _ => ?_
  have hl := width_bounds (by omega : 0 < K) y i
  exact hcK.le.trans ((hS _ 0 hl.1 hl.2 (Or.inl rfl)).2 _ (side_admissible hK c y i)).1

/-- The face boundaries of sampled sides are admissible. -/
theorem sampled_admissible [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (c : Site (R / K) (R / K) → Sph n)
    (σ : Site (R / K) (R / K) → Fin 2 → unitInterval) (y : Site (R / K) (R / K)) :
    boundaryAdmissible K (faceBd c (sideDraw S c σ) y) := by
  set ω : Vertices R K n := fun v => (c v, Fin.snoc (α := fun _ => unitInterval) (σ v) 0)
    with hω
  have e : (sideOutput S ω : Sides R K n) = sideDraw S c σ := by
    funext v i
    change S.sample _ _ (sideBd c v i, Fin.snoc (α := fun _ => unitInterval) (σ v) 0
      i.castSucc) = S.sample _ _ (sideBd c v i, σ v i)
    rw [Fin.snoc_castSucc]
  have h := face_admissible hK hW hS ω y
  rw [e] at h
  exact h

attribute [local irreducible] faceDraw sideDraw glue outF faceInt sideNorm faceNorm

/-- The product of the normalisers times the output integral is the integral against the
terminal cuts. -/
theorem lintegral_draws [NeZero R] [NeZero (R / K)] [IsProbabilityMeasure (sphUnif n)]
    (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hcK : 0 < cK) (hS : S.PiecesValid K a₂ cut cK)
    {g : Config (Site R R) n → ℝ≥0∞} (hg : Measurable g)
    (c : Site (R / K) (R / K) → Sph n) :
    ∫⁻ σ, ∫⁻ τ, ENNReal.ofReal (sideNorm a₂ cut c * faceNorm a₂ cut c (sideDraw S c σ)) *
          g (outF c (faceDraw S c (sideDraw S c σ) τ))
          ∂(Measure.pi fun _ : Site (R / K) (R / K) => (volume : Measure unitInterval))
        ∂(Measure.pi fun _ : Site (R / K) (R / K) =>
          Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) =
      ∫⁻ u, ∫⁻ uf, g (glue c u uf) *
          ENNReal.ofReal (∏ e : Bond R, terminalPass K 8 a₂ cut (glue c u uf) e)
        ∂facesUnif R K n ∂sidesUnif R K n := by
  have hK0 : 0 < K := by omega
  have Zs_nonneg := sideNorm_nonneg (S := S) hK hcK hS c
  have face (σ : Site (R / K) (R / K) → Fin 2 → unitInterval) :
      ∫⁻ τ, ENNReal.ofReal (sideNorm a₂ cut c * faceNorm a₂ cut c (sideDraw S c σ)) *
          g (outF c (faceDraw S c (sideDraw S c σ) τ))
          ∂(Measure.pi fun _ : Site (R / K) (R / K) => (volume : Measure unitInterval)) =
        ENNReal.ofReal (sideNorm a₂ cut c) * faceInt a₂ cut g c (sideDraw S c σ) := by
    rw [← face_step hK0 hcK hS hg c _ (sampled_admissible hK hW hS c σ), ← mul_assoc,
      ← ENNReal.ofReal_mul Zs_nonneg]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have mΨ : Measurable fun a : Sides R K n => faceInt a₂ cut g c a :=
    (measurable_faceInt hg).comp measurable_prodMk_left
  rw [lintegral_congr face, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    side_cancel hK hcK hS c _ mΨ]
  refine lintegral_congr fun u => ?_
  unfold faceInt
  refine (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
    (lintegral_congr fun uf => ?_)
  have out : outF c (fun y => fill (faceBd c (sideFill c u) y) (uf y)) = glue c u uf :=
    outF_glue hK0 _ fun y k => face_glue hK hW y k
  rw [out, ← mul_assoc, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun y _ =>
    Finset.prod_nonneg fun i _ => pieceWeight_nonneg _), ← prod_pass hK hW, mul_comm]

end SigmaModel.CalSamplingLaw
