module

public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Proofs.Entropy.Exterior.ProductDensity
public import SigmaModel.Proofs.Cal.SamplingLaw.Uncurry
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products of sampled pieces and the vertex product law, P2:L4556–4582, L4604

A product of normalisers times an integral over sampled pieces is an integral over uniform
pieces with the product of the piece weights. The vertex draws are corners and independent
seeds.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact MeasureTheory
open scoped ENNReal

variable {K n : ℕ} {a₂ : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

theorem measurable_fill {a b : ℕ} :
    Measurable fun p : Config (Cal.boundary a b) n × Config (Box a b) n => fill p.1 p.2 := by
  refine Measurable.of_eval fun x => ?_
  unfold fill
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_fill_right {a b : ℕ} (v : Config (Cal.boundary a b) n) :
    Measurable (fill v : Config (Box a b) n → Config (Box a b) n) :=
  measurable_fill.comp measurable_prodMk_left

theorem measurable_pieceWeight {a b : ℕ} :
    Measurable (pieceWeight K a₂ cut : Config (Box a b) n → ℝ) := by
  have := cut.smooth.continuous
  have h : Continuous (pieceWeight K a₂ cut : Config (Box a b) n → ℝ) := by
    unfold pieceWeight
    fun_prop
  exact h.measurable

theorem pieceWeight_nonneg {a b : ℕ} (q : Config (Box a b) n) : 0 ≤ pieceWeight K a₂ cut q :=
  Finset.prod_nonneg fun _ _ => (cut.bounds _).1

theorem measurable_pieceZ [IsProbabilityMeasure (sphUnif n)] {a b : ℕ} :
    Measurable (pieceZ K a₂ cut : Config (Cal.boundary a b) n → ℝ) := by
  have : IsProbabilityMeasure (productUnif (Box a b) n) := by
    unfold productUnif
    infer_instance
  exact ((measurable_pieceWeight.comp measurable_fill).stronglyMeasurable.integral_prod_right'
    (ν := productUnif (Box a b) n)).measurable

/-- The normalisers cancel: sampled pieces are uniform pieces with the piece weights. -/
theorem lintegral_pieces [IsProbabilityMeasure (sphUnif n)] {I : Type*} [Fintype I]
    (a b : I → ℕ) (v : (i : I) → Config (Cal.boundary (a i) (b i)) n)
    (hm : ∀ i, Measurable fun s => S.sample (a i) (b i) (v i, s))
    (hZ : ∀ i, 0 < pieceZ K a₂ cut (v i))
    (hmap : ∀ i, (volume : Measure unitInterval).map (fun s => S.sample (a i) (b i) (v i, s)) =
      pieceLaw K a₂ cut (v i))
    (F : ((i : I) → Config (Box (a i) (b i)) n) → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (∏ i, pieceZ K a₂ cut (v i)) *
        ∫⁻ s, F (fun i => S.sample (a i) (b i) (v i, s i))
          ∂(Measure.pi fun _ : I => (volume : Measure unitInterval)) =
      ∫⁻ u, ENNReal.ofReal (∏ i, pieceWeight K a₂ cut (fill (v i) (u i))) *
          F (fun i => fill (v i) (u i))
        ∂(Measure.pi fun i => productUnif (Box (a i) (b i)) n) := by
  have pu (i : I) : IsProbabilityMeasure (productUnif (Box (a i) (b i)) n) := by
    unfold productUnif
    infer_instance
  have mf (i : I) : Measurable (fill (v i) : Config (Box (a i) (b i)) n → _) :=
    measurable_fill.comp measurable_prodMk_left
  set d : (i : I) → Config (Box (a i) (b i)) n → ℝ≥0∞ := fun i u =>
    ENNReal.ofReal (pieceWeight K a₂ cut (fill (v i) u) / pieceZ K a₂ cut (v i)) with hd
  have md (i : I) : Measurable (d i) :=
    ((measurable_pieceWeight.comp (mf i)).div_const _).ennreal_ofReal
  have law (i : I) : (volume : Measure unitInterval).map (fun s => S.sample (a i) (b i) (v i, s)) =
      ((productUnif (Box (a i) (b i)) n).withDensity (d i)).map (fill (v i)) := hmap i
  have p1 (i : I) : IsProbabilityMeasure
      (((productUnif (Box (a i) (b i)) n).withDensity (d i)).map (fill (v i))) := by
    rw [← law i]
    exact (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  have p2 (i : I) : IsProbabilityMeasure ((productUnif (Box (a i) (b i)) n).withDensity (d i)) :=
    (Measure.isProbabilityMeasure_map_iff (mf i).aemeasurable).1 (p1 i)
  have mfill : Measurable fun (u : (i : I) → Config (Box (a i) (b i)) n) i => fill (v i) (u i) :=
    Measurable.of_eval fun i => (mf i).comp (measurable_pi_apply i)
  have msample : Measurable fun (s : I → unitInterval) i => S.sample (a i) (b i) (v i, s i) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  have sf (i : I) : SigmaFinite
      ((volume : Measure unitInterval).map fun s => S.sample (a i) (b i) (v i, s)) := by
    rw [law i]
    infer_instance
  have key : (Measure.pi fun _ : I => (volume : Measure unitInterval)).map
      (fun s i => S.sample (a i) (b i) (v i, s i)) =
      ((Measure.pi fun i => productUnif (Box (a i) (b i)) n).withDensity
        (fun u => ∏ i, d i (u i))).map (fun u i => fill (v i) (u i)) := by
    rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable),
      ← EntropyExterior.pi_withDensity (fun i => productUnif (Box (a i) (b i)) n) d md,
      Measure.pi_map_pi (fun i => (mf i).aemeasurable)]
    exact congrArg Measure.pi (funext law)
  have md' : Measurable fun u : (i : I) → Config (Box (a i) (b i)) n => ∏ i, d i (u i) :=
    Finset.measurable_prod _ fun i _ => (md i).comp (measurable_pi_apply i)
  rw [← lintegral_map hF msample, key, lintegral_map hF mfill]
  have hF' : Measurable fun u : (i : I) → Config (Box (a i) (b i)) n =>
      F (fun i => fill (v i) (u i)) := hF.comp mfill
  rw [lintegral_withDensity_eq_lintegral_mul _ md' hF']
  refine (lintegral_const_mul _ (md'.mul hF')).symm.trans (lintegral_congr fun u => ?_)
  change _ * ((∏ i, d i (u i)) * _) = _
  rw [← mul_assoc]
  congr 1
  rw [hd, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hZ i).le),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => pieceWeight_nonneg _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul (hZ i).le, mul_div_cancel₀ _ (hZ i).ne']

/-- `lintegral_pieces` for pieces with two indices. -/
theorem lintegral_pieces_nested [IsProbabilityMeasure (sphUnif n)] {I J : Type*} [Fintype I]
    [Fintype J] (a b : I → J → ℕ) (v : ∀ i j, Config (Cal.boundary (a i j) (b i j)) n)
    (hm : ∀ i j, Measurable fun s => S.sample (a i j) (b i j) (v i j, s))
    (hZ : ∀ i j, 0 < pieceZ K a₂ cut (v i j))
    (hmap : ∀ i j, (volume : Measure unitInterval).map
      (fun s => S.sample (a i j) (b i j) (v i j, s)) = pieceLaw K a₂ cut (v i j))
    (Ψ : (∀ i j, Config (Box (a i j) (b i j)) n) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ENNReal.ofReal (∏ i, ∏ j, pieceZ K a₂ cut (v i j)) *
        ∫⁻ s, Ψ (fun i j => S.sample (a i j) (b i j) (v i j, s i j))
          ∂(Measure.pi fun _ : I => Measure.pi fun _ : J => (volume : Measure unitInterval)) =
      ∫⁻ u, ENNReal.ofReal (∏ i, ∏ j, pieceWeight K a₂ cut (fill (v i j) (u i j))) *
          Ψ (fun i j => fill (v i j) (u i j))
        ∂(Measure.pi fun i => Measure.pi fun j => productUnif (Box (a i j) (b i j)) n) := by
  have pu (i : I) (j : J) : IsProbabilityMeasure (productUnif (Box (a i j) (b i j)) n) := by
    unfold productUnif
    infer_instance
  have mcur : Measurable fun
      (x : (p : I × J) → Config (Box (a p.1 p.2) (b p.1 p.2)) n) =>
      (fun i j => x (i, j) : ∀ i j, Config (Box (a i j) (b i j)) n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i, j)
  have h := lintegral_pieces (K := K) (a₂ := a₂) (cut := cut) (S := S)
    (fun p : I × J => a p.1 p.2) (fun p => b p.1 p.2) (fun p => v p.1 p.2)
    (fun p => hm p.1 p.2) (fun p => hZ p.1 p.2) (fun p => hmap p.1 p.2)
    (fun x => Ψ (fun i j => x (i, j))) (hΨ.comp mcur)
  have msample : Measurable fun s : I × J → unitInterval =>
      Ψ (fun i j => S.sample (a i j) (b i j) (v i j, s (i, j))) :=
    hΨ.comp (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (hm i j).comp (measurable_pi_apply (i, j)))
  have flat := (uncurry_preserving (I := I) (J := J)
    (fun _ _ => (volume : Measure unitInterval))).lintegral_comp msample
  have mfill : Measurable fun
      (x : (p : I × J) → Config (Box (a p.1 p.2) (b p.1 p.2)) n) =>
      (fun i j => fill (v i j) (x (i, j)) : ∀ i j, Config (Box (a i j) (b i j)) n) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (measurable_fill_right (v i j)).comp (measurable_pi_apply (i, j))
  have mw : Measurable fun
      (x : (p : I × J) → Config (Box (a p.1 p.2) (b p.1 p.2)) n) =>
      ENNReal.ofReal (∏ p, pieceWeight K a₂ cut (fill (v p.1 p.2) (x p))) *
        Ψ (fun i j => fill (v i j) (x (i, j))) :=
    (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun p _ =>
      measurable_pieceWeight.comp ((measurable_fill_right (v p.1 p.2)).comp
        (measurable_pi_apply p)))).mul (hΨ.comp mfill)
  have back := (uncurry_preserving (I := I) (J := J)
    (fun i j => productUnif (Box (a i j) (b i j)) n)).lintegral_comp mw
  have prodZ : (∏ i, ∏ j, pieceZ K a₂ cut (v i j)) =
      ∏ p : I × J, pieceZ K a₂ cut (v p.1 p.2) :=
    (Fintype.prod_prod_type (fun p : I × J => pieceZ K a₂ cut (v p.1 p.2))).symm
  rw [prodZ]
  refine (congrArg (_ * ·) flat).trans (h.trans (back.symm.trans (lintegral_congr fun u => ?_)))
  exact congrArg (fun r => ENNReal.ofReal r * Ψ (fun i j => fill (v i j) (u i j)))
    (Fintype.prod_prod_type (fun p : I × J => pieceWeight K a₂ cut (fill (v p.1 p.2) (u p.1 p.2))))

/-- The corners and the seeds of the vertex draws are independent and uniform. -/
theorem split_preserving [IsProbabilityMeasure (sphUnif n)] (Y : Type*) [Fintype Y] :
    MeasurePreserving
      (fun ω : Y → Vertex n => ((fun y => (ω y).1),
        ((fun y (i : Fin 2) => (ω y).2 i.castSucc), (fun y => (ω y).2 2))))
      (Measure.pi fun _ : Y =>
        (sphUnif n).prod (Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval)))
      ((Measure.pi fun _ : Y => sphUnif n).prod
        ((Measure.pi fun _ : Y => Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)).prod
          (Measure.pi fun _ : Y => (volume : Measure unitInterval)))) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (Sph n) (Fin 3 → unitInterval) Y
    (fun _ => sphUnif n) (fun _ => Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval))
  have h2 := measurePreserving_pi
    (fun _ : Y => Measure.pi fun _ : Fin 3 => (volume : Measure unitInterval))
    (fun _ : Y => (volume : Measure unitInterval).prod
      (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)))
    (fun _ => measurePreserving_piFinSuccAbove
      (fun _ : Fin 3 => (volume : Measure unitInterval)) 2)
  have h3 := measurePreserving_arrowProdEquivProdArrow unitInterval (Fin 2 → unitInterval) Y
    (fun _ => volume) (fun _ => Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))
  have h4 := (Measure.measurePreserving_swap.comp (h3.comp h2))
  have h5 := ((MeasurePreserving.id (Measure.pi fun _ : Y => sphUnif n)).prod h4).comp h1
  have he : ∀ i : Fin 2, (2 : Fin 3).succAbove i = i.castSucc := by decide
  convert h5 using 1
  funext ω
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext y i
  change (ω y).2 i.castSucc = (ω y).2 ((2 : Fin 3).succAbove i)
  rw [he]

end SigmaModel.CalSamplingLaw
