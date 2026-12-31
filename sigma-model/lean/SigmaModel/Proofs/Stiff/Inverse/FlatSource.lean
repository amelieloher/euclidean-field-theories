module

public import SigmaModel.Proofs.Stiff.Inverse.MixedDerivative
public import SigmaModel.Proofs.Stiff.RegularWallFreeEnergy.Jets
public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets

/-!
# ConditionalInverse: source in the real coordinates of the coarse chart
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff RegularWallFreeEnergy RegularFamily

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {N : Option ℕ}
local notation "Z" => EuclidCoords g.X d
local notation "K" => (g.Y × Fin (d+1))

/-- Differentiation along a coarse variation is a finite linear combination of the chart
coordinate derivatives. -/
theorem coarseVariation_flat (w : g.Y → Amb (d+1)) {U : Set (K → ℝ)}
    (hF : EuclidParamTest U (D.ambientFamily V E N)) (hV : fieldCoord V ∈ U) (z : Z) :
    coarseVariation (D.family V E N) V w z =
      ∑ k : K, w k.1 k.2 * euclidJet (D.ambientFamily V E N) [k] [] (fieldCoord V) z := by
  let F : (K → ℝ) → ℝ := fun t => D.ambientFamily V E N t z
  let v : K → ℝ := fun k => w k.1 k.2
  let t₀ := fieldCoord V
  have hd : DifferentiableAt ℝ F t₀ := by
    have h := EuclidParameters.mixed_smooth_param hF z []
    exact (h.contDiffAt (hF.1.mem_nhds hV)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun t : ℝ => t₀ + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add t₀)
  have h₀ : t₀ + (0 : ℝ) • v = t₀ := by simp
  have hh := (h₀.symm ▸ hd.hasFDerivAt).comp_hasDerivAt 0 hpath
  have he : (F ∘ fun t : ℝ => t₀ + t • v) = fun t =>
      normalizedExtension (fun V' => D.family V E N V' z)
        (fun Y => (V Y : Amb (d+1)) + t • w Y) := by
    funext t
    unfold F ConditionalData.ambientFamily
    congr 1
  rw [coarseVariation, ← he, hh.deriv, h₀]
  have hv : v = ∑ k : K, v k • Pi.single k (1 : ℝ) := by
    funext k
    simp [Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- The canonical response source is a sum of two-jets, one per coarse scalar direction. -/
theorem canonical_source_flat (w : g.Y → Amb (d+1)) {U : Set (K → ℝ)}
    (hF : EuclidParamTest U (D.ambientFamily V E N)) (hV : fieldCoord V ∈ U)
    (z : Z) (a : EuclidCoord g.X d) :
    euclidGrad (coarseVariation (D.family V E N) V w) z a =
      ∑ k : K, w k.1 k.2 * euclidJet (D.ambientFamily V E N) [k] [a] (fieldCoord V) z := by
  let f (k : K) := euclidJet (D.ambientFamily V E N) [k] [] (fieldCoord V)
  have hF' : coarseVariation (D.family V E N) V w = ∑ k : K, w k.1 k.2 • f k := by
    funext z
    rw [coarseVariation_flat w hF hV z, Finset.sum_apply]
    rfl
  have hd (k : K) : Differentiable ℝ (f k) :=
    (euclid_jet_smooth hF hV [k] []).differentiable (by simp)
  change fderiv ℝ (coarseVariation (D.family V E N) V w) z (Pi.single a 1) = _
  rw [hF', fderiv_sum (fun k _ => ((hd k) z).const_smul _), _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_smul ((hd k) z)]
  change w k.1 k.2 * Bg.coordDeriv a (f k) z = _
  rw [euclid_jet_coordDeriv hF hV]

/-- Polynomial jets of the chart family give polynomial jets of the canonical affine response. -/
theorem canonical_source_jets (w : g.Y → Amb (d+1)) {U : Set (K → ℝ)}
    (hF : EuclidParamTest U (D.ambientFamily V E N)) (hV : fieldCoord V ∈ U)
    (a : EuclidCoord g.X d) :
    Bg.HasPolynomialJets (fun z => euclidGrad (coarseVariation (D.family V E N) V w) z a) := by
  have he : (fun z => euclidGrad (coarseVariation (D.family V E N) V w) z a) =
      ∑ k : K, (fun z => w k.1 k.2 *
        euclidJet (D.ambientFamily V E N) [k] [a] (fieldCoord V) z) := by
    funext z
    rw [canonical_source_flat w hF hV, Finset.sum_apply]
  rw [he]
  refine Bg.Homotopy.jets_sum _ fun k _ =>
    Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _) ?_
  exact EuclidFamilyJets.proof d U (D.ambientFamily V E N) hF (fieldCoord V) hV [k] [a]

end

end SigmaModel.ConditionalInverse
