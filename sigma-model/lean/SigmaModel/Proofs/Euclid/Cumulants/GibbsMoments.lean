module

public import SigmaModel.Proofs.Euclid.Cumulants.JetProducts
public import SigmaModel.Proofs.Euclid.Cumulants.PartialPermutation
import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Moments

/-! Differentiation of moments of potential derivatives, P2:L2610–2614. -/

public section

open Finset Set MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.EuclidCumulants

open EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    {γ b : ℝ} {J : Type*} [DecidableEq J]

local notation "Z" => EuclidCoords ι d
local notation "P" => (κ → ℝ)

/-- A labeled block of external derivatives of the potential. -/
@[expose] noncomputable def blockPotentialJet (W : P → Z → ℝ) (label : J → κ)
    (B : Finset J) : P → Z → ℝ :=
  euclidJet W (B.toList.map label) []

/-- Normalized moment of the given blocks of external derivatives. -/
@[expose] noncomputable def blockMoment (b : ℝ) (W : P → Z → ℝ) (label : J → κ)
    (t : P) (B : Finset (Finset J)) : ℝ :=
  ∫ z, ∏ C ∈ B, blockPotentialJet W label C t z ∂euclidLaw b (W t)

omit [DecidableEq J] in
private theorem blockJet_smooth (hW : EuclidParamTest U W) (label : J → κ)
    (B : Finset J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (blockPotentialJet W label B))
      (U ×ˢ Set.univ) :=
  mixed_smooth hW.1 hW.2.1 _

omit [DecidableEq J] in
/-- Each block jet has every finite moment at an interior point. -/
theorem blockJet_memLp (hb : 0 < b) (hW : EuclidFamily U W γ)
    {t : P} (ht : t ∈ U) (label : J → κ) (B : Finset J) (p : ℝ≥0) :
    MemLp (blockPotentialJet W label B t) (p : ℝ≥0∞) (euclidLaw b (W t)) :=
  (EuclidNormalize.proof d γ b (W t) hb (hW.2.1 t ht)).2.2.2 _
    (EuclidFamilyJets.proof d U W hW.1 t ht _ _) p

omit [DecidableEq J] in
theorem blockMoment_integrable (hb : 0 < b) (hW : EuclidFamily U W γ)
    {t : P} (ht : t ∈ U) (label : J → κ) (B : Finset (Finset J)) :
    Integrable (fun z => ∏ C ∈ B, blockPotentialJet W label C t z)
      (euclidLaw b (W t)) := by
  have hμ := (EuclidNormalize.proof d γ b (W t) hb (hW.2.1 t ht)).2.2.1
  let _ := hμ
  exact memLp_one_iff_integrable.mp
    (Bg.Cumulants.memLp_finsetProd (fun C p => blockJet_memLp hb hW ht label C p) B 1)

private theorem blockJet_insert (hW : EuclidParamTest U W) (label : J → κ)
    {t : P} (ht : t ∈ U) (z : Z) (a : J) (B : Finset J) (ha : a ∉ B) :
    Bg.coordDeriv (label a) (fun u => blockPotentialJet W label B u z) t =
      blockPotentialJet W label (insert a B) t z := by
  have hp : (a :: B.toList).Perm (insert a B).toList :=
    List.perm_of_nodup_nodup_toFinset_eq
      (List.nodup_cons.mpr ⟨by simpa using ha, B.nodup_toList⟩)
      (insert a B).nodup_toList (by simp)
  change Bg.coordDeriv (label a) (fun u => euclidJet W (B.toList.map label) [] u z) t =
    euclidJet W ((insert a B).toList.map label) [] t z
  rw [jet_eq_partial, congrFun (jet_eq_partial W ((insert a B).toList.map label) z) t]
  have h := partial_perm hW.1 (mixed_smooth_param hW z []) (hp.map label) t ht
  simpa only [List.map_cons, euclidParamPartial, euclidMixed] using h

private theorem product_derivative (hW : EuclidParamTest U W) (label : J → κ)
    {t : P} (ht : t ∈ U) (z : Z) (a : J) (B : Finset (Finset J))
    (ha : ∀ C ∈ B, a ∉ C) :
    euclidJet (fun u x => ∏ C ∈ B, blockPotentialJet W label C u x) [label a] [] t z =
      ∑ i ∈ B, ∏ C ∈ B.map (Equiv.swap i (insert a i)).toEmbedding,
        blockPotentialJet W label C t z := by
  change euclidMixed _ [Sum.inl (label a)] t z = _
  rw [mixed_product_single B _ hW.1 (fun C _ => blockJet_smooth hW label C) _ ht z]
  apply sum_congr rfl
  intro i hi
  rw [prod_map]
  apply prod_congr rfl
  intro C hC
  by_cases he : C = i
  · subst C
    simp only [Function.update_self, euclidMixed, Equiv.toEmbedding_apply,
      Equiv.swap_apply_left]
    exact blockJet_insert hW label ht z a i (ha i hi)
  · have he' : C ≠ insert a i := fun h => ha C hC (h ▸ mem_insert_self _ _)
    rw [Function.update_of_ne he, Equiv.toEmbedding_apply, Equiv.swap_apply_of_ne_of_ne he he']

/-- Restrict a smooth function to a coordinate line at an interior point. -/
theorem hasDerivAt_axis {f : P → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {t : P} (ht : t ∈ U) (k : κ) :
    HasDerivAt (fun u : ℝ => f (t + u • Pi.single k 1)) (Bg.coordDeriv k f t) 0 := by
  let v : P := Pi.single k 1
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add t
  have hd := (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  have h := (hd.hasFDerivAt : HasFDerivAt f (fderiv ℝ f t) t).comp_hasDerivAt_of_eq
    0 hline (by simp)
  simpa only [Bg.coordDeriv, v, id_eq, one_smul, Function.comp_def] using h

/-- The derivative of a moment has a covariance term and a sum of derivatives
of the individual potential jets. -/
theorem blockMoment_axis (hb : 0 < b) (hW : EuclidFamily U W γ)
    {t : P} (ht : t ∈ U) (label : J → κ) (a : J) (B : Finset (Finset J))
    (ha : ∀ C ∈ B, a ∉ C) :
    HasDerivAt (fun u : ℝ => blockMoment b W label (t + u • Pi.single (label a) 1) B)
      (-b * (blockMoment b W label t (insert {a} B) -
        blockMoment b W label t {{a}} * blockMoment b W label t B) +
          ∑ i ∈ B, blockMoment b W label t
            (B.map (Equiv.swap i (insert a i)).toEmbedding)) 0 := by
  let F : P → Z → ℝ := fun u x => ∏ C ∈ B, blockPotentialJet W label C u x
  have hF : EuclidParamTest U F := by
    simpa only [F, blockPotentialJet, euclidJet, List.map_nil, List.append_nil] using
      product_paramTest B hW.1 (fun C => (C.toList.map label).map Sum.inl)
  obtain ⟨hs, hd⟩ := EuclidExpectationDerivative.proof d γ b U W F hb hW hF
  have h := hasDerivAt_axis hW.1.1 hs ht (label a)
  have hcov := hd t ht (label a)
  change Bg.coordDeriv (label a) (fun u => blockMoment b W label u B) t = _ at hcov
  change HasDerivAt (fun u : ℝ => blockMoment b W label (t + u • Pi.single (label a) 1) B)
    (Bg.coordDeriv (label a) (fun u => blockMoment b W label u B) t) 0 at h
  rw [hcov] at h
  convert h using 1
  have hnew : {a} ∉ B := fun hmem => ha _ hmem (mem_singleton_self _)
  have he : (∫ z, euclidJet F [label a] [] t z ∂euclidLaw b (W t)) =
      ∑ i ∈ B, blockMoment b W label t (B.map (Equiv.swap i (insert a i)).toEmbedding) := by
    rw [show (fun z => euclidJet F [label a] [] t z) =
      (fun z => ∑ i ∈ B, ∏ C ∈ B.map (Equiv.swap i (insert a i)).toEmbedding,
        blockPotentialJet W label C t z) from funext (fun z => product_derivative hW.1
          label ht z a B ha)]
    rw [integral_finsetSum B (fun i _ => blockMoment_integrable hb hW ht label _)]
    rfl
  rw [he]
  unfold blockMoment euclidCov
  simp [F, prod_insert hnew, blockPotentialJet, toList_singleton]
  ring

end SigmaModel.EuclidCumulants
