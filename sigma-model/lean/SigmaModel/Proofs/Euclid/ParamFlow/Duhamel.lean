module

public import SigmaModel.Proofs.Euclid.ParamFlow.ParamDifferentiation
public import SigmaModel.Proofs.Euclid.ParamFlow.ForceSplit
public import SigmaModel.Proofs.Euclid.ParamFlow.MatrixDuhamel

/-! EuclidParamDuhamel, P2:L2627–2633. Variation of constants for each
differentiated finite-time path, with the initial condition held fixed. -/

public section

namespace SigmaModel

open Set Filter Function Finset MeasureTheory EuclidParamFlowTools
open scoped Topology NNReal

noncomputable section

namespace EuclidParamFlowTools

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d m : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {γ : ℝ}

omit [Fintype κ] [DecidableEq κ] in
private theorem hess_continuous {p : κ → ℝ} (hW : ContDiff ℝ (⊤ : ℕ∞) (W p))
    (c e : EuclidCoord ι d) :
    Continuous (fun z => euclidHess (W p) z c e) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (Bg.coordDeriv c (W p)) :=
    (hW.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact ((h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (g := fun _ => Pi.single e 1) contDiff_const).continuous

private theorem force_vector_component (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    {P : (κ → ℝ) → EuclidCoords ι d} (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U)
    (label : Fin m → κ) (J : Finset (Fin m)) (hJ : J.Nonempty)
    {p : κ → ℝ} (hp : p ∈ U) (e : EuclidCoord ι d) :
    pathPartial (fun q => euclidGrad (W q) (P q)) (J.toList.map label) p e =
      euclidResponseSource W P label J p e +
        ∑ i, euclidHess (W p) (P p) e i * pathPartial P (J.toList.map label) p i := by
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => euclidGrad (W q) (P q)) U :=
    (grad_smooth hU hW).comp (contDiffOn_id.prodMk hP)
      (fun q hq => show (q,P q) ∈ U ×ˢ univ from ⟨hq,mem_univ _⟩)
  have hh := pathPartial_clm hU hg
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) e)
    (J.toList.map label) hp
  change pathPartial (fun q => euclidGrad (W q) (P q) e) (J.toList.map label) p =
    pathPartial (fun q => euclidGrad (W q) (P q)) (J.toList.map label) p e at hh
  rw [← hh]
  exact force_chain_split hU hW hP label J hJ hp e

private theorem path_duhamel (hW : EuclidFamily U W γ) {p : κ → ℝ} (hp : p ∈ U)
    (w : ℝ → EuclidCoords ι d) (hw : Continuous w)
    (X : (κ → ℝ) → ℝ → EuclidCoords ι d)
    (hX : ∀ q ∈ U, Continuous (X q) ∧ ∀ t, 0 ≤ t →
      X q t = w t - ∫ s in 0..t, euclidGrad (W q) (X q s))
    (hXs : ∀ t, 0 ≤ t → ContDiffOn ℝ (⊤ : ℕ∞) (fun q => X q t) U)
    (G : ℝ → ℝ → Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (hG0 : ∀ s, G s s = 1)
    (hG : ∀ s t c e, HasDerivAt (fun r => G r s c e)
      (-(∑ i, euclidHess (W p) (X p t) c i * G t s i e)) t)
    (label : Fin m → κ) (J : Finset (Fin m)) (hJ : J.Nonempty)
    (t : ℝ) (ht : 0 ≤ t) (c : EuclidCoord ι d) :
    let f := fun s => ∑ e, G t s c e * euclidResponseSource W (fun q => X q s) label J p e
    IntervalIntegrable f volume 0 t ∧
      euclidParamPartial (fun q => X q t c) (J.toList.map label) p = -(∫ s in 0..t, f s) := by
  let L := J.toList.map label
  have hL : L ≠ [] := by
    simp [L, hJ.ne_empty]
  obtain ⟨u,v,huv,he⟩ := differentiated_path hW hp ht w hw X hX L hL
  let u' : ℝ → EuclidCoords ι d := fun s => u (projIcc 0 t ht s)
  let v' : ℝ → EuclidCoords ι d := fun s => v (projIcc 0 t ht s)
  let A : ℝ → Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ :=
    fun s c i => -euclidHess (W p) (X p s) c i
  let f' : ℝ → EuclidCoords ι d := fun s =>
    -v' s - fun c => ∑ i, A s c i * u' s i
  have hu' : Continuous u' := u.continuous.comp continuous_projIcc
  have hv' : Continuous v' := v.continuous.comp continuous_projIcc
  have hA (c i : EuclidCoord ι d) : Continuous (fun s => A s c i) :=
    ((hess_continuous (hW.2.1 p hp).2.1.1 c i).comp (hX p hp).1).neg
  obtain ⟨K,hK⟩ := (hW.2.1 p hp).2.2.2
  let K' : ℝ≥0 := ⟨max 0 K,le_max_left _ _⟩
  have hAb (s : ℝ) (c i : EuclidCoord ι d) : |A s c i| ≤ (K' : ℝ) := by
    change |-euclidHess (W p) (X p s) c i| ≤ _
    rw [abs_neg]
    exact (hK _ _ _).trans (le_max_right _ _)
  have hf' : Continuous f' := by
    apply hv'.neg.sub
    apply continuous_pi
    intro c
    exact continuous_finsetSum _ (fun i _ => (hA c i).mul ((continuous_apply i).comp hu'))
  have he' (r : ℝ) (hr : r ∈ Icc 0 t) :
      u' r = ∫ s in 0..r, (fun c => ∑ i, A s c i * u' s i) + f' s := by
    change u (projIcc 0 t ht r) = _
    rw [he,ContinuousMap.neg_apply,pathIntegral_apply,projIcc_of_mem ht hr,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    change -v' s = _ + (-v' s - _)
    abel
  have hd := matrix_duhamel hA hAb hG0 (fun s r c i => by
    simpa only [A,neg_mul,Finset.sum_neg_distrib] using hG s r c i)
    hf' hu' t ht he' c
  have hsource (s : ℝ) (hs : s ∈ Icc 0 t) (i : EuclidCoord ι d) :
      f' s i = -euclidResponseSource W (fun q => X q s) label J p i := by
    have huvs := huv ⟨s,hs⟩
    have hfc := force_vector_component hW.1.1 hW.1.2.1 (hXs s hs.1) label J hJ hp i
    change -v (projIcc 0 t ht s) i - ∑ j, A s i j * u (projIcc 0 t ht s) j = _
    rw [projIcc_of_mem ht hs,huvs.1,huvs.2,hfc]
    simp only [A,neg_mul,Finset.sum_neg_distrib]
    abel
  dsimp only
  have heq : EqOn (fun s => ∑ i, G t s c i * f' s i)
      (fun s => -(∑ i, G t s c i * euclidResponseSource W (fun q => X q s) label J p i))
      (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    intro s hs
    simp only [hsource s hs,mul_neg,Finset.sum_neg_distrib]
  have hi := hd.1.neg
  refine ⟨hi.congr_uIoo ?_,?_⟩
  · intro s hs
    have h := heq (uIoo_subset_uIcc_self hs)
    exact (congrArg Neg.neg h).trans (neg_neg _)
  · have huv' := (huv ⟨t,ht,le_rfl⟩).1
    have hpartial := pathPartial_clm hW.1.1 (hXs t ht)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) c) L hp
    rw [pathPartial_real] at hpartial
    change euclidParamPartial (fun q => X q t c) L p =
      pathPartial (fun q => X q t) L p c at hpartial
    change euclidParamPartial (fun q => X q t c) L p = _
    rw [hpartial,← huv']
    have heq' : u' t = u ⟨t,ht,le_rfl⟩ := by
      change u (projIcc 0 t ht t) = _
      rw [projIcc_of_mem ht ⟨ht,le_rfl⟩]
    rw [← heq',hd.2,intervalIntegral.integral_congr heq,intervalIntegral.integral_neg]

end EuclidParamFlowTools

theorem EuclidParamDuhamel.proof : EuclidParamDuhamel.Stmt := by
  intro ι κ _ _ _ _ d γ b U W N X _ hN hW hX
  let _ := N.space
  intro p hp G hG m label J hJ ξ z t c ht
  exact path_duhamel hW hp (fun s => z + N.path ξ s)
    (continuous_const.add (hN.2.2.1 ξ).1) (fun q s => X q ξ z s)
    (fun q hq => (hX.2.1 q hq).2 ξ z) (fun s hs => hX.2.2 ξ z s hs)
    (G (ξ,z)) (hG.2.1 (ξ,z)) (hG.2.2 (ξ,z)) label J hJ t ht c

end

end SigmaModel
