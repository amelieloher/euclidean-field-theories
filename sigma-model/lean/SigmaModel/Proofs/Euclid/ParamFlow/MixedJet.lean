module

public import SigmaModel.Proofs.Euclid.ParamFlow.Directional

/-! Mixed coordinate derivatives on the joint parameter and spatial chart,
and their chain rule along a moving point. P2:L2627–2633. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter
open scoped Topology

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}

def mixedDir : κ ⊕ EuclidCoord ι d → (κ → ℝ) × EuclidCoords ι d
  | .inl k => (Pi.single k 1,0)
  | .inr c => (0,Pi.single c 1)

theorem mixed_eq_dirPartial (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    (J : List (κ ⊕ EuclidCoord ι d)) {p : κ → ℝ} (hp : p ∈ U) (z : EuclidCoords ι d) :
    euclidMixed W J p z = dirPartial (Function.uncurry W) (J.map mixedDir) (p,z) := by
  have ho : IsOpen (U ×ˢ (univ : Set (EuclidCoords ι d))) := hU.prod isOpen_univ
  induction J generalizing p z with
  | nil => rfl
  | cons a J ih =>
      let F := dirPartial (Function.uncurry W) (J.map mixedDir)
      have hF := dirPartial_smooth ho hW (J.map mixedDir)
      have hd := (hF.contDiffAt (ho.mem_nhds
        (show (p,z) ∈ U ×ˢ univ from ⟨hp,mem_univ z⟩))).differentiableAt (by simp)
      cases a with
      | inl k =>
          have he : (fun q => euclidMixed W J q z) =ᶠ[𝓝 p] (fun q => F (q,z)) := by
            filter_upwards [hU.mem_nhds hp] with q hq
            exact ih hq z
          have hin : HasFDerivAt (fun q : κ → ℝ => (q,z))
              (ContinuousLinearMap.inl ℝ (κ → ℝ) (EuclidCoords ι d)) p :=
            (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
          have h' : HasFDerivAt (fun q => F (q,z)) _ p := hd.hasFDerivAt.comp p hin
          simp only [euclidMixed,List.map_cons,dirPartial]
          rw [Bg.coordDeriv,he.fderiv_eq,h'.fderiv]
          rfl
      | inr c =>
          have he : euclidMixed W J p =ᶠ[𝓝 z] (fun v => F (p,v)) :=
            Filter.Eventually.of_forall (fun v => ih hp v)
          have hin : HasFDerivAt (fun v : EuclidCoords ι d => (p,v))
              (ContinuousLinearMap.inr ℝ (κ → ℝ) (EuclidCoords ι d)) z :=
            (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
          have h' : HasFDerivAt (fun v => F (p,v)) _ z := hd.hasFDerivAt.comp z hin
          simp only [euclidMixed,List.map_cons,dirPartial]
          rw [Bg.coordDeriv,he.fderiv_eq,h'.fderiv]
          rfl

theorem mixed_smooth (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (euclidMixed W J)) (U ×ˢ univ) := by
  refine (dirPartial_smooth (hU.prod isOpen_univ) hW (J.map mixedDir)).congr ?_
  intro p hp
  exact mixed_eq_dirPartial hU hW J hp.1 p.2

theorem mixed_perm (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    {J J' : List (κ ⊕ EuclidCoord ι d)} (hJ : J.Perm J')
    {p : κ → ℝ} (hp : p ∈ U) (z : EuclidCoords ι d) :
    euclidMixed W J p z = euclidMixed W J' p z := by
  rw [mixed_eq_dirPartial hU hW J hp,mixed_eq_dirPartial hU hW J' hp]
  exact dirPartial_perm (hU.prod isOpen_univ) hW (hJ.map mixedDir)
    (show (p,z) ∈ U ×ˢ univ from ⟨hp,mem_univ z⟩)

theorem jet_smooth (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    (D : List κ) (C : List (EuclidCoord ι d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (euclidJet W D C)) (U ×ˢ univ) :=
  mixed_smooth hU hW _

theorem jet_perm (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    {D D' : List κ} {C C' : List (EuclidCoord ι d)}
    (hD : D.Perm D') (hC : C.Perm C') {p : κ → ℝ} (hp : p ∈ U)
    (z : EuclidCoords ι d) :
    euclidJet W D C p z = euclidJet W D' C' p z :=
  mixed_perm hU hW ((hD.map Sum.inl).append (hC.map Sum.inr)) hp z

theorem jet_coord_space (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    (D : List κ) (C : List (EuclidCoord ι d)) {p : κ → ℝ} (hp : p ∈ U)
    (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
    Bg.coordDeriv c (euclidJet W D C p) z = euclidJet W D (c :: C) p z := by
  change euclidMixed W (Sum.inr c :: D.map Sum.inl ++ C.map Sum.inr) p z = _
  exact mixed_perm hU hW (by
    simpa only [List.map_cons,List.cons_append] using
      (List.perm_middle (a := Sum.inr c) (l₁ := D.map Sum.inl) (l₂ := C.map Sum.inr)).symm) hp z

/-- First derivative of a mixed jet evaluated along a moving point. -/
theorem jet_chain (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (U ×ˢ univ))
    {P : (κ → ℝ) → EuclidCoords ι d} (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U)
    (D : List κ) (C : List (EuclidCoord ι d)) {p : κ → ℝ} (hp : p ∈ U) (k : κ) :
    Bg.coordDeriv k (fun q => euclidJet W D C q (P q)) p =
      euclidJet W (k :: D) C p (P p) +
        ∑ e, euclidJet W D (e :: C) p (P p) * pathPartial P [k] p e := by
  let F := Function.uncurry (euclidJet W D C)
  have hF := jet_smooth hU hW D C
  have hd := (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (show (p,P p) ∈ U ×ˢ univ from ⟨hp,mem_univ (P p)⟩))).differentiableAt (by simp)
  have hdP := (hP.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hdP.hasFDerivAt)
  have h' : HasFDerivAt (fun q => euclidJet W D C q (P q)) _ p := h
  rw [Bg.coordDeriv,h'.fderiv]
  change fderiv ℝ F (p,P p) (Pi.single k 1, pathPartial P [k] p) = _
  rw [show (Pi.single k 1, pathPartial P [k] p) =
      ((Pi.single k 1,0) : (κ → ℝ) × EuclidCoords ι d) +
        ((0,pathPartial P [k] p) : (κ → ℝ) × EuclidCoords ι d) by simp, map_add]
  congr 1
  · have hin : HasFDerivAt (fun q : κ → ℝ => (q,P p))
        (ContinuousLinearMap.inl ℝ (κ → ℝ) (EuclidCoords ι d)) p :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have h1 := hd.hasFDerivAt.comp p hin
    have h1' : HasFDerivAt (fun q => euclidJet W D C q (P p)) _ p := h1
    change _ = Bg.coordDeriv k (fun q => euclidJet W D C q (P p)) p
    rw [Bg.coordDeriv,h1'.fderiv]
    rfl
  · have hin : HasFDerivAt (fun z : EuclidCoords ι d => (p,z))
        (ContinuousLinearMap.inr ℝ (κ → ℝ) (EuclidCoords ι d)) (P p) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h2 := hd.hasFDerivAt.comp (P p) hin
    have h2' : HasFDerivAt (euclidJet W D C p) _ (P p) := h2
    have h3 (e : EuclidCoord ι d) : fderiv ℝ F (p,P p) (0,Pi.single e 1) =
        euclidJet W D (e :: C) p (P p) := by
      rw [← jet_coord_space hU hW D C hp, Bg.coordDeriv,h2'.fderiv]
      rfl
    have hv : (0,pathPartial P [k] p) = ∑ e, pathPartial P [k] p e •
        ((0,Pi.single e 1) : (κ → ℝ) × EuclidCoords ι d) := by
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    rw [hv,map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_smul,h3,smul_eq_mul,mul_comm]

end

end SigmaModel.EuclidParamFlowTools
