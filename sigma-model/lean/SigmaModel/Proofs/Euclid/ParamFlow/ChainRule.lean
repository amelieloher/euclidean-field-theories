module

public import SigmaModel.Proofs.Euclid.ParamFlow.MixedJet
public import SigmaModel.Proofs.Euclid.ParamFlow.ContractionDerivative
public import SigmaModel.Proofs.Euclid.ParamFlow.PartitionInsert

/-! Labelled Faà di Bruno formula for the potential force along a moving point.
P2:L2627–2633. -/

@[expose] public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter Finset Function
open scoped Topology

noncomputable section

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq α] {d : ℕ} {U : Set (κ → ℝ)}
  {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {P : (κ → ℝ) → EuclidCoords ι d}

def responseWeight (P : (κ → ℝ) → EuclidCoords ι d) (label : α → κ)
    (B : Finset α) (i : EuclidCoord ι d) (p : κ → ℝ) : ℝ :=
  pathPartial P (B.toList.map label) p i

def forceTerm (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (P : (κ → ℝ) → EuclidCoords ι d) (label : α → κ) (e : EuclidCoord ι d)
    (D : Finset α) (Q : Finset (Finset α)) (p : κ → ℝ) : ℝ :=
  blockContract Q (fun l => euclidJet W (D.toList.map label) (e :: l) p (P p))
    (fun B i => responseWeight P label B i p)

omit [DecidableEq ι] [DecidableEq α] in
theorem responseWeight_smooth (hU : IsOpen U) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U)
    (label : α → κ) (B : Finset α) (i : EuclidCoord ι d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (responseWeight P label B i) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) i).contDiff
    |>.comp_contDiffOn (pathPartial_smooth hU hP (B.toList.map label))

omit [DecidableEq ι] in
theorem responseWeight_insert (hU : IsOpen U) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U)
    (label : α → κ) {B : Finset α} {a : α} (ha : a ∉ B)
    (i : EuclidCoord ι d) {p : κ → ℝ} (hp : p ∈ U) :
    Bg.coordDeriv (label a) (responseWeight P label B i) p =
      responseWeight P label (insert a B) i p := by
  have he := pathPartial_clm hU (pathPartial_smooth hU hP (B.toList.map label))
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) i) [label a] hp
  change Bg.coordDeriv (label a) (responseWeight P label B i) p =
    pathPartial P ((insert a B).toList.map label) p i
  rw [← pathPartial_perm hU hP ((toList_insert ha).map label).symm hp]
  exact he

theorem forceTerm_smooth (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : α → κ) (e : EuclidCoord ι d)
    (D : Finset α) (Q : Finset (Finset α)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (forceTerm W P label e D Q) U := by
  apply blockContract_smooth
  · intro l
    exact (jet_smooth hU hW _ _).comp (contDiffOn_id.prodMk hP)
      (fun p hp => ⟨hp,mem_univ _⟩)
  · exact responseWeight_smooth hU hP label

private theorem forceTerm_outer (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : α → κ) (e : EuclidCoord ι d)
    {D : Finset α} {Q : Finset (Finset α)} {a : α} (haD : a ∉ D)
    (haQ : ∀ B ∈ Q, a ∉ B) {p : κ → ℝ} (hp : p ∈ U) :
    blockContract Q (fun l => Bg.coordDeriv (label a)
      (fun q => euclidJet W (D.toList.map label) (e :: l) q (P q)) p)
      (fun B i => responseWeight P label B i p) =
      forceTerm W P label e (insert a D) Q p + forceTerm W P label e D (insert {a} Q) p := by
  let g : List (EuclidCoord ι d) → ℝ :=
    fun l => euclidJet W (D.toList.map label) (e :: l) p (P p)
  have hg : ∀ l l', l.Perm l' → g l = g l' := fun l l' h =>
    jet_perm hU hW (List.Perm.refl _) (h.cons e) hp _
  have hsingle : ({a} : Finset α) ∉ Q := fun h => haQ _ h (mem_singleton_self _)
  unfold forceTerm
  rw [blockContract_insert hsingle g hg]
  have hc (l : List (EuclidCoord ι d)) :
      Bg.coordDeriv (label a) (fun q => euclidJet W (D.toList.map label) (e :: l) q (P q)) p =
        euclidJet W ((insert a D).toList.map label) (e :: l) p (P p) +
          ∑ i, g (i :: l) * responseWeight P label {a} i p := by
    rw [jet_chain hU hW hP _ _ hp]
    congr 1
    · exact jet_perm hU hW ((toList_insert haD).map label).symm (List.Perm.refl _) hp _
    · apply sum_congr rfl
      intro i _
      rw [show euclidJet W (D.toList.map label) (i :: e :: l) p (P p) = g (i :: l) from
        jet_perm hU hW (List.Perm.refl _) (List.Perm.swap e i l) hp _]
      simp [responseWeight]
  simp_rw [hc,blockContract_add,blockContract_sum,blockContract_mul]

private theorem forceTerm_inner (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : α → κ) (e : EuclidCoord ι d)
    (D : Finset α) {Q : Finset (Finset α)} {a : α}
    (haQ : ∀ B ∈ Q, a ∉ B) {p : κ → ℝ} (hp : p ∈ U) :
    (∑ B ∈ Q, blockContract Q (fun l => euclidJet W (D.toList.map label) (e :: l) p (P p))
      (fun J i => if J = B then Bg.coordDeriv (label a) (responseWeight P label J i) p
        else responseWeight P label J i p)) =
      ∑ B ∈ Q, forceTerm W P label e D (insert (insert a B) (Q.erase B)) p := by
  apply sum_congr rfl
  intro B hB
  unfold forceTerm
  apply blockContract_replace hB
  · intro h
    exact haQ _ (mem_of_mem_erase h) (mem_insert_self _ _)
  · intro l l' hl
    exact jet_perm hU hW (List.Perm.refl _) (hl.cons e) hp _
  · intro J hJ i
    simp [ne_of_mem_erase hJ]
  · intro i
    simpa using responseWeight_insert hU hP label (haQ B hB) i hp

theorem forceTerm_deriv (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : α → κ) (e : EuclidCoord ι d)
    {D : Finset α} {Q : Finset (Finset α)} {a : α} (haD : a ∉ D)
    (haQ : ∀ B ∈ Q, a ∉ B) {p : κ → ℝ} (hp : p ∈ U) :
    Bg.coordDeriv (label a) (forceTerm W P label e D Q) p =
      forceTerm W P label e (insert a D) Q p +
        forceTerm W P label e D (insert {a} Q) p +
        ∑ B ∈ Q, forceTerm W P label e D (insert (insert a B) (Q.erase B)) p := by
  unfold forceTerm at *
  rw [coordDeriv_blockContract]
  · rw [forceTerm_outer hU hW hP label e haD haQ hp,
      forceTerm_inner hU hW hP label e D haQ hp]
    rfl
  · intro l
    have hh := (jet_smooth hU hW (D.toList.map label) (e :: l)).comp
      (contDiffOn_id.prodMk hP) (fun q hq => ⟨hq,mem_univ _⟩)
    exact (hh.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  · intro b i
    exact ((responseWeight_smooth hU hP label b i).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)

/-- Coordinate chain rule indexed by a finite set of occurrence labels. -/
theorem force_chain (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : α → κ) (e : EuclidCoord ι d)
    (J : Finset α) {p : κ → ℝ} (hp : p ∈ U) :
    pathPartial (fun q => euclidGrad (W q) (P q) e) (J.toList.map label) p =
      partialPartitionSum J (fun D Q => forceTerm W P label e D Q p) := by
  classical
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => euclidGrad (W q) (P q) e) U :=
    (jet_smooth hU hW [] [e]).comp (contDiffOn_id.prodMk hP)
      (fun q hq => ⟨hq,mem_univ _⟩)
  induction J using Finset.induction_on generalizing p with
  | empty =>
      simp only [toList_empty,List.map_nil,pathPartial,partialPartitionSum,Finset.powerset_empty,
        sum_singleton]
      let Q0 : Finpartition ((∅ : Finset α) \ ∅) := by
        rw [Finset.sdiff_empty]
        exact Finpartition.empty _
      have he (Q : Finpartition ((∅ : Finset α) \ ∅)) : Q.parts = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        apply Q.ne_empty hB
        exact Finset.eq_empty_of_forall_notMem (fun x hx => by
          have h := Q.le hB hx
          simp at h)
      rw [Fintype.sum_eq_single Q0]
      · rw [he Q0]
        simp [forceTerm,euclidGrad,euclidJet,euclidMixed]
      · intro Q hQ
        exact (hQ (Finpartition.ext ((he Q).trans (he Q0).symm))).elim
  | @insert a J ha ih =>
      rw [pathPartial_perm hU hs ((toList_insert ha).map label) hp,
        partialPartitionSum_insert ha]
      simp only [List.map_cons,pathPartial]
      have he : pathPartial (fun q => euclidGrad (W q) (P q) e) (J.toList.map label) =ᶠ[𝓝 p]
          (fun q => partialPartitionSum J (fun D Q => forceTerm W P label e D Q q)) := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih hq
      rw [he.fderiv_eq]
      change Bg.coordDeriv (label a) (fun q =>
        partialPartitionSum J (fun D Q => forceTerm W P label e D Q q)) p = _
      unfold partialPartitionSum
      have hdiff (D : Finset α) (Q : Finset (Finset α)) :
          DifferentiableAt ℝ (forceTerm W P label e D Q) p :=
        ((forceTerm_smooth hU hW hP label e D Q).contDiffAt
          (hU.mem_nhds hp)).differentiableAt (by simp)
      have hsum (D : Finset α) :
          DifferentiableAt ℝ (fun q => ∑ Q : Finpartition (J \ D),
            forceTerm W P label e D Q.parts q) p :=
        DifferentiableAt.fun_sum (fun Q _ => hdiff D Q.parts)
      rw [coordDeriv_sum _ _ (fun D _ => hsum D)]
      apply sum_congr rfl
      intro D hD
      rw [coordDeriv_sum _ _ (fun Q _ => hdiff D Q.parts)]
      apply sum_congr rfl
      intro Q _
      exact forceTerm_deriv hU hW hP label e (fun h => ha (mem_powerset.mp hD h))
        (fun B hB h => ha (mem_sdiff.mp (Q.le hB h)).1) hp

end

end SigmaModel.EuclidParamFlowTools
