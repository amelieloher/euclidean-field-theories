module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Paths
public import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude

/-! Length and load of the fine polynomial graph (L1642–L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums ObsLoads

private theorem path_card (o d : Site 0 0) :
    (pathBonds o d).card ≤ 2 * stepNorm (toLattice d) := by
  have h (a : ℤ) : (Finset.Ico (min 0 a) (max 0 a)).card = a.natAbs := by
    rw [Int.card_Ico]
    omega
  unfold pathBonds
  refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
    Finset.card_image_le) |>.trans ?_
  rw [Finset.card_product, Finset.card_product, h, h]
  have h₁ : ({0, coordInt d.1} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h₂ : ({0, coordInt d.2} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  change _ ≤ 2 * ((coordInt d.1).natAbs + (coordInt d.2).natAbs)
  calc
    _ ≤ (coordInt d.1).natAbs * 2 + 2 * (coordInt d.2).natAbs := by gcongr
    _ = _ := by ring

private theorem norm_sqMap (g : Bool × Bool × Bool) (v : Site 0 0) :
    stepNorm (toLattice (sqMap g v)) = stepNorm (toLattice v) := by
  have hn (x : ZMod 0) : Int.natAbs (-x) = Int.natAbs x :=
    Int.natAbs_neg (x : ℤ)
  obtain ⟨a,b,c⟩ := g
  cases a <;> cases b <;> cases c <;>
    simp [sqMap, stepNorm, toLattice, coordInt, hn, Nat.add_comm]

theorem graph_card {h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) :
    (polyGraphOn sym r o).card ≤ 16 * polyRadius r := by
  have hsym : sym.card ≤ 8 := by
    simpa using Finset.card_le_univ sym
  have hb (g : Bool × Bool × Bool) :
      (Finset.univ.biUnion fun i : Fin h =>
        pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2)).card ≤
        2 * ∑ i, (stepNorm (toLattice (r i).1) + stepNorm (toLattice (r i).2)) := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := path_card o (sqMap g (r i).1)
    have h₂ := path_card o (sqMap g (r i).2)
    rw [norm_sqMap] at h₁ h₂
    exact (Finset.card_union_le _ _).trans (by omega)
  have hu (i : Fin 2) :
      (pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i)).card ≤ 4 := by
    have h₁ := path_card o (step 0 0 i)
    have h₂ := path_card o (-step 0 0 i)
    have hs : stepNorm (toLattice (step 0 0 i)) = 1 ∧
        stepNorm (toLattice (-step 0 0 i)) = 1 := by fin_cases i <;> decide
    exact (Finset.card_union_le _ _).trans (by omega)
  have hfirst := Finset.card_biUnion_le_card_mul sym _ _ (fun g _ => hb g)
  have hlast := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 2))
    _ 4 (fun i _ => hu i)
  simp only [Finset.card_univ, Fintype.card_fin] at hlast
  unfold polyGraphOn polyRadius
  refine (Finset.card_union_le _ _).trans (add_le_add hfirst hlast) |>.trans ?_
  have hm := Nat.mul_le_mul_right
    (2 * ∑ i, (stepNorm (toLattice (r i).1) + stepNorm (toLattice (r i).2))) hsym
  omega

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem poly_sites_eq {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    X.T.sites (X.polyEdges r x) =
      (bondSites (polyGraphOn X.sym r (toPlane (X.T.lift x)))).image
        (fun z => X.T.proj (toLattice z)) := by
  simp only [Periods.sites, StepOn.polyEdges, bondSites, Finset.image_union,
    Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro e _
  exact (planeTip_proj X.T e).symm

theorem anchor_mem {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    x ∈ X.T.sites (X.polyEdges r x) := by
  have he : (x, (0 : Fin 2)) ∈ X.polyEdges r x := by
    let o := toPlane (X.T.lift x)
    refine Finset.mem_image.mpr ⟨(o,0), ?_, ?_⟩
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨0,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      refine Finset.mem_image.mpr ⟨((0,0) : ℤ × ℤ), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, by simp⟩
        change min (0 : ℤ) 1 ≤ 0 ∧ 0 < max 0 1
        decide
      · change (o + (0 : Site 0 0), (0 : Fin 2)) = (o,0)
        rw [add_zero]
    · simp [o, Periods.projEdge, toLattice_toPlane, X.T.proj_lift]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)

theorem poly_sites_card {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    (X.T.sites (X.polyEdges r x)).card ≤ 32 * polyRadius r := by
  unfold Periods.sites
  have hb : (X.polyEdges r x).card ≤ 16 * polyRadius r :=
    Finset.card_image_le.trans (graph_card X.sym r _)
  exact (Finset.card_union_le _ _).trans (by
    have ha := Finset.card_image_le (s := X.polyEdges r x) (f := Prod.fst)
    have ht := Finset.card_image_le (s := X.polyEdges r x) (f := X.T.tip)
    omega)

theorem poly_sites_conn {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (x : G) :
    X.T.Connected (X.T.sites (X.polyEdges r x)) := by
  let Q := X.T.sites (X.polyEdges r x)
  let R : G → G → Prop := fun a b => a ∈ Q ∧ b ∈ Q ∧ X.T.Adj a b
  let f := fun z : Site 0 0 => X.T.proj (toLattice z)
  let : Std.Symm R := ⟨fun a b h => ⟨h.2.1,h.1, by
    obtain ⟨i,hi⟩ := h.2.2
    exact ⟨i,hi.symm⟩⟩⟩
  have hr : ∀ z ∈ Q, Relation.ReflTransGen R x z := by
    intro z hz
    change z ∈ X.T.sites (X.polyEdges r x) at hz
    rw [poly_sites_eq] at hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have he (e : Bond 0) (he : e ∈ polyGraphOn X.sym r (toPlane (X.T.lift x))) :
        R (f e.1) (f e.tip) := by
      have he' : X.T.projEdge (toLattice e.1,e.2) ∈ X.polyEdges r x :=
        Finset.mem_image.mpr ⟨e,he,rfl⟩
      refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he'),
        ?_, ⟨e.2, Or.inl (planeTip_proj X.T e)⟩⟩
      have ht := Finset.mem_union_right (Finset.image Prod.fst (X.polyEdges r x))
        (Finset.mem_image_of_mem X.T.tip he')
      change f e.tip ∈ X.T.sites (X.polyEdges r x)
      rw [show f e.tip = X.T.tip (X.T.projEdge (toLattice e.1,e.2)) from
        planeTip_proj X.T e]
      exact ht
    simpa [f, toLattice_toPlane, X.T.proj_lift] using
      graph_reach f (toPlane (X.T.lift x)) X.sym r he v hv
  intro a ha b hb
  have h := (symm (hr a ha)).trans (hr b hb)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ h

end SigmaModel.ExpPolynomialTerms

