module

public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Input readout of the matrix and inherited terms in SelectionIntegralBase, L1487 and L1501. -/

public section

namespace SigmaModel.IntegralBase

open Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G') (q' : Config G n)

theorem sites_iff_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')
    (x : G) : x ∈ X.sites P ↔ X.T.blockOf X.g X.T' x ∈ P := by
  refine ⟨sites_block X.g X.T X.T' hg hc, fun hx => ?_⟩
  let z := X.T.lift x
  let Y := X.T.blockOf X.g X.T' x
  let k := z - X.g.mat *ᵥ X.g.index z
  have hk : k ∈ X.g.block := ObsEnergy.offset_mem hg z
  have hp : X.T'.proj (X.T'.lift Y - X.g.index z) = 0 := by
    simp [Y, z, Periods.blockOf, X.T'.proj_lift, map_sub]
  have hp' := (hc _).mpr ⟨_, hp, rfl⟩
  have he : X.T.siteOf X.g X.T' Y k = x := by
    unfold Periods.siteOf
    rw [show X.g.mat *ᵥ X.T'.lift Y + k =
      z + X.g.mat *ᵥ (X.T'.lift Y - X.g.index z) by
        rw [Matrix.mulVec_sub]; dsimp [k]; abel]
    rw [map_add, hp', add_zero]
    exact X.T.proj_lift x
  exact Finset.mem_biUnion.mpr ⟨Y, hx, Finset.mem_image.mpr ⟨k, hk, he⟩⟩

theorem region_fixed_or_free (B : Finset G') (m : Finset (Mark G G')) {x : G}
    (hx : x ∈ X.sites B) : x ∈ X.fixed B m ∨ x ∈ X.free B m := by
  by_cases h : X.Near m 3 (X.T.sitePlace x)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩)

theorem affine_q_congr (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (ρ : RowOf G ⊕ G') :
    X.affine {s with q := q'} ρ = X.affine s ρ := by
  unfold StepOn.affine
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simp [StepOn.turnSq, StepOn.coord, h x hx]

theorem mu_q_congr (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (x : G) :
    X.mu {s with q := q'} x = X.mu s x := by
  unfold StepOn.mu
  split <;> rename_i hx
  · congr 2
    funext ρ
    exact affine_q_congr X s q' h ρ
  · rfl

theorem resid_q_congr (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (ρ : RowOf G ⊕ G') :
    X.resid {s with q := q'} ρ = X.resid s ρ := by
  change (∑ x ∈ X.free s.B s.m, X.rowK ρ x • X.mu {s with q := q'} x) +
      X.affine {s with q := q'} ρ = (∑ x ∈ X.free s.B s.m, X.rowK ρ x • X.mu s x) + X.affine s ρ
  simp only [affine_q_congr X s q' h, mu_q_congr X s q' h]

private theorem coord_q_congr {x : G} (h : q' x = s.q x) :
    X.coord s.V q' x = X.coord s.V s.q x := by simp [StepOn.coord, h]

private theorem matAt_q_congr (R : Finset G') (j : ℕ) (x : X.freeIn s R)
    (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (hR : ∀ y ∈ X.freeIn s R, q' y = s.q y) :
    X.matAt {s with q := q'} R j x = X.matAt s R j x := by
  have hm : (fun y : X.freeIn s R => X.mu {s with q := q'} y) =
      fun y : X.freeIn s R => X.mu s y := funext fun y => mu_q_congr X s q' h y
  have hq : (fun y : X.freeIn s R => X.coord s.V q' y) =
      fun y : X.freeIn s R => X.coord s.V s.q y :=
    funext fun y => coord_q_congr X s q' (hR y y.property)
  let N := chordMat (X.walkA s R) (X.walkT s R)
  let t := fun z : X.freeIn s R → Amb n =>
    tangentTerm X.b (X.walkA s R) (X.walkC s R) N (X.walkT s R) z j x
  change traceTerm (X.walkC s R) N j x + (t (fun y => X.coord s.V q' y) -
    t (fun y => X.mu {s with q := q'} y)) =
    traceTerm (X.walkC s R) N j x + (t (fun y => X.coord s.V s.q y) - t (fun y => X.mu s y))
  rw [hm, hq]

private theorem resAt_q_congr (R : Finset G') (x : X.freeIn s R)
    (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (hR : ∀ y ∈ X.freeIn s R, q' y = s.q y) :
    X.resAt {s with q := q'} R x = X.resAt s R x := by
  have hm : (fun y : X.freeIn s R => X.mu {s with q := q'} y) =
      fun y : X.freeIn s R => X.mu s y := funext fun y => mu_q_congr X s q' h y
  have hq : (fun y : X.freeIn s R => X.coord s.V q' y) =
      fun y : X.freeIn s R => X.coord s.V s.q y :=
    funext fun y => coord_q_congr X s q' (hR y y.property)
  let E := X.free s.B s.m
  let C := fun v => windowCov X.prec X.T.dist E X.range v
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  let H := X.walkH s R
  let A := X.walkA s R
  let N := chordMat H (X.walkT s R)
  let N' := chordMat A (X.walkT s R)
  let t := fun z : X.freeIn s R → Amb n =>
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) +
      ∑' j, (tangentTerm X.b H (X.walkC s R) N (X.walkT s R) z j x -
        tangentTerm X.b A (X.walkC s R) N' (X.walkT s R) z j x)
  let c := ((n : ℝ) - 1) / 2 *
      ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag (X.freeIn s R) kerOne (U 0) (j + 1) x) +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          walkDiag (X.freeIn s R) (C v) (fun x y => -U v x y) (j + 1) x) +
    ∑' j, (traceTerm (X.walkC s R) N j x - traceTerm (X.walkC s R) N' j x)
  change c + (t (fun y => X.coord s.V q' y) - t (fun y => X.mu {s with q := q'} y)) =
    c + (t (fun y => X.coord s.V s.q y) - t (fun y => X.mu s y))
  rw [hm, hq]

private theorem walkSum_congr (o : G') (P : Finset G')
    (f g : (R : Finset G') → X.freeIn s R → ℝ)
    (h : ∀ R ⊆ P, ∀ x, f R x = g R x) :
    X.walkSum s f o P = X.walkSum s g o P := by
  unfold StepOn.walkSum
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [h R (Finset.mem_powerset.mp hR) x]

private theorem sites_mono {R P : Finset G'} (h : R ⊆ P) : X.sites R ⊆ X.sites P := by
  intro y hy
  obtain ⟨Y, hY, hY'⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨Y, h hY, hY'⟩

theorem matExp_q_congr (j : Fin 3) (o : G') (P : Finset G')
    (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (hP : ∀ x ∈ X.sites P, q' x = s.q x) :
    X.matExp {s with q := q'} j o P = X.matExp s j o P := by
  change X.walkSum s (fun R x => if j = 2 then ∑' l, X.matAt {s with q := q'} R (l+2) x
    else X.matAt {s with q := q'} R j x) o P = _
  apply walkSum_congr
  intro R hR x
  have hh (y : G) (hy : y ∈ X.freeIn s R) : q' y = s.q y :=
    hP y (sites_mono X hR (Finset.mem_inter.mp hy).2)
  split
  · exact tsum_congr fun _ => matAt_q_congr X s q' R _ x h hh
  · exact matAt_q_congr X s q' R _ x h hh

theorem resExp_q_congr (o : G') (P : Finset G')
    (h : ∀ x ∈ X.fixed s.B s.m, q' x = s.q x) (hP : ∀ x ∈ X.sites P, q' x = s.q x) :
    X.resExp {s with q := q'} o P = X.resExp s o P := by
  change X.walkSum s (fun R x => X.resAt {s with q := q'} R x) o P = _
  apply walkSum_congr
  intro R hR x
  exact resAt_q_congr X s q' R x h fun y hy =>
    hP y (sites_mono X hR (Finset.mem_inter.mp hy).2)

private theorem diff_q_congr (E : Finset (EdgeOf G))
    (h : ∀ x ∈ X.T.sites E, q' x = s.q x) (e : EdgeOf G) (he : e ∈ E) :
    X.T.diff q' e = X.T.diff s.q e := by
  have h1 : e.1 ∈ X.T.sites E := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  have h2 : X.T.tip e ∈ X.T.sites E := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨e, he, rfl⟩)
  simp [Periods.diff, h _ h1, h _ h2]

theorem graphMask_q_congr (E : Finset (EdgeOf G))
    (h : ∀ x ∈ X.T.sites E, q' x = s.q x) :
    X.graphMask {s with q := q'} E = X.graphMask s E := by
  classical
  unfold StepOn.graphMask
  dsimp only
  split
  · exact Finset.prod_congr rfl fun e he => by rw [diff_q_congr X s q' E h e he]
  · have heq : X.T.Short X.u E q' ↔ X.T.Short X.u E s.q := by
      unfold Periods.Short
      exact ⟨fun H e he => diff_q_congr X s q' E h e he ▸ H e he,
        fun H e he => (diff_q_congr X s q' E h e he).symm ▸ H e he⟩
    rw [heq]

private theorem edge_sites_subset (P : Finset G') {E : Finset (EdgeOf G)}
    (hE : E ⊆ X.edges P) : X.T.sites E ⊆ X.sites P := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have h := hE he
    simpa [StepOn.edges, Periods.bondsIn] using (Finset.mem_filter.mp h).1
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hE he)).2

theorem smoothExp_q_congr (o : G') (P : Finset G') {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hP : ∀ x ∈ X.sites P, q' x = s.q x) :
    X.smoothExp {s with q := q'} o P = X.smoothExp s o P := by
  classical
  dsimp only [StepOn.smoothExp]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro Q hQ
  apply Finset.sum_congr rfl
  intro E hE
  have hread := edge_sites_subset X P (Finset.mem_powerset.mp hE)
  rw [graphMask_q_congr X s q' E fun y hy => hP y (hread hy)]
  rw [hF.isLocal x Q E (x := q') (y := s.q) (fun y hy => hP y (hread hy))]

private theorem poly_sites_project (o : G) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) (x : Site 0 0)
    (hx : x ∈ bondSites (polyGraphOn X.sym r (toPlane (X.T.lift o)))) :
    X.T.proj (toLattice x) ∈ X.T.sites (X.polyEdges r o) := by
  classical
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨X.T.projEdge (toLattice e.1, e.2), Finset.mem_image.mpr ⟨e, he, rfl⟩, rfl⟩)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨X.T.projEdge (toLattice e.1, e.2), Finset.mem_image.mpr ⟨e, he, rfl⟩,
        (LocSiteSums.planeTip_proj X.T e).symm⟩)

theorem polyExp_q_congr (j : ℕ) (o : G') (P : Finset G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    (hP : ∀ x ∈ X.sites P, q' x = s.q x) :
    X.polyExp {s with q := q'} j o P = X.polyExp s j o P := by
  classical
  dsimp only [StepOn.polyExp]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun z : ℝ => X.b ^ ((a.2 : ℤ) - a.1) * z)
  apply Finset.sum_congr rfl
  intro x hx
  apply tsum_congr
  intro r
  split
  · rename_i hblocks
    have hread (y : G) (hy : y ∈ X.T.sites (X.polyEdges r x)) : y ∈ X.sites P := by
      rw [sites_iff_block X hg hc]
      rw [← hblocks]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hq : ∀ y ∈ X.T.sites (X.polyEdges r x), q' y = s.q y :=
      fun y hy => hP y (hread y hy)
    rw [graphMask_q_congr X s q' _ hq]
    have hpos : 1 ≤ a.2 := by
      have ha' := (Finset.mem_filter.mp ha).1
      simp [polyOrders] at ha'
      aesop
    have hh := (PolyTerms.proof n a.2 X.sym r (toPlane (X.T.lift x)) hpos hsym).1
    rw [hh (x := X.T.extend q') (y := X.T.extend s.q)]
    intro y hy
    exact hq _ (poly_sites_project X x r y hy)
  · rfl

theorem mask_q_congr (e : EdgeOf G) (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (h : ∀ f : Bond 0, bondDist (X.T.liftBond e) f < X.S.rStar * Real.log (2 / X.u) →
      X.T.extend q' f.1 = X.T.extend s.q f.1 ∧ X.T.extend q' f.tip = X.T.extend s.q f.tip) :
    X.T.mask X.S.rStar X.u q' e = X.T.mask X.S.rStar X.u s.q e := by
  classical
  unfold Periods.mask
  congr 1
  apply propext
  constructor
  all_goals
    intro H f
    by_cases hf : bondDist (X.T.liftBond e) f < X.S.rStar * Real.log (2 / X.u)
    · have ⟨h1,h2⟩ := h f hf
      simp only [bondDiff] at H ⊢
      first | rw [← h1, ← h2]; exact H f | rw [h1, h2]; exact H f
    · have hlog : Real.log (2 / X.u) ≤ bondDist (X.T.liftBond e) f / X.S.rStar :=
        (le_div_iff₀ hR).mpr (by simpa [mul_comm] using le_of_not_gt hf)
      calc
        _ ≤ 2 := LocSiteSums.plane_chord_le_two _ _
        _ = X.u * Real.exp (Real.log (2 / X.u)) := by
          rw [Real.exp_log (by positivity), mul_comm, div_mul_cancel₀ _ hu.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hu.le

private theorem path_end (x y : Lattice) : y ∈ pathSites x y := by
  classical
  simp [pathSites, Finset.mem_Icc]

private theorem tail_read_eq (P : Finset G') (e : EdgeOf G)
    (f f' : EdgeOf Lattice)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : ∀ x ∈ X.sites P, q' x = s.q x)
    (hblocks : blocksOf X.g X.T X.T'
        ((bondPathSites (X.T.lift e.1,e.2) f ∪
          bondPathSites (X.T.lift e.1,e.2) f').image X.T.proj) = P) :
    X.T.diff q' (X.T.projEdge f) = X.T.diff s.q (X.T.projEdge f) ∧
      X.T.diff q' (X.T.projEdge f') = X.T.diff s.q (X.T.projEdge f') := by
  classical
  have hread (z : Lattice) (hz : z ∈ bondPathSites (X.T.lift e.1,e.2) f ∪
      bondPathSites (X.T.lift e.1,e.2) f') : q' (X.T.proj z) = s.q (X.T.proj z) := by
    apply hP
    rw [sites_iff_block X hg hc, ← hblocks]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨z, hz, rfl⟩, rfl⟩
  have h1 (k : EdgeOf Lattice) : k.1 ∈ bondPathSites (X.T.lift e.1,e.2) k :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (path_end _ _)))
  have h2 (k : EdgeOf Lattice) : k.1 + unitStep k.2 ∈
      bondPathSites (X.T.lift e.1,e.2) k :=
    Finset.mem_union_right _ (path_end _ _)
  constructor
  · have hf1 := hread f.1 (Finset.mem_union_left _ (h1 f))
    have hf2 := hread _ (Finset.mem_union_left _ (h2 f))
    rw [map_add] at hf2
    simp [Periods.diff, Periods.tip, Periods.projEdge, Periods.step, hf1, hf2]
  · have hf1 := hread f'.1 (Finset.mem_union_right _ (h1 f'))
    have hf2 := hread _ (Finset.mem_union_right _ (h2 f'))
    rw [map_add] at hf2
    simp [Periods.diff, Periods.tip, Periods.projEdge, Periods.step, hf1, hf2]

theorem tailIn_q_congr (o : G') (P : Finset G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : ∀ x ∈ X.sites P, q' x = s.q x)
    (hmask : ∀ e ∈ X.edges s.B, endWeight X.g X.T X.T' e o ≠ 0 →
      X.T.mask X.S.rStar X.u q' e = X.T.mask X.S.rStar X.u s.q e) :
    X.tailIn {s with q := q'} o P = X.tailIn s o P := by
  classical
  dsimp only [StepOn.tailIn]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hh : endWeight X.g X.T X.T' e o = 0
  · simp [hh]
  · rw [hmask e he hh]
    congr 1
    apply tsum_congr
    intro f
    obtain ⟨a,b⟩ := f
    dsimp only [StepOn.tailInSummand]
    split
    · rename_i h
      obtain ⟨h1,h2⟩ := tail_read_eq X s q' P e a b hg hc hP h.1
      rw [h1,h2]
    · rfl

end SigmaModel.IntegralBase


