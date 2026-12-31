module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Blocks
public import SigmaModel.Proofs.Exp.SquareSymmetry.StateReadouts
public import SigmaModel.Proofs.Exp.SquareSymmetry.Polynomial

/-! Retained paths and old terms for WeightSquareSymmetry (L1463–L1468, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h
local notation "b" => fineBond D.g h
local notation "v'" => coarseSite h
local notation "b'" => coarseBond h

theorem graphMask_sym (E : Finset (EdgeOf Lattice)) :
    (X).graphMask s' (E.map (b).toEmbedding) = (X).graphMask s E := by
  classical
  have hn (e : EdgeOf Lattice) :
      (X).Near (s').m 14 (Periods.plane.bondPlace (D.g.symBond h e)) ↔
        (X).Near s.m 14 (Periods.plane.bondPlace e) := by
    change (X).Near (s').m 14 (edgePlace (D.g.symBond h e)) ↔ _
    rw [fine_edgePlace_sym]
    exact (G).near _ _ _
  have hd (e : EdgeOf Lattice) :
      ‖Periods.plane.diff (s').q (D.g.symBond h e)‖ = ‖Periods.plane.diff s.q e‖ := by
    exact stateFineNorm s e
  have hnear :
      (∀ e ∈ E.map (b).toEmbedding, ¬ (X).Near (s').m 14 (Periods.plane.bondPlace e)) ↔
        ∀ e ∈ E, ¬ (X).Near s.m 14 (Periods.plane.bondPlace e) := by
    simp only [Finset.forall_mem_map,Equiv.toEmbedding_apply,fineBond_apply,hn]
  have hs : Periods.plane.Short D.u (E.map (b).toEmbedding) (s').q ↔
      Periods.plane.Short D.u E s.q := by
    simp only [Periods.Short,Finset.forall_mem_map,Equiv.toEmbedding_apply,fineBond_apply,hd]
  unfold StepOn.graphMask
  rw [Finset.prod_map]
  apply if_congr hnear
  · apply Finset.prod_congr rfl
    intro e _
    rw [show ‖(X).T.diff (s').q ((b).toEmbedding e)‖ = ‖(X).T.diff s.q e‖ from hd e]
  · exact if_congr hs rfl rfl

theorem input_sym (hFK : IsSymmetricPair D.sym F K) (o : Lattice)
    (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    F (D.g.symSite h o) (P.map (v).toEmbedding) (E.map (b).toEmbedding) (s').q =
      F o P E s.q ∧
    K (P.map (v).toEmbedding) (E.map (b).toEmbedding) (s').q = K P E s.q := by
  let a := centreShift D.g h
  have hf := hFK.square h J.member o P E (fun x => (s').q (x + a))
  have ht := hFK.translate a (symMap h o) (P.image (symMap h)) (E.image (symEdge h)) (s').q
  -- Combining the two actions gives the affine action about the block centre.
  have hp : (P.map (v).toEmbedding) = (P.image (symMap h)).image (· + a) := by
    rw [Finset.map_eq_image,Finset.image_image]
    rfl
  have he : (E.map (b).toEmbedding) =
      (E.image (symEdge h)).image (fun e => (e.1 + a,e.2)) := by
    rw [Finset.map_eq_image,Finset.image_image]
    rfl
  rw [hp,he]
  have hq : (fun x => (s').q (symMap h x + a)) = s.q := funext fun x => stateq s x
  exact ⟨ht.1.trans (by simpa only [hq] using hf.1),
    ht.2.trans (by simpa only [hq] using hf.2)⟩

theorem smoothExp_sym (hFK : IsSymmetricPair D.sym F K) (o : Lattice) (P : Finset Lattice) :
    (X).smoothExp s' (symMap h o) (regionMap h P) = (X).smoothExp s o P := by
  classical
  have hs (R : Finset Lattice) :
      (X).sites (regionMap h R) = ((X).sites R).map (v).toEmbedding :=
    sitesOf_sym J.lawful h J.compatible R
  have hsi (R : Finset Lattice) :
      (X).sites (regionMap h R) = ((X).sites R).image v := by
    rw [hs,Finset.map_eq_image]
    rfl
  have hblock (Q : Finset Lattice) :
      blocksOf (X).g (X).T (X).T' (Q.image v) = regionMap h
        (blocksOf (X).g (X).T (X).T' Q) := by
    have hQ : Q.image v = Q.map (v).toEmbedding := by
      ext z
      simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
    rw [hQ]
    exact blocksOf_sym J Q
  have hreg : Function.Injective (regionMap h) := Finset.map_injective _
  have ho : regionMap h {o} = {symMap h o} := by simp [regionMap,coarseSite]
  unfold StepOn.smoothExp
  rw [← ho,hs,Finset.sum_map]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_filter]
  rw [hsi,Finset.powerset_image,Finset.sum_image
    (fun _ _ _ _ he => Finset.image_injective (v).injective he)]
  apply Finset.sum_congr rfl
  intro Q _
  have hQ : blocksOf (X).g (X).T (X).T' (Q.image v) = regionMap h P ↔
      blocksOf (X).g (X).T (X).T' Q = P := by rw [hblock,hreg.eq_iff]
  by_cases hp : blocksOf (X).g (X).T (X).T' Q = P
  · have hp' := hQ.2 hp
    simp only [hp,hp',ite_true]
    have hedge : (X).edges (regionMap h P) = ((X).edges P).image b := by
      rw [edges_sym X h J.lawful J.compatible rfl rfl,Finset.map_eq_image]
      rfl
    rw [hedge,Finset.powerset_image,Finset.sum_image
      (fun _ _ _ _ he => Finset.image_injective (b).injective he)]
    apply Finset.sum_congr rfl
    intro E _
    have hE : E.image b = E.map (b).toEmbedding := by
      ext z
      simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
    have hS : Q.image v = Q.map (v).toEmbedding := by
      ext z
      simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
    rw [hE,hS,graphMask_sym J s]
    exact congrArg (fun z => ((X).graphMask s E : 𝕜) * z) (input_sym J s hFK x Q E).1
  · have hp' : ¬ blocksOf D.g Periods.plane Periods.plane (Q.image v) = regionMap h P :=
      fun hh => hp (hQ.1 hh)
    rw [ite_eq_right hp',ite_eq_right hp]

private theorem polySummand_sym (j k : ℕ) (r : Fin k → Site 0 0 × Site 0 0)
    (x : Lattice) (P : Finset Lattice)
    {i₁ : Decidable (blocksOf D.g Periods.plane Periods.plane
        (Periods.plane.sites ((X).polyEdges r (D.g.symSite h x))) = regionMap h P)}
    {i₂ : Decidable (blocksOf D.g Periods.plane Periods.plane
        (Periods.plane.sites ((X).polyEdges r x)) = P)} :
    @ite ℝ _ i₁
      (D.poly j k r * (X).graphMask s' ((X).polyEdges r (D.g.symSite h x)) *
        polyTermOn D.sym r (toPlane (D.g.symSite h x)) (Periods.plane.extend (s').q)) 0 =
    @ite ℝ _ i₂
      (D.poly j k r * (X).graphMask s ((X).polyEdges r x) *
        polyTermOn D.sym r (toPlane x) (Periods.plane.extend s.q)) 0 := by
  have hsite (E : Finset (EdgeOf Lattice)) :
      Periods.plane.sites (E.map (b).toEmbedding) =
        (Periods.plane.sites E).map (v).toEmbedding := by
    have hE : E.map (b).toEmbedding =
        @Finset.image _ _ instDecidableEqEdgeOfLattice (D.g.symBond h) E := by
      ext z
      simp only [Finset.mem_map,Finset.mem_image,Equiv.toEmbedding_apply,fineBond_apply]
    have hS : (Periods.plane.sites E).map (v).toEmbedding =
        @Finset.image _ _ instDecidableEqLattice (D.g.symSite h) (Periods.plane.sites E) := by
      ext z
      simp only [Finset.mem_map,Finset.mem_image,Equiv.toEmbedding_apply,fineSite_apply]
    rw [hE,hS]
    exact sites_image D.g h E
  have hp : blocksOf D.g Periods.plane Periods.plane
      (Periods.plane.sites ((X).polyEdges r (D.g.symSite h x))) = regionMap h P ↔
      blocksOf D.g Periods.plane Periods.plane (Periods.plane.sites ((X).polyEdges r x)) = P := by
    rw [polyEdges_sym J r x,hsite,blocksOf_sym J]
    exact (Finset.map_injective (v').toEmbedding).eq_iff
  by_cases hh : blocksOf D.g Periods.plane Periods.plane
      (Periods.plane.sites ((X).polyEdges r x)) = P
  · rw [ite_eq_left (hp.2 hh),ite_eq_left hh,polyEdges_sym J r x,graphMask_sym J s,
      polyTerm_sym J s r x]
  · rw [ite_eq_right (fun he => hh (hp.1 he)),ite_eq_right hh]

theorem polyExp_sym (j : ℕ) (o : Lattice) (P : Finset Lattice) :
    (X).polyExp s' j (symMap h o) (regionMap h P) = (X).polyExp s j o P := by
  classical
  unfold StepOn.polyExp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro k _
  have ho : (X).sites {symMap h o} = ((X).sites {o}).map (v).toEmbedding := by
    change (X).sites (regionMap h {o}) = _
    exact sitesOf_sym J.lawful h J.compatible {o}
  rw [ho,Finset.sum_map]
  apply congrArg (fun z : ℝ => D.b ^ ((k.2 : ℤ) - k.1) * z)
  apply Finset.sum_congr rfl
  intro x _
  apply tsum_congr
  intro r
  exact polySummand_sym (F := F) (K := K) J s k.1 k.2 r x P

end SigmaModel.ExpSquareSymmetry
