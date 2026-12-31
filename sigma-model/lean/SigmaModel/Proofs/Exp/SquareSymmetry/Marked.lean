module

public import SigmaModel.Proofs.Exp.SquareSymmetry.LocalFactors
public import SigmaModel.Proofs.Exp.SquareSymmetry.MarkTests

/-! Compulsory marked factor of WeightSquareSymmetry (L1437–L1444, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
  (A : Lattice → Option Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h

private theorem selectedSquare_sym (r : RowOf Lattice ⊕ Lattice)
    {i₁ : Decidable (rowEquiv D.g h r ∈ (X).rows (s').B (s').m)}
    {i₂ : Decidable (r ∈ (X).rows s.B s.m)} :
    @ite ℝ _ i₁ (‖(X).affineAt s' ((X).coord (s').V (s').q) (rowEquiv D.g h r)‖ ^ 2 / 2) 0 =
    @ite ℝ _ i₂ (‖(X).affineAt s ((X).coord s.V s.q) r‖ ^ 2 / 2) 0 := by
  have hm : rowEquiv D.g h r ∈ (X).rows (s').B (s').m ↔ r ∈ (X).rows s.B s.m := by
    rw [show (X).rows (s').B (s').m = ((X).rows s.B s.m).map (rowEquiv D.g h).toEmbedding from
      (G).rows s.B s.m]
    simp
  rw [coord_state_sym (F := F) (K := K) J s,affineAt_sym J s,row_norm]
  exact if_congr hm rfl rfl

theorem assigned_sym :
    (X).assigned s' (pushChoice D.g h A) = (X).assigned s A := by
  classical
  unfold StepOn.assigned
  dsimp only
  have hb : decide (hasOutput (s').m) = decide (hasOutput s.m) := by
    by_cases ho : hasOutput s.m
    · have ho' := (hasOutput_sym (D := D) (h := h) s).2 ho
      simp [ho,ho']
    · have ho' : ¬ hasOutput (s').m := fun hy => ho ((hasOutput_sym s).1 hy)
      simp [ho,ho']
  rw [hb]
  let e : (X).edges s.B ≃ (X).edges (s').B := (G).fineEdgeEquiv s.B
  let f : Periods.plane.bondsIn s.B ≃ Periods.plane.bondsIn (s').B :=
    (G).coarseEdgeEquiv s.B
  let g : s.B ≃ (s').B := PlaneSymmetry.blockEquiv (h := h) s.B
  let p : Periods.plane.plaquettesIn s.B ≃ Periods.plane.plaquettesIn (s').B :=
    (G).faceEquiv s.B
  rw [← e.sum_comp,← g.sum_comp,← f.sum_comp,← p.sum_comp]
  dsimp only [e,f,g,p]
  let E₀ := (X).energyIn s.B (decide (hasOutput s.m)) s.q s.V ((X).chosen A s.q)
  let E₁ := (X).energyIn (s').B (decide (hasOutput s.m)) (s').q (s').V
    ((X).chosen (pushChoice D.g h A) (s').q)
  have he := state_energy (F := F) (K := K) J s (decide (hasOutput s.m)) A
  have hF (i : (X).edges s.B) : E₁.F (e i) = E₀.F i := he.fineEnergy i
  have hB (i : s.B) : E₁.B (g i) = E₀.B i := he.B i
  have hC (i : Periods.plane.bondsIn s.B) : E₁.C (f i) = E₀.C i := he.C i
  have hU (i : Periods.plane.bondsIn s.B) : E₁.U (f i) = E₀.U i := he.U i
  have hZ (i : Periods.plane.bondsIn s.B) : E₁.Z (f i) = E₀.Z i := he.Z i
  have hN (i : Fin 2) (j : Periods.plane.bondsIn s.B) :
      E₁.N (.inl (i,f j)) = E₀.N (.inl (i,j)) := he.N (.inl (i,j))
  have hp (i : Periods.plane.plaquettesIn s.B) : E₁.N (.inr (p i)) = E₀.N (.inr i) :=
    he.N (.inr i)
  dsimp only [E₀,E₁,e,f,g,p] at hF hB hC hU hZ hN hp
  have hrow : (∑ r ∈ (X).rows (s').B (s').m,
      (X).within (s').m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
        ((X).rowStat s' r)) =
      ∑ r ∈ (X).rows s.B s.m,
        (X).within s.m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
          ((X).rowStat s r) := by
    rw [show (X).rows (s').B (s').m = ((X).rows s.B s.m).map (rowEquiv D.g h).toEmbedding from
      (G).rows s.B s.m,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro r _
    change (X).within (s').m 8
      (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id (rowEquiv D.g h r)))
      ((X).rowStat s' (rowEquiv D.g h r)) = _
    rw [(G).rowPlace_sym, StepOn.rowStat,resid_sym J s,row_norm,← StepOn.rowStat,within_sym J s]
  rw [hrow]
  apply congrArg (fun z : ℝ => z + ∑ r ∈ (X).rows s.B s.m,
    (X).within s.m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
      ((X).rowStat s r))
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        have hz : Periods.plane.bondPlace (e j).val =
            placeMap D.g h (Periods.plane.bondPlace j.val) := fine_edgePlace_sym D.g h j.val
        dsimp only [e] at hz
        rw [hF j,hz,within_sym J s]
        apply congrArg (fun z : ℝ => (X).within s.m 5 (Periods.plane.bondPlace j.val)
          (E₀.F j - z))
        apply Finset.sum_congr rfl
        intro i _
        exact selectedSquare_sym (F := F) (K := K) J s (.inl (i,j.val))
      · apply Finset.sum_congr rfl
        intro j _
        have hz : D.g.blockPlace (Periods.plane.lift (g j).val) =
            placeMap D.g h (D.g.blockPlace j.val) := blockPlace_sym D.g h J.compatible j.val
        dsimp only [g] at hz
        rw [hB j,hz,within_sym J s]
        apply congrArg (fun z : ℝ => (X).within s.m 5 (D.g.blockPlace j.val) (E₀.B j - z))
        exact selectedSquare_sym (F := F) (K := K) J s (.inr j.val)
    · apply Finset.sum_congr rfl
      intro j _
      rw [hC j,hU j,hZ j]
      have hn : (∑ i : Fin 2, E₁.N (.inl (i,f j))) = ∑ i : Fin 2, E₀.N (.inl (i,j)) :=
        Finset.sum_congr rfl fun i _ => hN i j
      dsimp only [E₁,E₀,f] at hn
      rw [hn]
      have hz : D.g.coarsePlace (Periods.plane.lift (f j).val.1,(f j).val.2) =
          placeMap D.g h (D.g.coarsePlace j.val) := coarsePlace_sym D.g h J.compatible j.val
      dsimp only [f] at hz
      rw [hz,within_sym J s]
      rfl
  · apply Finset.sum_congr rfl
    intro j _
    rw [hp j]
    have hz : D.g.plaquettePlace (Periods.plane.lift (p j).val) =
        placeMap D.g h (D.g.plaquettePlace j.val) := plaquettePlace_sym D.g h J.compatible j.val
    dsimp only [p] at hz
    rw [hz,within_sym J s]
    rfl

theorem marked_sym (act : Finset (EdgeOf Lattice)) :
    (X).marked s' (act.map (fineBond D.g h).toEmbedding) (pushChoice D.g h A) =
      (X).marked s act A := by
  classical
  have hf : (X).free (s').B (s').m = ((X).free s.B s.m).map (v).toEmbedding :=
    free_sym X h J.lawful J.compatible rfl rfl s.B s.m
  have hx : (X).fixed (s').B (s').m = ((X).fixed s.B s.m).map (v).toEmbedding :=
    fixed_sym X h J.lawful J.compatible rfl rfl s.B s.m
  simp only [StepOn.marked,Finset.prod_filter]
  rw [hf,hx,Finset.card_map,Finset.sum_map,Finset.sum_map,Finset.prod_map,Finset.prod_map]
  have hnu (x : Lattice) : (X).nu (s').B (s').m (D.g.symSite h x) = (X).nu s.B s.m x :=
    nu_sym J s.B s.m x
  have hnuFree (x : Lattice) : D.nuFree n (Periods.plane.lift (D.g.symSite h x)) =
      D.nuFree n (Periods.plane.lift x) := nuFree_sym (n := n) J x
  have hn (t : ℝ) (x : Lattice) :
      (X).Near (s').m t (placeMap D.g h (Periods.plane.sitePlace x)) ↔
        (X).Near s.m t (Periods.plane.sitePlace x) := (G).near _ _ _
  simp only [Equiv.toEmbedding_apply,fineSite_apply,assigned_sym J s A,markTests_sym J s A,
    hnu,hnuFree,turnSq_sym J s,parent_sym J s,stateq,sitePlace_sym,within_sym J s,hn]
end SigmaModel.ExpSquareSymmetry
