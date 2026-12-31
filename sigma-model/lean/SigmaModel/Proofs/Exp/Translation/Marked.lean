module

public import SigmaModel.Proofs.Exp.Translation.LocalFactors
public import SigmaModel.Proofs.Exp.Translation.NonlocalTerms

/-! Compulsory marked factor of WeightTranslation (L1437–L1444, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a
variable (A : Lattice → Option Lattice)

theorem profile_shift (e : EdgeOf Lattice ⊕ Lattice) :
    (X).profile (s').q (s').V ((X).chosen (fun y => A (y - a)) (s').q)
      (Sum.map (edgeShift d) (siteShift a) e) = (X).profile s.q s.V ((X).chosen A s.q) e := by
  cases e with
  | inl e => simp only [StepOn.profile, Sum.map_inl, Sum.elim_inl, shiftState, diff_shift]
  | inr Y =>
    simp only [StepOn.profile, Sum.map_inr, Sum.elim_inr, siteShift, stateV_shift, chosen_shift]

theorem choiceWeight_shift (Y : Lattice) :
    (X).choiceWeight (fun y => A (y - a)) (s').q (Y + a) = (X).choiceWeight A s.q Y := by
  unfold StepOn.choiceWeight
  simp only [add_sub_cancel_right]
  cases A Y <;> simp only [siteOf_shift, stateq_shift]

theorem nearSite_shift (t : ℝ) (x : Lattice) :
    (X).Near (s').m t (Periods.plane.sitePlace (x + d)) ↔
      (X).Near s.m t (Periods.plane.sitePlace x) := by
  change IsNear D.g Periods.plane Periods.plane (s.m.image (markEquiv D.g a)) _
    (2 • (x + d)) ↔ IsNear D.g Periods.plane Periods.plane s.m _ (2 • x)
  rw [smul_add, near_shift]

theorem nearBond_shift (t : ℝ) (e : EdgeOf Lattice) :
    (X).Near (s').m t (Periods.plane.bondPlace (edgeShift d e)) ↔
      (X).Near s.m t (Periods.plane.bondPlace e) := by
  change IsNear D.g Periods.plane Periods.plane (s.m.image (markEquiv D.g a)) _
      (edgePlace (edgeShift d e)) ↔ IsNear D.g Periods.plane Periods.plane s.m _ (edgePlace e)
  rw [edgePlace_shift, near_shift]

theorem nearBlock_shift (t : ℝ) (Y : Lattice) :
    (X).Near (s').m t (D.g.blockPlace (Y + a)) ↔
      (X).Near s.m t (D.g.blockPlace Y) := by
  rw [blockPlace_shift]
  exact near_shift D.g a s.m _ (D.g.blockPlace Y)

include h

private theorem selectedSquare_shift (r : RowOf Lattice ⊕ Lattice)
    {i₁ : Decidable (affineEquiv D.g a r ∈ (X).rows (s').B (s').m)}
    {i₂ : Decidable (r ∈ (X).rows s.B s.m)} :
    @ite ℝ _ i₁ (‖(X).affineAt s' ((X).coord (s').V (s').q)
      (affineEquiv D.g a r)‖ ^ 2 / 2) 0 =
    @ite ℝ _ i₂ (‖(X).affineAt s ((X).coord s.V s.q) r‖ ^ 2 / 2) 0 := by
  have hm : affineEquiv D.g a r ∈ (X).rows (s').B (s').m ↔ r ∈ (X).rows s.B s.m := by
    rw [show (X).rows (s').B (s').m = ((X).rows s.B s.m).image (affineEquiv D.g a) from
      rows_shift a s.B s.m]
    exact mem_image_equiv (affineEquiv D.g a) _ r
  have hc : (X).coord (s').V (s').q = fun x => (X).coord s.V s.q (x - d) := by
    funext x
    obtain ⟨y,rfl⟩ := (Equiv.addRight d).surjective x
    simpa using coord_shift (F := F) (K := K) h a s y
  rw [hc, affineAt_shift (F := F) (K := K) h a s]
  by_cases hr : r ∈ (X).rows s.B s.m
  · rw [ite_eq_left (hm.2 hr), ite_eq_left hr]
  · rw [ite_eq_right (fun hx => hr (hm.1 hx)), ite_eq_right hr]

theorem assigned_shift :
    (X).assigned s' (fun y => A (y - a)) = (X).assigned s A := by
  classical
  unfold StepOn.assigned
  dsimp only
  have hb : decide (hasOutput (s').m) = decide (hasOutput s.m) := by
    by_cases ho : hasOutput s.m
    · have ho' := (hasOutput_shift (D := D) a s).2 ho
      simp [ho,ho']
    · have ho' : ¬ hasOutput (s').m := fun hy => ho ((hasOutput_shift (D := D) a s).1 hy)
      simp [ho,ho']
  rw [hb]
  rw [← (fineRegionEquiv (D := D) (F := F) (K := K) a s).sum_comp,
    ← (blockRegionEquiv (D := D) a s).sum_comp,
    ← (coarseRegionEquiv (D := D) a s).sum_comp,
    ← (plaquetteRegionEquiv (D := D) a s).sum_comp]
  let E₀ := (X).energyIn s.B (decide (hasOutput s.m)) s.q s.V ((X).chosen A s.q)
  let E₁ := (X).energyIn (s').B (decide (hasOutput s.m)) (s').q (s').V
    ((X).chosen (fun y => A (y - a)) (s').q)
  let e := fineRegionEquiv (D := D) (F := F) (K := K) a s
  let f := coarseRegionEquiv (D := D) a s
  let g := blockRegionEquiv (D := D) a s
  let p := plaquetteRegionEquiv (D := D) a s
  have he : reindexEnergy E₁ e f g (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2)) f) p) =
      E₀ := energyIn_reindex (F := F) (K := K) h a s (decide (hasOutput s.m)) A
  have hF (i : (X).edges s.B) : E₁.F (e i) = E₀.F i := by rw [← he, energyF_reindex]
  have hB (i : s.B) : E₁.B (g i) = E₀.B i := by rw [← he, energyB_reindex]
  have hC (i : Periods.plane.bondsIn s.B) : E₁.C (f i) = E₀.C i := by
    rw [← he, energyC_reindex]
  have hU (i : Periods.plane.bondsIn s.B) : E₁.U (f i) = E₀.U i := by
    rw [← he, energyU_reindex]
  have hZ (i : Periods.plane.bondsIn s.B) : E₁.Z (f i) = E₀.Z i := by
    rw [← he, energyZ_reindex]
  have hN (i : Fin 2) (j : Periods.plane.bondsIn s.B) :
      E₁.N (.inl (i, f j)) = E₀.N (.inl (i,j)) := by
    rw [← he, energyN_reindex]
    rfl
  have hp (i : Periods.plane.plaquettesIn s.B) :
      E₁.N (.inr (p i)) = E₀.N (.inr i) := by
    rw [← he, energyN_reindex]
    rfl
  dsimp only [E₀,E₁,e,f,g,p] at hF hB hC hU hZ hN hp
  have hrow : (∑ r ∈ (X).rows (s').B (s').m,
      (X).within (s').m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
        ((X).rowStat s' r)) =
      ∑ r ∈ (X).rows s.B s.m,
        (X).within s.m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
          ((X).rowStat s r) := by
    rw [show (X).rows (s').B (s').m = ((X).rows s.B s.m).image (affineEquiv D.g a) from
      rows_shift a s.B s.m, Finset.sum_image
        (fun _ _ _ _ he => (affineEquiv D.g a).injective he)]
    apply Finset.sum_congr rfl
    intro r _
    rw [rowPlace_shift (D := D) a r, StepOn.rowStat,
      resid_shift (F := F) (K := K) h a s, ← StepOn.rowStat, within_shift a s]
  rw [hrow]
  apply congrArg (fun z : ℝ => z + ∑ r ∈ (X).rows s.B s.m,
    (X).within s.m 8 (rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r))
      ((X).rowStat s r))
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        have hz : Periods.plane.bondPlace (fineRegionEquiv a s j).val =
            Periods.plane.bondPlace j.val + 2 • d := edgePlace_shift j.val d
        rw [hF j, hz, within_shift a s]
        apply congrArg (fun z : ℝ => (X).within s.m 5 (Periods.plane.bondPlace j.val)
          (E₀.F j - z))
        apply Finset.sum_congr rfl
        intro i _
        exact selectedSquare_shift (F := F) (K := K) h a s (.inl (i,j.val))
      · apply Finset.sum_congr rfl
        intro j _
        have hz : D.g.blockPlace (Periods.plane.lift (blockRegionEquiv (D := D) a s j).val) =
            D.g.blockPlace (Periods.plane.lift j.val) + 2 • d := blockPlace_shift D.g j.val a
        rw [hB j, hz, within_shift a s]
        apply congrArg (fun z : ℝ => (X).within s.m 5 (D.g.blockPlace j.val) (E₀.B j - z))
        exact selectedSquare_shift (F := F) (K := K) h a s (.inr j.val)
    · apply Finset.sum_congr rfl
      intro j _
      rw [hC j,hU j,hZ j]
      have hn : (∑ i : Fin 2, E₁.N (.inl (i, f j))) =
          ∑ i : Fin 2, E₀.N (.inl (i,j)) := Finset.sum_congr rfl fun i _ => hN i j
      dsimp only [E₁,E₀,f] at hn
      rw [hn]
      have hz : D.g.coarsePlace (Periods.plane.lift (coarseRegionEquiv (D := D) a s j).val.1,
          (coarseRegionEquiv (D := D) a s j).val.2) =
          D.g.coarsePlace (Periods.plane.lift j.val.1,j.val.2) + 2 • d :=
        coarsePlace_shift D.g j.val a
      rw [hz, within_shift a s]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hp j]
    have hz : D.g.plaquettePlace (Periods.plane.lift (plaquetteRegionEquiv (D := D) a s j).val) =
        D.g.plaquettePlace (Periods.plane.lift j.val) + 2 • d := plaquettePlace_shift D.g j.val a
    rw [hz, within_shift a s]

omit h

theorem markTests_shift (act : Finset (EdgeOf Lattice)) :
    (X).markTests s' (act.image (edgeShift d)) (fun y => A (y - a)) =
      (X).markTests s act A := by
  classical
  simp only [StepOn.markTests, Finset.prod_filter]
  rw [show (X).edges (s').B = ((X).edges s.B).image (edgeShift d) from edges_shift a s.B,
    Finset.prod_image (fun _ _ _ _ he => edgeShift_injective d he),
    show (s').B = s.B.image (siteShift a) from rfl, bondsIn_shift,
    Finset.prod_image (fun _ _ _ _ he => siteShift_injective a he),
    Finset.prod_image (fun _ _ _ _ he => edgeShift_injective a he)]
  have hm1 (e : EdgeOf Lattice) : Sum.inl (edgeShift d e) ∈ (s').m ↔ Sum.inl e ∈ s.m :=
    mem_image_equiv (markEquiv D.g a) _ (.inl e)
  have hm2 (Y : Lattice) : Sum.inr (Sum.inl (Y + a)) ∈ (s').m ↔ Sum.inr (Sum.inl Y) ∈ s.m :=
    mem_image_equiv (markEquiv D.g a) _ (.inr (.inl Y))
  have hm3 (e : EdgeOf Lattice) : Sum.inr (Sum.inr (edgeShift a e)) ∈ (s').m ↔
      Sum.inr (Sum.inr e) ∈ s.m := mem_image_equiv (markEquiv D.g a) _ (.inr (.inr e))
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro e _
      have hp := profile_shift (D := D) (F := F) (K := K) a s A (.inl e)
      change (X).profile (s').q (s').V ((X).chosen (fun y => A (y - a)) (s').q)
        (.inl (edgeShift d e)) = (X).profile s.q s.V ((X).chosen A s.q) (.inl e) at hp
      apply if_congr (nearBond_shift (D := D) (F := F) (K := K) a s 14 e)
      · apply if_congr (hm1 e)
        · rw [hp]
          apply congrArg (fun t : ℝ => (1 - (X).profile s.q s.V ((X).chosen A s.q) (.inl e)) * t)
          have hh : (edgeShift d e ∈ act.image (edgeShift d) ↔
                D.u < ‖Periods.plane.diff (s').q (edgeShift d e)‖) ↔
              (e ∈ act ↔ D.u < ‖Periods.plane.diff s.q e‖) := by
            rw [mem_edgeShift_image, show Periods.plane.diff (s').q (edgeShift d e) =
              Periods.plane.diff s.q e from diff_shift s.q d e]
          by_cases he : e ∈ act ↔ D.u < ‖Periods.plane.diff s.q e‖
          · rw [ite_eq_left (hh.2 he), ite_eq_left he]
          · rw [ite_eq_right (fun ht => he (hh.1 ht)), ite_eq_right he]
        · exact hp
      · rfl
    · apply Finset.prod_congr rfl
      intro Y _
      have hp := profile_shift (D := D) (F := F) (K := K) a s A (.inr Y)
      change (X).profile (s').q (s').V ((X).chosen (fun y => A (y - a)) (s').q)
        (.inr (Y + a)) = (X).profile s.q s.V ((X).chosen A s.q) (.inr Y) at hp
      apply if_congr (nearBlock_shift (D := D) (F := F) (K := K) a s 14 Y)
      · apply congrArg₂ (· * ·)
        · by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
          · rw [ite_eq_left ((hm2 Y).2 hy), ite_eq_left hy, hp]
          · rw [ite_eq_right (fun ht => hy ((hm2 Y).1 ht)), ite_eq_right hy, hp]
        · exact choiceWeight_shift (D := D) (F := F) (K := K) a s A Y
      · rfl
  · apply Finset.prod_congr rfl
    intro e _
    have hh : (Sum.inr (Sum.inr (edgeShift a e)) ∈ (s').m ∧
          ‖Periods.plane.diff (s').V (edgeShift a e)‖ ≤ D.u') ↔
        (Sum.inr (Sum.inr e) ∈ s.m ∧ ‖Periods.plane.diff s.V e‖ ≤ D.u') := by
      rw [hm3, show Periods.plane.diff (s').V (edgeShift a e) =
        Periods.plane.diff s.V e from diff_shift s.V a e]
    by_cases he : Sum.inr (Sum.inr e) ∈ s.m ∧ ‖Periods.plane.diff s.V e‖ ≤ D.u'
    · rw [ite_eq_left (hh.2 he), ite_eq_left he]
    · rw [ite_eq_right (fun ht => he (hh.1 ht)), ite_eq_right he]

include h

theorem marked_shift (act : Finset (EdgeOf Lattice)) :
    (X).marked s' (act.image (edgeShift d)) (fun y => A (y - a)) =
      (X).marked s act A := by
  classical
  have hf : (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) := free_shift a s.B s.m
  have hx : (X).fixed (s').B (s').m = ((X).fixed s.B s.m).image (siteShift d) :=
    fixed_shift a s.B s.m
  simp only [StepOn.marked, Finset.prod_filter]
  rw [hf, hx, Finset.card_image_of_injective _ (siteShift_injective d),
    Finset.sum_image (fun _ _ _ _ he => siteShift_injective d he),
    Finset.sum_image (fun _ _ _ _ he => siteShift_injective d he),
    Finset.prod_image (fun _ _ _ _ he => siteShift_injective d he),
    Finset.prod_image (fun _ _ _ _ he => siteShift_injective d he)]
  have hnu (x : Lattice) : (X).nu (s').B (s').m (x + d) = (X).nu s.B s.m x :=
    nu_shift (F := F) (K := K) h a s.B s.m x
  have hn (t : ℝ) (x : Lattice) : (X).Near (s').m t (2 • x + 2 • d) ↔
      (X).Near s.m t (2 • x) := near_shift D.g a s.m (t * D.M) (2 • x)
  simp only [assigned_shift (F := F) (K := K) h a s A, markTests_shift a s A,
    siteShift, hnu, nuFree_shift (n := n) h a, turnSq_shift (F := F) (K := K) h a s,
    parent_shift (F := F) (K := K) h a s, stateq_shift, Periods.plane, id_eq,
    Periods.sitePlace, smul_add, within_shift a s, hn]
  congr 1

end SigmaModel.ExpTranslation




