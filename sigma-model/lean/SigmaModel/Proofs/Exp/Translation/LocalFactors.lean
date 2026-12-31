module

public import SigmaModel.Proofs.Exp.Translation.StateEnergy

/-! Local exponent and compulsory factors of WeightTranslation (L1433–L1456, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a

theorem rowPlace_shift (r : RowOf Lattice ⊕ Lattice) :
    rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id (affineEquiv D.g a r)) =
      rowPlace D.g Periods.plane Periods.plane (Sum.map Prod.snd id r) + 2 • d := by
  cases r with
  | inl r => exact edgePlace_shift r.2 d
  | inr Y => exact blockPlace_shift D.g Y a

theorem within_shift (t : ℝ) (x : Lattice) (v : ℝ) :
    (X).within (s').m t (x + 2 • d) v = (X).within s.m t x v := by
  unfold StepOn.within
  apply if_congr (near_shift D.g a s.m _ x) rfl rfl

theorem beyond_shift (t : ℝ) (x : Lattice) (v : ℝ) :
    (X).beyond (s').m t (x + 2 • d) v = (X).beyond s.m t x v := by
  unfold StepOn.beyond
  apply if_congr (near_shift D.g a s.m _ x) rfl rfl

include h

theorem endWeight_shift (e : EdgeOf Lattice) (o : Lattice) :
    endWeight D.g Periods.plane Periods.plane (edgeShift d e) (o + a) =
      endWeight D.g Periods.plane Periods.plane e o := by
  simp only [endWeight, tip_shift, blockOf_shift h.grid, add_right_cancel_iff, edgeShift]
  split_ifs <;> simp_all

omit h

theorem coarseEndWeight_shift (f : EdgeOf Lattice) (o : Lattice) :
    coarseEndWeight Periods.plane (edgeShift a f) (o + a) =
      coarseEndWeight Periods.plane f o := by
  simp only [coarseEndWeight, tip_shift, edgeShift, add_right_cancel_iff]
  split_ifs <;> simp_all

theorem cornerWeight_shift (Y o : Lattice) :
    cornerWeight Periods.plane (Y + a) (o + a) = cornerWeight Periods.plane Y o := by
  simp only [cornerWeight, show Y + a + Periods.plane.step 0 =
    Y + Periods.plane.step 0 + a by abel,
    show Y + a + Periods.plane.step 1 = Y + Periods.plane.step 1 + a by abel,
    show Y + Periods.plane.step 0 + a + Periods.plane.step 1 =
      Y + Periods.plane.step 0 + Periods.plane.step 1 + a by abel, add_right_cancel_iff]
  split_ifs <;> simp_all

include h

theorem rowFar_shift (r : RowOf Lattice ⊕ Lattice) :
    (X).rowFar s' (affineEquiv D.g a r) = (X).rowFar s r := by
  have hc : (X).coord (s').V (s').q = fun x => (X).coord s.V s.q (x - d) := by
    funext x
    obtain ⟨y, rfl⟩ := (Equiv.addRight d).surjective x
    simpa using coord_shift (F := F) (K := K) h a s y
  simp only [StepOn.rowFar, StepOn.rowRest, StepOn.rowStat, phys_shift (F := F) (K := K) h a s, hc,
    affineAt_shift (F := F) (K := K) h a s, resid_shift (F := F) (K := K) h a s,
    rowPlace_shift a, beyond_shift]

theorem bondFar_shift (f : Periods.plane.bondsIn s.B) :
    (X).bondFar s' (coarseRegionEquiv (D := D) a s f) = (X).bondFar s f := by
  classical
  have he := quad_reindex (F := F) (K := K) h a s
  let Q := (X).quad s.B s.q s.V
  let Q' := (X).quad (s').B (s').q (s').V
  let f' := coarseRegionEquiv (D := D) a s f
  have hU : Q'.U f' = Q.U f := by
    change Q'.U f' = ((X).quad s.B s.q s.V).U f
    rw [← he, energyU_reindex]
  have hZ : Q'.Z f' = Q.Z f := by
    change Q'.Z f' = ((X).quad s.B s.q s.V).Z f
    rw [← he, energyZ_reindex]
  have hN (i : Fin 2) : Q'.N (.inl (i,f')) = Q.N (.inl (i,f)) := by
    change Q'.N (.inl (i,f')) = ((X).quad s.B s.q s.V).N (.inl (i,f))
    rw [← he, energyN_reindex]
    rfl
  change (X).beyond (s').m 5 (D.g.coarsePlace (edgeShift a f.val))
      (Q'.U f' + Q'.Z f' + ∑ i, Q'.N (.inl (i,f'))) =
    (X).beyond s.m 5 (D.g.coarsePlace f.val)
      (Q.U f + Q.Z f + ∑ i, Q.N (.inl (i,f)))
  rw [hU, hZ, coarsePlace_shift, beyond_shift]
  simp only [hN]

theorem plaquetteFar_shift (Y : Periods.plane.plaquettesIn s.B) :
    (X).plaquetteFar s' (plaquetteRegionEquiv (D := D) a s Y) = (X).plaquetteFar s Y := by
  have he := quad_reindex (F := F) (K := K) h a s
  let Q := (X).quad s.B s.q s.V
  let Q' := (X).quad (s').B (s').q (s').V
  let Y' := plaquetteRegionEquiv (D := D) a s Y
  have hN : Q'.N (.inr Y') = Q.N (.inr Y) := by
    change Q'.N (.inr Y') = ((X).quad s.B s.q s.V).N (.inr Y)
    rw [← he, energyN_reindex]
    rfl
  change (X).beyond (s').m 5 (D.g.plaquettePlace (Y.val + a)) (Q'.N (.inr Y')) =
    (X).beyond s.m 5 (D.g.plaquettePlace Y.val) (Q.N (.inr Y))
  rw [hN, plaquettePlace_shift, beyond_shift]

private theorem locExp_edges_shift (o : Lattice) :
    (∑ e ∈ (X).edges (s').B, endWeight D.g Periods.plane Periods.plane e (o + a) *
      ∑ i, (X).rowFar s' (.inl (i,e))) =
    ∑ e ∈ (X).edges s.B, endWeight D.g Periods.plane Periods.plane e o *
      ∑ i, (X).rowFar s (.inl (i,e)) := by
  rw [show (X).edges (s').B = ((X).edges s.B).image (edgeShift d) from edges_shift a s.B,
    Finset.sum_image (fun x _ y _ he => edgeShift_injective d he)]
  apply Finset.sum_congr rfl
  intro e _
  rw [endWeight_shift h a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact rowFar_shift (F := F) (K := K) h a s (.inl (i,e))

private theorem locExp_block_shift (o : Lattice) :
    (∑ Y ∈ @Finset.filter Lattice (fun Y => Y = o + a) (fun _ => Classical.propDecidable _)
        (s').B, (X).rowFar s' (.inr Y)) =
      ∑ Y ∈ @Finset.filter Lattice (fun Y => Y = o) (fun _ => Classical.propDecidable _)
        s.B, (X).rowFar s (.inr Y) := by
  classical
  simp only [Finset.sum_filter]
  rw [show (s').B = s.B.image (siteShift a) from rfl,
    Finset.sum_image (fun _ _ _ _ he => siteShift_injective _ he)]
  apply Finset.sum_congr rfl
  intro Y _
  simp only [siteShift, add_right_cancel_iff]
  rw [show (X).rowFar s' (.inr (Y + a)) = (X).rowFar s (.inr Y) from
    rowFar_shift (F := F) (K := K) h a s (.inr Y)]
  split_ifs <;> rfl

private theorem locExp_bonds_shift (o : Lattice) :
    (∑ f : Periods.plane.bondsIn (s').B, coarseEndWeight Periods.plane f.val (o + a) *
      (X).bondFar s' f) =
      ∑ f : Periods.plane.bondsIn s.B, coarseEndWeight Periods.plane f.val o * (X).bondFar s f := by
  rw [← (coarseRegionEquiv (D := D) a s).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  rw [coarseRegionEquiv_val, coarseEndWeight_shift a, bondFar_shift h a s]

private theorem locExp_plaquettes_shift (o : Lattice) :
    (∑ Y : Periods.plane.plaquettesIn (s').B, cornerWeight Periods.plane Y.val (o + a) *
      (X).plaquetteFar s' Y) =
      ∑ Y : Periods.plane.plaquettesIn s.B, cornerWeight Periods.plane Y.val o *
        (X).plaquetteFar s Y := by
  rw [← (plaquetteRegionEquiv (D := D) a s).sum_comp]
  apply Finset.sum_congr rfl
  intro Y _
  rw [plaquetteRegionEquiv_val, cornerWeight_shift a, plaquetteFar_shift h a s]

theorem locExp_shift (o : Lattice) :
    (X).locExp s' (o + a) = (X).locExp s o := by
  classical
  simp only [StepOn.locExp, Finset.sum_filter]
  have hb := locExp_block_shift (F := F) (K := K) h a s o
  simp only [Finset.sum_filter] at hb
  rw [locExp_edges_shift (F := F) (K := K) h a s, hb,
    locExp_bonds_shift (F := F) (K := K) h a s,
    locExp_plaquettes_shift (F := F) (K := K) h a s]
  congr 1
  rw [show (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) from
    free_shift a s.B s.m, Finset.sum_image (fun _ _ _ _ he => siteShift_injective _ he)]
  apply Finset.sum_congr rfl
  intro x _
  have hc : Periods.plane.blockOf D.g Periods.plane (x + d) = o + a ↔
      Periods.plane.blockOf D.g Periods.plane x = o := by
    rw [blockOf_shift h.grid, add_right_cancel_iff]
  simp only [siteShift]
  by_cases hx : Periods.plane.blockOf D.g Periods.plane x = o
  · have hx' := hc.2 hx
    simp only [hx, hx', ite_true]
    simp only [parent_shift (F := F) (K := K) h a s, stateq_shift, Periods.sitePlace,
      Periods.plane, id_eq, smul_add, beyond_shift a s]
  · have hx' : ¬ Periods.plane.blockOf D.g Periods.plane (x + d) = o + a :=
      fun h => hx (hc.1 h)
    simp only [hx, hx', ite_false]

end SigmaModel.ExpTranslation
