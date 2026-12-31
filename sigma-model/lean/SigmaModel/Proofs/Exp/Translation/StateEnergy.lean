module

public import SigmaModel.Proofs.Exp.Translation.StateKernels
public import SigmaModel.Proofs.Exp.Translation.EnergyReindex
public import SigmaModel.Proofs.Exp.Translation.RegionEquivs
public import SigmaModel.Proofs.Exp.LargeStep.MeanSymmetry

/-! Affine fields and regional energies in WeightTranslation (L1217–L1224, L1324–L1329, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s

include h

theorem energyIn_reindex (clip : Bool) (A : Lattice → Option Lattice) :
    reindexEnergy ((X).energyIn (s').B clip (s').q (s').V
      ((X).chosen (fun y => A (y - a)) (s').q))
      (fineRegionEquiv a s) (coarseRegionEquiv (D := D) a s)
      (blockRegionEquiv (D := D) a s)
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2))
        (coarseRegionEquiv (D := D) a s)) (plaquetteRegionEquiv (D := D) a s)) =
      (X).energyIn s.B clip s.q s.V ((X).chosen A s.q) := by
  simp only [reindexEnergy, StepOn.energyIn, EnergyData.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext e f
    exact kerRoot_shift (F := F) (K := K) h a e.val f.val
  · funext e f
    exact kerRoot'_shift (F := F) (K := K) h a e.val f.val
  · funext r t
    cases r with
    | inl r => exact kerIsoM_shift (F := F) (K := K) h a (.inl (r.1,r.2.val)) (t.1,t.2.val)
    | inr y => exact kerIsoM_shift (F := F) (K := K) h a (.inr y.val) (t.1,t.2.val)
  · funext r t
    cases r with
    | inl r => exact kerIsoN_shift (F := F) (K := K) h a (.inl (r.1,r.2.val)) (t.1,t.2.val)
    | inr y => exact kerIsoN_shift (F := F) (K := K) h a (.inr y.val) (t.1,t.2.val)
  · funext e
    exact mask_shift _ s.q e.val _ _
  · funext e
    cases clip <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    exact mask_shift a s.V e.val _ _
  · funext e
    exact diff_shift s.q _ e.val
  · funext e
    exact diff_shift s.V a e.val
  · funext y
    change ((s').V (y.val + a) : Amb n) -
      (X).chosen (fun y => A (y - a)) (s').q (y.val + a) =
        (s.V y.val : Amb n) - (X).chosen A s.q y.val
    rw [stateV_shift, chosen_shift]

theorem quad_reindex :
    reindexEnergy ((X).quad (s').B (s').q (s').V)
      (fineRegionEquiv a s) (coarseRegionEquiv (D := D) a s)
      (blockRegionEquiv (D := D) a s)
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin 2))
        (coarseRegionEquiv (D := D) a s)) (plaquetteRegionEquiv (D := D) a s)) =
      (X).quad s.B s.q s.V :=
  energyIn_reindex (F := F) (K := K) h a s false (fun _ => none)

theorem phys_shift (r : RowOf Lattice ⊕ Lattice) :
    (X).phys (s').B (s').q (s').V (affineEquiv D.g a r) =
      (X).phys s.B s.q s.V r := by
  have he := quad_reindex (F := F) (K := K) h a s
  cases r with
  | inl r =>
    rcases r with ⟨i,e⟩
    have hm : edgeShift (D.g.mat *ᵥ a) e ∈ (X).edges (s').B ↔ e ∈ (X).edges s.B := by
      rw [show (s').B = s.B.image (siteShift a) from rfl, edges_shift]
      exact mem_edgeShift_image _ _ _
    change (X).phys (s').B (s').q (s').V (.inl (i, edgeShift (D.g.mat *ᵥ a) e)) =
      (X).phys s.B s.q s.V (.inl (i,e))
    simp only [StepOn.phys]
    by_cases hr : e ∈ (X).edges s.B
    · rw [dite_eq_left (hm.2 hr), dite_eq_left hr]
      rw [← he, energyX_reindex, energyzw_reindex]
      rfl
    · rw [dite_eq_right (fun hx => hr (hm.1 hx)), dite_eq_right hr]
  | inr Y =>
    have hm : Y + a ∈ (s').B ↔ Y ∈ s.B := mem_siteShift_image a s.B Y
    change (X).phys (s').B (s').q (s').V (.inr (Y+a)) =
      (X).phys s.B s.q s.V (.inr Y)
    simp only [StepOn.phys]
    by_cases hY : Y ∈ s.B
    · rw [dite_eq_left (hm.2 hY), dite_eq_left hY]
      rw [← he, energyzw_reindex]
      rfl
    · rw [dite_eq_right (fun hx => hY (hm.1 hx)), dite_eq_right hY]

theorem parent_state_shift :
    (X).parent (s').V = fun x => (X).parent s.V (x - D.g.mat *ᵥ a) := by
  funext x
  obtain ⟨y, rfl⟩ := (Equiv.addRight (D.g.mat *ᵥ a)).surjective x
  simpa using parent_shift (F := F) (K := K) h a s y

theorem affine_shift (r : RowOf Lattice ⊕ Lattice) :
    (X).affine s' (affineEquiv D.g a r) = (X).affine s r := by
  unfold StepOn.affine
  have hp : (X).phys (s').B ((X).parent (s').V) (s').V (affineEquiv D.g a r) =
      (X).phys s.B ((X).parent s.V) s.V r := by
    rw [parent_state_shift (F := F) (K := K) h a s]
    let t : StepState n Lattice Lattice := ⟨s.B, s.m, s.V, (X).parent s.V⟩
    change (X).phys (shiftState D.g a t).B (shiftState D.g a t).q (shiftState D.g a t).V
      (affineEquiv D.g a r) = (X).phys t.B t.q t.V r
    exact phys_shift (F := F) (K := K) h a t r
  rw [hp]
  have hf : (X).fixed (s').B (s').m = ((X).fixed s.B s.m).image (siteShift (D.g.mat *ᵥ a)) :=
    fixed_shift a s.B s.m
  rw [hf, Finset.sum_image (fun x _ y _ he => siteShift_injective _ he)]
  simp only [rowK_shift (F := F) (K := K) h a, turnSq_shift (F := F) (K := K) h a s,
    coord_shift (F := F) (K := K) h a s]

theorem mu_shift (x : Lattice) :
    (X).mu s' (x + D.g.mat *ᵥ a) = (X).mu s x := by
  have hf : x + D.g.mat *ᵥ a ∈ (X).free (s').B (s').m ↔ x ∈ (X).free s.B s.m := by
    rw [show (s').B = s.B.image (siteShift a) from rfl,
      show (s').m = s.m.image (markEquiv D.g a) from rfl, free_shift]
    exact mem_image_equiv (Equiv.addRight _) _ _
  unfold StepOn.mu
  by_cases hx : x ∈ (X).free s.B s.m
  · rw [dite_eq_left (hf.2 hx), dite_eq_left hx]
    let e := freeRegionEquiv (D := D) (F := F) (K := K) a s
    let r := rowsRegionEquiv (D := D) (F := F) (K := K) a s
    let D₀ := (X).matD s.B s.m
    let D₁ := (X).matD (s').B (s').m
    let C₀ := (X).matC s.B s.m
    let C₁ := (X).matC (s').B (s').m
    let T₀ : (X).free s.B s.m → Sph n := fun i => (X).parent s.V i
    let T₁ : (X).free (s').B (s').m → Sph n := fun i => (X).parent (s').V i
    let F₀ : (X).rows s.B s.m → Amb n := fun i => (X).affine s i
    let F₁ : (X).rows (s').B (s').m → Amb n := fun i => (X).affine s' i
    have hD (i : (X).rows s.B s.m) (j : (X).free s.B s.m) :
        D₁ (r i) (e j) = (1 : ℝ) * D₀ i j := by
      rw [one_mul]
      exact rowK_shift (F := F) (K := K) h a i.val j.val
    have hC (i j : (X).free s.B s.m) : C₁ (e i) (e j) = C₀ i j :=
      covK_shift (F := F) (K := K) h a s.B s.m i.val j.val 0
    have hT (i : (X).free s.B s.m) : T₁ (e i) = T₀ i :=
      parent_shift (F := F) (K := K) h a s i.val
    have hF (i : (X).rows s.B s.m) : F₁ (r i) = (1 : ℝ) • F₀ i := by
      rw [one_smul]
      exact affine_shift (F := F) (K := K) h a s i.val
    change tangentMean D₁ C₁ T₁ F₁ (e ⟨x,hx⟩) = tangentMean D₀ C₀ T₀ F₀ ⟨x,hx⟩
    exact Margins.tangentMean_turn e r D₀ D₁ C₀ C₁ T₀ T₁ F₀ F₁ (fun _ => 1)
      hD hC hT hF (fun _ => one_mul _) ⟨x,hx⟩
  · rw [dite_eq_right (fun h => hx (hf.1 h)), dite_eq_right hx]

theorem affineAt_shift (z : Lattice → Amb n) (r : RowOf Lattice ⊕ Lattice) :
    (X).affineAt s' (fun x => z (x - D.g.mat *ᵥ a)) (affineEquiv D.g a r) =
      (X).affineAt s z r := by
  unfold StepOn.affineAt
  rw [affine_shift (F := F) (K := K) h a s, show (X).free (s').B (s').m =
    ((X).free s.B s.m).image (siteShift (D.g.mat *ᵥ a)) from free_shift a s.B s.m,
    Finset.sum_image (fun x _ y _ he => siteShift_injective _ he)]
  simp only [rowK_shift (F := F) (K := K) h a, siteShift, add_sub_cancel_right]

theorem resid_shift (r : RowOf Lattice ⊕ Lattice) :
    (X).resid s' (affineEquiv D.g a r) = (X).resid s r := by
  unfold StepOn.resid
  have he : (X).mu s' = fun x => (X).mu s (x - D.g.mat *ᵥ a) := by
    funext x
    obtain ⟨y, rfl⟩ := (Equiv.addRight (D.g.mat *ᵥ a)).surjective x
    simpa using mu_shift (F := F) (K := K) h a s y
  rw [he, affineAt_shift (F := F) (K := K) h a s]

end SigmaModel.ExpTranslation
