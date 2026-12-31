module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateEnergyData
public import SigmaModel.Proofs.Exp.LargeStep.MeanSymmetry

/-! Squares, affine fields and means under the square action (L1217–L1224, L1324–L1329, L1752). -/

@[expose] public section

open scoped Matrix
open Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (H : SquareData D h) (s : StepState n Lattice Lattice)
include H

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => H.geometry (F := F) (K := K)

theorem phys_sym (r : RowOf Lattice ⊕ Lattice) :
    (X).phys (s').B (s').q (s').V (rowEquiv D.g h r) =
      rowSign h r • (X).phys s.B s.q s.V r := by
  have he := state_quad (F := F) (K := K) H s
  rcases r with ⟨i,e⟩ | Y
  · have hm : D.g.symBond h e ∈ (X).edges (s').B ↔ e ∈ (X).edges s.B := by
      rw [show (s').B = regionMap h s.B from rfl, edges_sym X h H.lawful H.compatible rfl rfl]
      change fineBond D.g h e ∈ _ ↔ _
      simp
    change (X).phys (s').B (s').q (s').V (.inl (i,D.g.symBond h e)) =
      sign h e • (X).phys s.B s.q s.V (.inl (i,e))
    simp only [StepOn.phys]
    by_cases hr : e ∈ (X).edges s.B
    · rw [dite_eq_left (hm.2 hr),dite_eq_left hr]
      have hX := he.X (i,⟨e,hr⟩)
      have hzw := he.zw (.inl (i,⟨e,hr⟩))
      change ((X).quad (s').B (s').q (s').V).X (i,⟨D.g.symBond h e,hm.2 hr⟩) =
        sign h e • ((X).quad s.B s.q s.V).X (i,⟨e,hr⟩) at hX
      change ((X).quad (s').B (s').q (s').V).zw (.inl (i,⟨D.g.symBond h e,hm.2 hr⟩)) =
        sign h e • ((X).quad s.B s.q s.V).zw (.inl (i,⟨e,hr⟩)) at hzw
      rw [hX,hzw,smul_sub]
    · rw [dite_eq_right (fun hx => hr (hm.1 hx)),dite_eq_right hr,smul_zero]
  · have hm : symMap h Y ∈ (s').B ↔ Y ∈ s.B := by
      change coarseSite h Y ∈ regionMap h s.B ↔ _
      simp [regionMap]
    change (X).phys (s').B (s').q (s').V (.inr (symMap h Y)) =
      (1 : ℝ) • (X).phys s.B s.q s.V (.inr Y)
    simp only [StepOn.phys,one_smul]
    by_cases hY : Y ∈ s.B
    · rw [dite_eq_left (hm.2 hY),dite_eq_left hY]
      have hz := he.zw (.inr (⟨Y,hY⟩ : s.B))
      have ho := he.obs (⟨Y,hY⟩ : s.B)
      change ((X).quad (s').B (s').q (s').V).zw (.inr ⟨symMap h Y,hm.2 hY⟩) =
        (1 : ℝ) • ((X).quad s.B s.q s.V).zw (.inr ⟨Y,hY⟩) at hz
      change ((X).quad (s').B (s').q (s').V).obs ⟨symMap h Y,hm.2 hY⟩ =
        ((X).quad s.B s.q s.V).obs ⟨Y,hY⟩ at ho
      rw [ho,hz,one_smul]
    · rw [dite_eq_right (fun hx => hY (hm.1 hx)),dite_eq_right hY]

theorem parent_state_sym :
    (X).parent (s').V = (X).parent s.V ∘ (fineSite D.g h).symm := by
  funext x
  obtain ⟨y,rfl⟩ := (fineSite D.g h).surjective x
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact parent_sym (F := F) (K := K) H s y

theorem affine_sym (r : RowOf Lattice ⊕ Lattice) :
    (X).affine s' (rowEquiv D.g h r) = rowSign h r • (X).affine s r := by
  unfold StepOn.affine
  have hp : (X).phys (s').B ((X).parent (s').V) (s').V (rowEquiv D.g h r) =
      rowSign h r • (X).phys s.B ((X).parent s.V) s.V r := by
    rw [parent_state_sym H s]
    exact phys_sym (F := F) (K := K) H ⟨s.B,s.m,s.V,(X).parent s.V⟩ r
  rw [hp,show (X).fixed (s').B (s').m = ((X).fixed s.B s.m).map
    (fineSite D.g h).toEmbedding from fixed_sym X h H.lawful H.compatible rfl rfl s.B s.m,
    Finset.sum_map, smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change ((X).rowK (rowEquiv D.g h r) (D.g.symSite h x) *
    (X).cutA ((X).turnSq (s').V (s').q (D.g.symSite h x))) •
    (X).coord (s').V (s').q (D.g.symSite h x) = _
  rw [rowK_sym H,turnSq_sym H,coord_sym H,smul_smul,mul_assoc]

theorem mu_sym (x : Lattice) :
    (X).mu s' (D.g.symSite h x) = (X).mu s x := by
  have hf : D.g.symSite h x ∈ (X).free (s').B (s').m ↔ x ∈ (X).free s.B s.m := by
    rw [show (s').B = regionMap h s.B from rfl, show (s').m = marksMap X h s.m from rfl,
      free_sym X h H.lawful H.compatible rfl rfl]
    change fineSite D.g h x ∈ _ ↔ _
    simp
  unfold StepOn.mu
  by_cases hx : x ∈ (X).free s.B s.m
  · rw [dite_eq_left (hf.2 hx),dite_eq_left hx]
    let e := (G).freeEquiv s.B s.m
    let r := (G).rowsEquiv s.B s.m
    let D₀ := (X).matD s.B s.m
    let D₁ := (X).matD (s').B (s').m
    let C₀ := (X).matC s.B s.m
    let C₁ := (X).matC (s').B (s').m
    let T₀ : (X).free s.B s.m → Sph n := fun i => (X).parent s.V i
    let T₁ : (X).free (s').B (s').m → Sph n := fun i => (X).parent (s').V i
    let F₀ : (X).rows s.B s.m → Amb n := fun i => (X).affine s i
    let F₁ : (X).rows (s').B (s').m → Amb n := fun i => (X).affine s' i
    have hD (i : (X).rows s.B s.m) (j : (X).free s.B s.m) :
        D₁ (r i) (e j) = rowSign h i.val * D₀ i j := rowK_sym H i.val j.val
    have hC (i j : (X).free s.B s.m) : C₁ (e i) (e j) = C₀ i j :=
      covK_sym H s.B s.m i.val j.val 0
    have hT (i : (X).free s.B s.m) : T₁ (e i) = T₀ i := parent_sym H s i.val
    have hF (i : (X).rows s.B s.m) : F₁ (r i) = rowSign h i.val • F₀ i :=
      affine_sym H s i.val
    change tangentMean D₁ C₁ T₁ F₁ (e ⟨x,hx⟩) = tangentMean D₀ C₀ T₀ F₀ ⟨x,hx⟩
    exact Margins.tangentMean_turn e r D₀ D₁ C₀ C₁ T₀ T₁ F₀ F₁ (fun i => rowSign h i.val)
      hD hC hT hF (fun i => rowSign_sq h i.val) ⟨x,hx⟩
  · rw [dite_eq_right (fun hx' => hx (hf.1 hx')),dite_eq_right hx]

theorem affineAt_sym (z : Lattice → Amb n) (r : RowOf Lattice ⊕ Lattice) :
    (X).affineAt s' (z ∘ (fineSite D.g h).symm) (rowEquiv D.g h r) =
      rowSign h r • (X).affineAt s z r := by
  unfold StepOn.affineAt
  rw [affine_sym H, show (X).free (s').B (s').m = ((X).free s.B s.m).map
    (fineSite D.g h).toEmbedding from free_sym X h H.lawful H.compatible rfl rfl s.B s.m,
    Finset.sum_map,smul_add,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  change (X).rowK (rowEquiv D.g h r) (D.g.symSite h x) •
    z ((fineSite D.g h).symm (fineSite D.g h x)) = _
  rw [rowK_sym H,Equiv.symm_apply_apply,smul_smul]

theorem resid_sym (r : RowOf Lattice ⊕ Lattice) :
    (X).resid s' (rowEquiv D.g h r) = rowSign h r • (X).resid s r := by
  unfold StepOn.resid
  have he : (X).mu s' = (X).mu s ∘ (fineSite D.g h).symm := by
    funext x
    obtain ⟨y,rfl⟩ := (fineSite D.g h).surjective x
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact mu_sym (F := F) (K := K) H s y
  rw [he,affineAt_sym H]

end SigmaModel.ExpSquareSymmetry
