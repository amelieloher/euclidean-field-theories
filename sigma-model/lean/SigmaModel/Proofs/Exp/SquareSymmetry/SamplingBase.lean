module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels
public import SigmaModel.Proofs.Exp.Translation.MeasureReindex

/-! Square relabeling of fixed spins, auxiliary draws and Gaussian samples (L1333, L1481, L1752). -/

public section

open scoped Matrix Classical
open MeasureTheory

namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep productUnif_reindex gaussianCoords_reindex)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable {h : Code} (J : SquareData D h) (s : StepState n Lattice Lattice)
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h

@[expose] noncomputable def fixedConfigEquiv :
    Config ((X).fixed s.B s.m) n ≃ᵐ Config ((X).fixed (s').B (s').m) n :=
  MeasurableEquiv.piCongrLeft (fun _ => Sph n) ((G).fixedEquiv s.B s.m)

@[expose] noncomputable def noiseIndexEquiv :
    ((X).free s.B s.m × Fin n) ≃ ((X).free (s').B (s').m × Fin n) :=
  Equiv.prodCongr ((G).freeEquiv s.B s.m) (Equiv.refl (Fin n))

@[expose] noncomputable def noiseConfigEquiv :
    ((X).free s.B s.m × Fin n → ℝ) ≃ᵐ ((X).free (s').B (s').m × Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (noiseIndexEquiv J s)

theorem fixedConfigEquiv_apply (η : Config ((X).fixed s.B s.m) n)
    (x : (X).fixed s.B s.m) :
    fixedConfigEquiv J s η ((G).fixedEquiv s.B s.m x) = η x := by
  let e := (G).fixedEquiv s.B s.m
  change (Equiv.piCongrLeft (fun _ => Sph n) e) η (e x) = η x
  exact Equiv.piCongrLeft_apply_apply (fun _ => Sph n) e η x

theorem noiseConfigEquiv_apply (Z : (X).free s.B s.m × Fin n → ℝ)
    (x : (X).free s.B s.m) (i : Fin n) :
    noiseConfigEquiv J s Z ((G).freeEquiv s.B s.m x, i) = Z (x,i) := by
  let e := noiseIndexEquiv (D := D) (F := F) (K := K) J s
  have he : (noiseConfigEquiv (D := D) (F := F) (K := K) J s :
      ((X).free s.B s.m × Fin n → ℝ) → ((X).free (s').B (s').m × Fin n → ℝ)) =
      fun z => z ∘ e.symm := by
    funext z j
    simp [noiseConfigEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e]
  rw [he]
  change Z (e.symm (e (x,i))) = Z (x,i)
  rw [e.symm_apply_apply]

theorem fixedConfig_law (hn : 0 < n) :
    (productUnif ((X).fixed s.B s.m) n).map (fixedConfigEquiv J s) =
      productUnif ((X).fixed (s').B (s').m) n :=
  (productUnif_reindex hn ((G).fixedEquiv s.B s.m)).map_eq

include J

theorem noiseConfig_law :
    ((X).noise n s.B s.m).map (noiseConfigEquiv J s) =
      (X).noise n (s').B (s').m := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  let e := noiseIndexEquiv (D := D) (F := F) (K := K) J s
  have he : (noiseConfigEquiv (D := D) (F := F) (K := K) J s :
      ((X).free s.B s.m × Fin n → ℝ) → ((X).free (s').B (s').m × Fin n → ℝ)) =
      fun z => z ∘ e.symm := by
    funext z j
    simp [noiseConfigEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e]
  unfold StepOn.noise
  rw [he, gaussianCoords_reindex]
  apply congrArg (Bg.gaussianCoords (0 : (X).free (s').B (s').m × Fin n → ℝ))
  ext i j
  obtain ⟨⟨x,k⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨y,l⟩,rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change (X).matC s.B s.m x y * (1 : Matrix (Fin n) (Fin n) ℝ) k l =
    (X).matC (s').B (s').m ((G).freeEquiv s.B s.m x) ((G).freeEquiv s.B s.m y) *
      (1 : Matrix (Fin n) (Fin n) ℝ) k l
  congr 1
  exact (covK_sym (F := F) (K := K) J s.B s.m x.val y.val 0).symm

theorem withFixed_sym (η : Config ((X).fixed s.B s.m) n) (x : Lattice) :
    (X).withFixed (s').B (s').m (s').V (fixedConfigEquiv J s η) (D.g.symSite h x) =
      (X).withFixed s.B s.m s.V η x := by
  classical
  have hm : D.g.symSite h x ∈ (X).fixed (s').B (s').m ↔ x ∈ (X).fixed s.B s.m := by
    rw [show (X).fixed (s').B (s').m = ((X).fixed s.B s.m).map (v).toEmbedding from
      fixed_sym X h J.lawful J.compatible rfl rfl s.B s.m]
    change v x ∈ _ ↔ _
    simp
  unfold StepOn.withFixed
  by_cases hx : x ∈ (X).fixed s.B s.m
  · rw [dite_eq_left (hm.2 hx), dite_eq_left hx]
    exact fixedConfigEquiv_apply J s η ⟨x,hx⟩
  · rw [dite_eq_right (fun h => hx (hm.1 h)), dite_eq_right hx]
    exact parent_sym (F := F) (K := K) J s x

noncomputable def choiceEquiv :
    ((X).drawn s.B s.m → Option D.g.block) ≃ ((X).drawn (s').B (s').m → Option D.g.block) :=
  Equiv.arrowCongr ((G).drawnEquiv s.B s.m) (Equiv.optionCongr (G).offsetEquiv)

theorem choice_sym (σ : (X).drawn s.B s.m → Option D.g.block) (Y : Lattice) :
    (X).choice (s').B (s').m (choiceEquiv J s σ) (symMap h Y) =
      ((X).choice s.B s.m σ Y).map v := by
  classical
  have hm : symMap h Y ∈ (X).drawn (s').B (s').m ↔ Y ∈ (X).drawn s.B s.m := by
    rw [show (s').B = regionMap h s.B from rfl,show (s').m = marksMap X h s.m from rfl,
      (G).drawn]
    change coarseSite h Y ∈ _ ↔ _
    simp
  unfold StepOn.choice
  by_cases hy : Y ∈ (X).drawn s.B s.m
  · rw [dite_eq_left (hm.2 hy),dite_eq_left hy]
    change Option.map Subtype.val (choiceEquiv J s σ ((G).drawnEquiv s.B s.m ⟨Y,hy⟩)) = _
    let e := (G).drawnEquiv s.B s.m
    change Option.map Subtype.val ((G).offsetEquiv.optionCongr (σ (e.symm (e ⟨Y,hy⟩)))) = _
    rw [e.symm_apply_apply]
    cases σ ⟨Y,hy⟩ <;> rfl
  · rw [dite_eq_right (fun hx => hy (hm.1 hx)),dite_eq_right hy]
    rfl

end SigmaModel.ExpSquareSymmetry
