module

public import SigmaModel.Proofs.Exp.Translation.StateEnergy
public import SigmaModel.Proofs.Exp.Translation.MeasureReindex

/-! Translation of fixed spins, auxiliary draws and Gaussian samples (L1333, L1481, L1752). -/

public section

open scoped Matrix Classical
open MeasureTheory

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a

@[expose] noncomputable def fixedConfigEquiv :
    Config ((X).fixed s.B s.m) n ≃ᵐ Config ((X).fixed (s').B (s').m) n :=
  MeasurableEquiv.piCongrLeft (fun _ => Sph n) (fixedRegionEquiv a s)

@[expose] noncomputable def noiseIndexEquiv :
    ((X).free s.B s.m × Fin n) ≃ ((X).free (s').B (s').m × Fin n) :=
  Equiv.prodCongr (freeRegionEquiv a s) (Equiv.refl (Fin n))

@[expose] noncomputable def noiseConfigEquiv :
    ((X).free s.B s.m × Fin n → ℝ) ≃ᵐ ((X).free (s').B (s').m × Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (noiseIndexEquiv a s)

theorem fixedConfigEquiv_apply (η : Config ((X).fixed s.B s.m) n)
    (x : (X).fixed s.B s.m) :
    fixedConfigEquiv a s η (fixedRegionEquiv a s x) = η x := by
  simp [fixedConfigEquiv, MeasurableEquiv.piCongrLeft]

theorem noiseConfigEquiv_apply (Z : (X).free s.B s.m × Fin n → ℝ)
    (x : (X).free s.B s.m) (i : Fin n) :
    noiseConfigEquiv a s Z (freeRegionEquiv a s x, i) = Z (x,i) := by
  let e := noiseIndexEquiv (D := D) (F := F) (K := K) a s
  have he : (noiseConfigEquiv (D := D) (F := F) (K := K) a s :
      ((X).free s.B s.m × Fin n → ℝ) → ((X).free (s').B (s').m × Fin n → ℝ)) =
      fun z => z ∘ e.symm := by
    funext z j
    simp [noiseConfigEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, e]
  rw [he]
  change Z (e.symm (e (x,i))) = Z (x,i)
  rw [e.symm_apply_apply]

theorem fixedConfig_law (hn : 0 < n) :
    (productUnif ((X).fixed s.B s.m) n).map (fixedConfigEquiv a s) =
      productUnif ((X).fixed (s').B (s').m) n :=
  (productUnif_reindex hn (fixedRegionEquiv a s)).map_eq

include h

theorem noiseConfig_law :
    ((X).noise n s.B s.m).map (noiseConfigEquiv a s) =
      (X).noise n (s').B (s').m := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  let e := noiseIndexEquiv (D := D) (F := F) (K := K) a s
  have he : (noiseConfigEquiv (D := D) (F := F) (K := K) a s :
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
    (X).matC (s').B (s').m (freeRegionEquiv a s x) (freeRegionEquiv a s y) *
      (1 : Matrix (Fin n) (Fin n) ℝ) k l
  congr 1
  exact (covK_shift (F := F) (K := K) h a s.B s.m x.val y.val 0).symm

theorem withFixed_shift (η : Config ((X).fixed s.B s.m) n) (x : Lattice) :
    (X).withFixed (s').B (s').m (s').V (fixedConfigEquiv a s η) (x + d) =
      (X).withFixed s.B s.m s.V η x := by
  classical
  have hm : x + d ∈ (X).fixed (s').B (s').m ↔ x ∈ (X).fixed s.B s.m := by
    rw [show (X).fixed (s').B (s').m = ((X).fixed s.B s.m).image (siteShift d) from
      fixed_shift a s.B s.m]
    exact mem_image_equiv (Equiv.addRight d) _ _
  unfold StepOn.withFixed
  by_cases hx : x ∈ (X).fixed s.B s.m
  · rw [dite_eq_left (hm.2 hx), dite_eq_left hx]
    exact fixedConfigEquiv_apply a s η ⟨x,hx⟩
  · rw [dite_eq_right (fun h => hx (hm.1 h)), dite_eq_right hx]
    exact parent_shift (F := F) (K := K) h a s x

theorem sample_shift (η : Config ((X).fixed s.B s.m) n)
    (Z : (X).free s.B s.m × Fin n → ℝ) (x : Lattice) :
    (X).sample (s').B (s').m (s').V (fixedConfigEquiv a s η) (noiseConfigEquiv a s Z)
      (x + d) = (X).sample s.B s.m s.V η Z x := by
  classical
  have hm : x + d ∈ (X).free (s').B (s').m ↔ x ∈ (X).free s.B s.m := by
    rw [show (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) from
      free_shift a s.B s.m]
    exact mem_image_equiv (Equiv.addRight d) _ _
  let q := (X).withFixed s.B s.m s.V η
  have hq : (X).withFixed (s').B (s').m (s').V (fixedConfigEquiv a s η) =
      fun x => q (x - d) := by
    funext x
    obtain ⟨y,rfl⟩ := (Equiv.addRight d).surjective x
    simpa using withFixed_shift (F := F) (K := K) h a s η y
  unfold StepOn.sample
  dsimp only
  by_cases hx : x ∈ (X).free s.B s.m
  · rw [dite_eq_left (hm.2 hx), dite_eq_left hx, parent_shift (F := F) (K := K) h a s, hq]
    congr 1
    unfold tangentSample
    change (X).mu (shiftState D.g a ⟨s.B,s.m,s.V,q⟩) (x + d) + D.eps •
      tang ((X).parent (s').V (x + d) : Amb n)
        (WithLp.toLp 2 fun i => noiseConfigEquiv a s Z (freeRegionEquiv a s ⟨x,hx⟩,i)) =
      (X).mu ⟨s.B,s.m,s.V,q⟩ x + D.eps • tang ((X).parent s.V x : Amb n)
        (WithLp.toLp 2 fun i => Z (⟨x,hx⟩,i))
    rw [mu_shift (F := F) (K := K) h a ⟨s.B,s.m,s.V,q⟩, parent_shift (F := F) (K := K) h a s]
    simp only [noiseConfigEquiv_apply]
  · rw [dite_eq_right (fun h => hx (hm.1 h)), dite_eq_right hx]
    exact withFixed_shift (F := F) (K := K) h a s η x

omit h

@[expose] noncomputable def choiceEquiv :
    ((X).drawn s.B s.m → Option D.g.block) ≃ ((X).drawn (s').B (s').m → Option D.g.block) :=
  Equiv.arrowCongr (drawnRegionEquiv a s) (Equiv.refl _)

theorem choice_shift (σ : (X).drawn s.B s.m → Option D.g.block) (Y : Lattice) :
    (X).choice (s').B (s').m (choiceEquiv a s σ) (Y + a) = (X).choice s.B s.m σ Y := by
  classical
  have hm : Y + a ∈ (X).drawn (s').B (s').m ↔ Y ∈ (X).drawn s.B s.m := by
    rw [show (X).drawn (s').B (s').m = ((X).drawn s.B s.m).image (siteShift a) from
      drawn_shift a s.B s.m]
    exact mem_image_equiv (Equiv.addRight a) _ _
  unfold StepOn.choice
  by_cases hy : Y ∈ (X).drawn s.B s.m
  · rw [dite_eq_left (hm.2 hy), dite_eq_left hy]
    have he : drawnRegionEquiv (D := D) (F := F) (K := K) a s ⟨Y,hy⟩ =
        ⟨Y + a, hm.2 hy⟩ := rfl
    rw [← he]
    simp [choiceEquiv]
  · rw [dite_eq_right (fun h => hy (hm.1 h)), dite_eq_right hy]

end SigmaModel.ExpTranslation






