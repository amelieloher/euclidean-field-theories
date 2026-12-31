module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateEnergy
public import SigmaModel.Proofs.Exp.SquareSymmetry.SamplingBase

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

theorem sample_sym (η : Config ((X).fixed s.B s.m) n)
    (Z : (X).free s.B s.m × Fin n → ℝ) (x : Lattice) :
    (X).sample (s').B (s').m (s').V (fixedConfigEquiv J s η) (noiseConfigEquiv J s Z)
      (D.g.symSite h x) = (X).sample s.B s.m s.V η Z x := by
  classical
  have hm : D.g.symSite h x ∈ (X).free (s').B (s').m ↔ x ∈ (X).free s.B s.m := by
    rw [show (X).free (s').B (s').m = ((X).free s.B s.m).map (v).toEmbedding from
      free_sym X h J.lawful J.compatible rfl rfl s.B s.m]
    change v x ∈ _ ↔ _
    simp
  let q := (X).withFixed s.B s.m s.V η
  have hq : (X).withFixed (s').B (s').m (s').V (fixedConfigEquiv J s η) =
      q ∘ (v).symm := by
    funext x
    obtain ⟨y,rfl⟩ := (v).surjective x
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact withFixed_sym (F := F) (K := K) J s η y
  unfold StepOn.sample
  dsimp only
  by_cases hx : x ∈ (X).free s.B s.m
  · rw [dite_eq_left (hm.2 hx), dite_eq_left hx, parent_sym (F := F) (K := K) J s, hq]
    congr 1
    unfold tangentSample
    change (X).mu (pushState D.g h ⟨s.B,s.m,s.V,q⟩) (D.g.symSite h x) + D.eps •
      tang ((X).parent (s').V (D.g.symSite h x) : Amb n)
        (WithLp.toLp 2 fun i => noiseConfigEquiv J s Z ((G).freeEquiv s.B s.m ⟨x,hx⟩,i)) =
      (X).mu ⟨s.B,s.m,s.V,q⟩ x + D.eps • tang ((X).parent s.V x : Amb n)
        (WithLp.toLp 2 fun i => Z (⟨x,hx⟩,i))
    rw [mu_sym (F := F) (K := K) J ⟨s.B,s.m,s.V,q⟩, parent_sym (F := F) (K := K) J s]
    simp only [noiseConfigEquiv_apply]
  · rw [dite_eq_right (fun h => hx (hm.1 h)), dite_eq_right hx]
    exact withFixed_sym (F := F) (K := K) J s η x

end SigmaModel.ExpSquareSymmetry
