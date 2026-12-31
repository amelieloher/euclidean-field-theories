module

public import SigmaModel.Proofs.Exp.SquareSymmetry.SamplingBase
public import SigmaModel.Proofs.Exp.SquareSymmetry.Guard
public import SigmaModel.Proofs.Exp.Translation.IntegralReindex

/-! Weight integrals under the square action (L1481–L1486, L1752). -/

public section

open scoped Matrix Classical
open MeasureTheory
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep sumIntegral_reindex univ_reindex)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}

local notation "X" => PlaneStep D F K
variable (J : SquareData D h) (C : Finset (StepLabel Lattice Lattice))
include J

theorem weightIn_relabel (hn : 0 < n)
    (hI : ∀ (s : StepState n Lattice Lattice)
      (σ : (X).drawn s.B s.m → Option D.g.block) (η : Config ((X).fixed s.B s.m) n)
      (Z : (X).free s.B s.m × Fin n → ℝ),
      let s' := pushState D.g h s
      (X).integrand s'.B (C.image (symLabel D.g h)) s'.V
        ((X).choice s'.B s'.m (choiceEquiv J s σ))
        ((X).sample s'.B s'.m s'.V (fixedConfigEquiv J s η) (noiseConfigEquiv J s Z)) =
        (X).integrand s.B C s.V ((X).choice s.B s.m σ) ((X).sample s.B s.m s.V η Z))
    (B : Finset Lattice) (V : Config Lattice n) :
    (X).weightIn (regionMap h B) (C.image (symLabel D.g h))
      (V ∘ (coarseSite h).symm) = (X).weightIn B C V := by
  classical
  have hg : (X).GoodOutput (C.image (symLabel D.g h)) (V ∘ (coarseSite h).symm) ↔
      (X).GoodOutput C V := by
    have hh := goodOutput_sym X h rfl rfl J.lawful J.compatible C
      (V ∘ (coarseSite h).symm)
    have hv : (fun Y => (V ∘ (coarseSite h).symm) (symMap h Y)) = V :=
      funext fun Y => congrArg V ((coarseSite h).symm_apply_apply Y)
    rwa [hv] at hh
  unfold StepOn.weightIn
  rw [hg]
  by_cases hgood : (X).GoodOutput C V
  · rw [ite_eq_left hgood,ite_eq_left hgood,pattern_sym]
    let s : StepState n Lattice Lattice := ⟨B,StepOn.patternOf C,V,(X).parent V⟩
    let s' := pushState D.g h s
    let f : ((X).drawn s.B s.m → Option D.g.block) → Config ((X).fixed s.B s.m) n →
        ((X).free s.B s.m × Fin n → ℝ) → 𝕜 :=
      fun σ η Z => (X).integrand B C V ((X).choice s.B s.m σ) ((X).sample s.B s.m V η Z)
    let g : ((X).drawn s'.B s'.m → Option D.g.block) → Config ((X).fixed s'.B s'.m) n →
        ((X).free s'.B s'.m × Fin n → ℝ) → 𝕜 :=
      fun σ η Z => (X).integrand s'.B (C.image (symLabel D.g h)) s'.V
        ((X).choice s'.B s'.m σ) ((X).sample s'.B s'.m s'.V η Z)
    let e := choiceEquiv (F := F) (K := K) J s
    let u := fixedConfigEquiv (F := F) (K := K) J s
    let v := noiseConfigEquiv (F := F) (K := K) J s
    have heq : ∀ σ η Z, g (e σ) (u η) (v Z) = f σ η Z := hI s
    have ht := sumIntegral_reindex e u v _ _ _ _
      (fixedConfig_law (F := F) (K := K) J s hn)
      (noiseConfig_law (F := F) (K := K) J s) f g heq
    calc
      _ = (∑ σ, ∫ η, ∫ Z, g σ η Z ∂((X).noise n s'.B s'.m)
          ∂productUnif ((X).fixed s'.B s'.m) n) := by
        apply Finset.sum_congr
        · exact univ_reindex
        · intro σ _
          rfl
      _ = (∑ σ, ∫ η, ∫ Z, f σ η Z ∂((X).noise n s.B s.m)
          ∂productUnif ((X).fixed s.B s.m) n) := ht
      _ = _ := by
        apply Finset.sum_congr
        · exact univ_reindex
        · intro σ _
          rfl
  · rw [ite_eq_right hgood,ite_eq_right hgood]

end SigmaModel.ExpSquareSymmetry
