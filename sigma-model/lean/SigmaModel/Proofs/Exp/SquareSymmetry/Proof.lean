module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Factors
public import SigmaModel.Proofs.Exp.SquareSymmetry.Sampling
public import SigmaModel.Proofs.Exp.SquareSymmetry.IntegralBase

/-! WeightSquareSymmetry (L1092–L1093, L1471, L1481–L1486, L1752). -/

public section

open scoped Matrix Classical
open MeasureTheory

namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}

local notation "X" => PlaneStep D F K
variable (J : SquareData D h) (C : Finset (StepLabel Lattice Lattice))
include J

private theorem sampledIntegrand_sym (hFK : IsSymmetricPair D.sym F K)
    (s : StepState n Lattice Lattice) (σ : (X).drawn s.B s.m → Option D.g.block)
    (η : Config ((X).fixed s.B s.m) n) (Z : (X).free s.B s.m × Fin n → ℝ) :
    let s' := pushState D.g h s
    (X).integrand s'.B (C.image (symLabel D.g h)) s'.V
      ((X).choice s'.B s'.m (choiceEquiv J s σ))
      ((X).sample s'.B s'.m s'.V (fixedConfigEquiv J s η) (noiseConfigEquiv J s Z)) =
      (X).integrand s.B C s.V ((X).choice s.B s.m σ) ((X).sample s.B s.m s.V η Z) := by
  dsimp only
  let s' := pushState D.g h s
  let A := (X).choice s.B s.m σ
  let q := (X).sample s.B s.m s.V η Z
  have hA : (X).choice s'.B s'.m (choiceEquiv J s σ) = pushChoice D.g h A := by
    funext y
    obtain ⟨Y,rfl⟩ := (coarseSite h).surjective y
    change (X).choice s'.B s'.m (choiceEquiv J s σ) (symMap h Y) = _
    simpa only [pushChoice,Equiv.symm_apply_apply] using choice_sym J s σ Y
  have hq : (X).sample s'.B s'.m s'.V (fixedConfigEquiv J s η) (noiseConfigEquiv J s Z) =
      q ∘ (fineSite D.g h).symm := by
    funext x
    obtain ⟨y,rfl⟩ := (fineSite D.g h).surjective x
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact sample_sym (F := F) (K := K) J s η Z y
  rw [hA,hq]
  exact integrand_sym J hFK C s.B s.V q A

theorem weightIn_sym (hn : 0 < n) (hFK : IsSymmetricPair D.sym F K)
    (B : Finset Lattice) (V : Config Lattice n) :
    (X).weightIn (regionMap h B) (C.image (symLabel D.g h))
      (V ∘ (coarseSite h).symm) = (X).weightIn B C V :=
  weightIn_relabel J C hn (sampledIntegrand_sym J C hFK) B V

theorem weight_symmetry (hn : 0 < n) (hFK : IsSymmetricPair D.sym F K)
    (V : Config Lattice n) :
    (X).selections.weight (C.image (symLabel D.g h)) V =
      (X).selections.weight C (fun Y => V (symMap h Y)) := by
  change (X).weightIn (Bg.Polymer.supportUnion (X).supp (C.image (symLabel D.g h))) _ V =
    (X).weightIn (Bg.Polymer.supportUnion (X).supp C) C (fun Y => V (symMap h Y))
  rw [supportUnion_sym X h rfl rfl J.lawful J.compatible]
  have hv : (fun Y => V (symMap h Y)) ∘ (coarseSite h).symm = V := by
    funext Y
    exact congrArg V ((coarseSite h).apply_symm_apply Y)
  simpa only [hv] using weightIn_sym (F := F) (K := K) J C hn hFK _
    (fun Y => V (symMap h Y))

end SigmaModel.ExpSquareSymmetry

namespace SigmaModel

private theorem weightSquareSymmetry_core : WeightSquareSymmetry.Stmt := by
  intro n Cl hn hCl
  unfold Uniformly
  refine ⟨0,1,1,?_⟩
  intro L hL σ a
  refine ⟨1,le_rfl,fun W _ => ⟨1,le_rfl,fun Kc _ => ⟨1,le_rfl,?_⟩⟩⟩
  intro P hP
  refine ⟨1,?_⟩
  intro H hH k hk D hD 𝕜 _ X r δ κ hData hR hT hT' hFK C h hh
  rcases X with ⟨D',T,T',F,K⟩
  change D' = D at hData
  change T = Periods.plane at hT
  change T' = Periods.plane at hT'
  subst D'
  subst T
  subst T'
  let J := ExpSquareSymmetry.SquareData.of_regular hD h hh
  refine ⟨ExpSquareSymmetry.valid_sym _ h rfl C, fun hc => ⟨?_,?_⟩⟩
  · intro l hl o
    constructor
    · ext x
      rw [ExpSquareSymmetry.supp_sym _ h rfl rfl J.lawful J.compatible l]
      simp only [Finset.mem_image]
    · exact ExpSquareSymmetry.anchor_sym _ h rfl rfl J.lawful J.compatible l o
  · exact ExpSquareSymmetry.weight_symmetry (F := F) (K := K) J C (by omega) hFK

theorem WeightSquareSymmetry.proof : WeightSquareSymmetry.Stmt := weightSquareSymmetry_core

end SigmaModel
