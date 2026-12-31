module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionWick

/-!
# Correction diagram formulas for `DriftMapRegularity`

L2257–2270 and L2300. The quartic moment gives the first correction.
The sextic moment and the joined pairs of quartic vertices give the second.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace SigmaModel.DriftMapRegularity

noncomputable section

def tangentCovariance {X : Type} (d : ℕ) (C : Matrix X X ℝ) :
    Matrix (X × Fin d) (X × Fin d) ℝ :=
  fun i j => if i.2 = j.2 then C i.1 j.1 else 0

theorem gaussian_terms_by_vertices {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] {d : ℕ}
    (ω : J → ℝ) (hω : ∑ j, ω j = 1) (site : Y × J ≃ X) (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w)
    (C : Matrix X X ℝ) (base : X) (v : Y → Amb d) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site (y, j) = x then ω j else 0
    let S := tangentCovariance d C
    let A₄ := actionWickVertex (d := d) (m := 4) (k := 1) site (C * Qᵀ) base
    let A₆ := actionWickVertex (d := d) (m := 6) (k := 2) site (C * Qᵀ) base
    let c₄ := actionWickCoeff (k := 1) ω site T.F (1 / 24) (-(1 / 2))
    let c₆ := actionWickCoeff (k := 2) ω site T.G (1 / 720) (-(1 / 4))
    driftGaussianTerms Q T C v =
      (vertexFamilyMean S A₄ c₄ v,
        vertexFamilyMean S A₆ c₆ v - vertexFamilyVariance S A₄ c₄ v / 2) := by
  intro Q S A₄ A₆ c₄ c₆
  let P := C * Qᵀ
  let R (η : X × Fin d → ℝ) := driftActionTerms Q T
    (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun i => η (x, i))) v
  let μ := Bg.gaussianCoords 0 S
  let u₄ := vertexFamilyEval A₄ c₄ v
  let u₆ := vertexFamilyEval A₆ c₆ v
  have h₄ (η : X × Fin d → ℝ) : (R η).1 = u₄ η :=
    congrArg Prod.fst (vertex_family_action ω hω site T hF hG P base v η)
  have h₆ (η : X × Fin d → ℝ) : (R η).2 = u₆ η :=
    congrArg Prod.snd (vertex_family_action ω hω site T hF hG P base v η)
  change ((∫ z, (R z).1 ∂μ),
    (∫ z, (R z).2 ∂μ) - (∫ z, ((R z).1 - ∫ y, (R y).1 ∂μ) ^ 2 ∂μ) / 2) = _
  simp only [h₄, h₆]
  rfl

theorem corrections_wick_diagrams {J X Y : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {d m : ℕ}
    (ω : J → ℝ) (hω : ∑ j, ω j = 1) (site : Y × J ≃ X) (T : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w)
    (base : X) (I : Fin m → Y) (w : Fin m → Amb d) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site (y, j) = x then ω j else 0
    let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
    let S := tangentCovariance d C
    let A₄ := actionWickVertex (d := d) (m := 4) (k := 1) site (C * Qᵀ) base
    let A₆ := actionWickVertex (d := d) (m := 6) (k := 2) site (C * Qᵀ) base
    let c₄ := actionWickCoeff (k := 1) ω site T.F (1 / 24) (-(1 / 2))
    let c₆ := actionWickCoeff (k := 2) ω site T.G (1 / 720) (-(1 / 4))
    let D := driftFiniteCorrections Q T m
    let e := fun i => Pi.single (I i) (w i)
    S.PosSemidef →
      (D.1 I w, D.2 I w) =
        (∑ a, c₄ a * (A₄ a).momentJet S e,
          (∑ a, c₆ a * (A₆ a).momentJet S e) -
            (∑ a, ∑ b, (c₄ a * c₄ b) * (A₄ a).covarianceJet S (A₄ b) e) / 2) := by
  intro Q C S A₄ A₆ c₄ c₆ D e hS
  let f₄ := vertexFamilyMean S A₄ c₄
  let f₆ := vertexFamilyMean S A₆ c₆
  let V := vertexFamilyVariance S A₄ c₄
  have he (v : Y → Amb d) : driftGaussianTerms Q T C v = (f₄ v, f₆ v - V v / 2) :=
    gaussian_terms_by_vertices ω hω site T hF hG C base v
  have h₄ : (fun v => (driftGaussianTerms Q T C v).1) = f₄ :=
    funext fun v => congrArg Prod.fst (he v)
  have h₆ : (fun v => (driftGaussianTerms Q T C v).2) = fun v => f₆ v - V v / 2 :=
    funext fun v => congrArg Prod.snd (he v)
  change (iteratedFDeriv ℝ m (fun v => (driftGaussianTerms Q T C v).1) 0 e,
    iteratedFDeriv ℝ m (fun v => (driftGaussianTerms Q T C v).2) 0 e) = _
  rw [h₄, h₆, vertex_family_mean_jet S hS A₄ c₄]
  have hF₆ : ContDiffAt ℝ m f₆ 0 := (vertexFamilyMean_smooth S hS A₆ c₆ m).contDiffAt
  have hV : ContDiffAt ℝ m V 0 := (vertexFamilyVariance_smooth S hS A₄ c₄ m).contDiffAt
  have hV₂ : ContDiffAt ℝ m (fun v => (1 / 2 : ℝ) • V v) 0 := hV.const_smul _
  have he₂ : (fun v => f₆ v - V v / 2) = f₆ - fun v => (1 / 2 : ℝ) • V v := by
    funext v
    simp [div_eq_inv_mul, smul_eq_mul]
  rw [he₂, iteratedFDeriv_sub_apply hF₆ hV₂, iteratedFDeriv_const_smul_apply' hV]
  simp only [sub_apply, smul_apply, smul_eq_mul, div_eq_inv_mul, mul_one]
  dsimp only [f₆, V]
  rw [vertex_family_mean_jet S hS A₆ c₆, vertex_family_variance_jet S hS A₄ c₄]

end

end SigmaModel.DriftMapRegularity
