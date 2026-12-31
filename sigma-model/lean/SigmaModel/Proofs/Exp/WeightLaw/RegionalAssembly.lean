module

public import SigmaModel.Proofs.Exp.WeightLaw.LawParameters
public import SigmaModel.Proofs.Exp.WeightLaw.SelectionUniform
public import SigmaModel.Proofs.Exp.WeightLaw.CoefficientUniform
public import SigmaModel.Proofs.Exp.TransferBound.Windows

/-! Fixed-region assembly of the uniform law comparison, L7073–7092. -/

public section

namespace SigmaModel.WeightLaw

open Classical DensityTransferBound ExpRegion
open scoped Matrix

/-- The regional constants can be selected before either regular step or either input family. -/
theorem regional_assembly (p : LawParameters) (K Kl Km Kp r₀ c C₀ D a : ℝ) (m : ℕ)
    (h : LawInputs p K Kl Km Kp r₀ m) (hc : 0 < c) (_hD : 0 < D) (ha : 0 ≤ a)
    (hd : ∀ (G : Type) [AddCommGroup G] (T : Periods G), IsSiteDist T.dist D)
    (hwin : ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G) (P : G → G → ℝ)
      (r : ℝ), r₀ ≤ r → IsWindowPrecision P T.dist Kp⁻¹ Kp Kp⁻¹ r → ∀ E : Finset G,
      (∀ x y, |windowCov P T.dist E r 0 x y| ≤ C₀) ∧
      ∀ f : G → ℝ, c * ∑ x ∈ E, f x^2 ≤
        ∑ x ∈ E, ∑ y ∈ E, f x*windowCov P T.dist E r 0 x y*f y)
    (G G' : Type) [AddCommGroup G] [AddCommGroup G']
    (g : StepGrid) (T : Periods G) (T' : Periods G') (C : Finset (StepLabel G G'))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ t : ℝ, 0 < t ∧ ∀ X X' : StepData, X.g = g → p.Regular X → p.Regular X' →
      X.IsNear X' a p.σ t → ∀ (𝕜 : Type) [RCLike 𝕜]
      (F : TermFamily 𝕜 p.n G) (Kf : WeightFamily 𝕜 p.n G) (δ κ : ℝ),
      let Y : StepOn 𝕜 p.n G G' := ⟨X,T,T',F,Kf⟩
      let Y' : StepOn 𝕜 p.n G G' := ⟨X',T,T',F,Kf⟩
      Y.IsRegular 8 K δ κ true → Y'.IsRegular 8 K δ κ true →
      SelectionDifferenceLe Y C (Y.selections.weight C) (Y.weightWith Y' C) τ := by
  classical
  let : NeZero p.n := ⟨by have := h.n; omega⟩
  by_cases hex : ∃ X : StepData, X.g = g ∧ p.Regular X
  · obtain ⟨Xbase,hbase,hBase⟩ := hex
    let X₀ : StepOn ℝ p.n G G' := ⟨Xbase,T,T',0,0⟩
    let B := X₀.selections.support C
    let m₀ := StepOn.patternOf C
    let bmax := max 1 (2*stepH p.n p.L p.H p.k)
    let g₀ := (√bmax)⁻¹
    have hbmax : 1 ≤ bmax := le_max_left _ _
    have hg₀ : 0 < g₀ := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hbmax))
    have hgrid : X₀.g.IsLawful := (h.scales Xbase hBase).read.grid
    obtain ⟨γ,Kb,hγ,hγ₁,hKb,hCoeff⟩ := coefficient_uniform X₀ B m₀ p.Cl h.classValid
      hgrid Kp D c C₀ r₀ h.precision hc (hd G T) (fun T P r hr hp E => hwin T P r hr hp E)
    obtain ⟨M,hM,hTest⟩ := test_uniform X₀ C Kb Kp D bmax p.W p.Kc Km hKb h.precision
      hbmax (zero_lt_one.trans_le h.W) (zero_lt_one.trans_le h.cutoff) h.marked
      (by have := h.n; omega)
    obtain ⟨e,he,he' ,hSel⟩ := selection_uniform X₀ C Kb γ g₀ 1 M τ hKb hγ hγ₁
      hg₀ zero_lt_one hM hτ
    obtain ⟨t,ht,hcomp⟩ := hCoeff e he
    refine ⟨t,ht,?_⟩
    intro X X' hg hX hX' hNear 𝕜 _ F Kf δ κ Y Y' hReg hReg'
    obtain ⟨O',S',a',hEq⟩ : ∃ O' S' a', X' = {X with O := O', S := S', poly := a'} :=
      ⟨X'.O,X'.S,X'.poly,hNear.same⟩
    subst X'
    have hgeo : SameGeometry Y X₀ := same_geometry_of_regular p Y X₀ hX hBase
      (hg.trans hbase.symm) rfl rfl
    have hS := h.scales X hX
    have hS' := h.scales Y'.toStepData hX'
    have hb : Y.b ≤ bmax := hX.strength.2.trans (le_max_right _ _)
    have hInner := inner_scales_of_regular p Y hX hS h.cutoff hReg.coarse bmax hbmax hb
    have hPX := h.window X hX G G' T T' hReg.coarse
    have hPY := h.window Y'.toStepData hX' G G' T T' hReg'.coarse
    have hLaw := hcomp 𝕜 Y O' S' a' hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks
      hX hX' hNear ha hReg.coarse hS.window hPX hPY
    obtain ⟨ε,κ₀,C₁,hSX,hO,_⟩ := hX.kernels
    obtain ⟨ε',κ₀',C₁',hSY,hO',_⟩ := hX'.kernels
    have hc₀ : Y.S.c₀ = p.Cl.c₀ := by rw [show Y.S = X.S from rfl,hSX]; rfl
    have hd₀ : Y.S.dStar = p.Cl.d := by rw [show Y.S = X.S from rfl,hSX]; rfl
    have hc₀' : S'.c₀ = p.Cl.c₀ := by
      change Y'.S.c₀ = p.Cl.c₀
      rw [hSY]
      rfl
    have hPplane := h.window X hX Lattice Lattice Periods.plane Periods.plane
      (by
        intro x
        change x = 0 ↔ ∃ Y, Y = 0 ∧ x = X.g.mat *ᵥ Y
        simp)
    have hTest' := hTest 𝕜 Y hgeo r₀ hS hLaw.entries ⟨p.Cl.A,hO.grid⟩
      (by rw [hc₀]; linarith [h.classValid.d_pos,h.classValid.d_lt])
      (by rw [hd₀]; exact h.classValid.d_pos.le)
      (by rw [hc₀,hd₀]; linarith [h.classValid.d_pos,h.classValid.d_lt])
      hX.scaleW hX.scaleK hb hX.sym (hd G T) (hd Lattice Periods.plane) hPX hPplane
      m Kl δ κ K hReg h.kind (h.small X hX) (h.kinds 𝕜 G G' Y hX δ κ hReg)
      (h.marks 𝕜 G G' Y hX δ κ hReg)
    exact hSel 𝕜 X O' S' a' T T' F Kf hgeo hInner (hc₀.trans hc₀'.symm)
      hLaw hTest' r₀ hS hS' δ κ hReg.smooth hReg.cover
  · refine ⟨1,zero_lt_one,?_⟩
    intro X X' hg hX
    exact (hex ⟨X,hg,hX⟩).elim

end SigmaModel.WeightLaw

