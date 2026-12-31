module

public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Paper.Defs.S13
public import YMFlow.Defs.Deriv

/-!
# l.separatedtest, helper: smoothness of the rooted plaquette variables (13:404)

For a family `a ↦ U(a)` of fields of a torus whose link matrices are `C^∞` in `a`, the matrices of the path
products, of the tree gauge, of the gauge transform and of the holonomies are `C^∞`, and so is
`a ↦ Z_p(U(a)) = α^{1/2} pr(U(a)^♮(p))`. Every chart `a ↦ exp(a)U` is such a family, so a smooth function of
finitely many `Z_p` is `C^∞` in the sense of the Core (`IsCk ∞`) on every finite set of links.
-/

public section

noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ} {L : ℕ+} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `a ↦ V(a) ∈ SU(N)` has `C^∞` matrix entries. -/
def SmSU (φ : E → SU N) : Prop := ContDiff ℝ ∞ fun a => ((φ a : SU N) : Matrix (Fin N) (Fin N) ℂ)

theorem SmSU.mul {φ ψ : E → SU N} (h1 : SmSU φ) (h2 : SmSU ψ) : SmSU fun a => φ a * ψ a := by
  unfold SmSU at *
  simp only [Submonoid.coe_mul]
  exact h1.mul h2

theorem SmSU.inv {φ : E → SU N} (h : SmSU φ) : SmSU fun a => (φ a)⁻¹ := by
  unfold SmSU at *
  simp only [coe_inv_SU]
  exact (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L⋆[ℝ] Matrix (Fin N) (Fin N) ℂ).toContinuousLinearMap.contDiff.comp h

theorem SmSU.const (V : SU N) : SmSU fun _ : E => V := by
  unfold SmSU
  exact contDiff_const

/-- Every link of the family is `C^∞`. -/
def SmF (Φ : E → Field (Torus L) (SU N)) : Prop := ∀ e, SmSU fun a => Φ a e

theorem smSU_segPos {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (p : Pt (Torus L)) (i : Dir) :
    ∀ k, SmSU fun a => segPos (Φ a) p i k
  | 0 => SmSU.const 1
  | k + 1 => (smSU_segPos h p i k).mul (h _)

theorem smSU_segNeg {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (p : Pt (Torus L)) (i : Dir) :
    ∀ k, SmSU fun a => segNeg (Φ a) p i k
  | 0 => SmSU.const 1
  | k + 1 => (smSU_segNeg h p i k).mul (h _).inv

theorem smSU_segProd {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (p : Pt (Torus L)) (i : Dir) (t : ℤ) :
    SmSU fun a => segProd (Φ a) p i t := by
  unfold segProd
  split_ifs
  · exact smSU_segPos h p i _
  · exact smSU_segNeg h p i _

theorem smSU_pathProd {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (o : Pt (Torus L)) (z : Pt ℤ) :
    SmSU fun a => pathProd (Φ a) o z :=
  (((smSU_segProd h _ _ _).mul (smSU_segProd h _ _ _)).mul (smSU_segProd h _ _ _)).mul
    (smSU_segProd h _ _ _)

theorem smSU_treeGauge {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (o : Pt (Torus L)) (R : ℕ)
    (x : Pt (Torus L)) : SmSU fun a => torusTreeGauge o R (Φ a) x := by
  unfold torusTreeGauge
  dsimp only
  split_ifs
  · exact smSU_pathProd h o _
  · exact SmSU.const 1

theorem smF_rootedField {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (o : Pt (Torus L)) (R : ℕ) :
    SmF fun a => rootedField o R (Φ a) := fun e =>
  ((smSU_treeGauge h o R e.1).mul (h e)).mul (smSU_treeGauge h o R e.tgt).inv

theorem smSU_hol {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (p : Plaq (Torus L)) :
    SmSU fun a => hol (Φ a) p :=
  (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

/-- `a ↦ Z_p(U(a))` is `C^∞`. -/
theorem contDiff_rootedPlaq {Φ : E → Field (Torus L) (SU N)} (h : SmF Φ) (α : ℝ) (o : Pt (Torus L)) (R : ℕ)
    (p : Plaq (Torus L)) : ContDiff ℝ ∞ fun a => rootedPlaq α o R (Φ a) p := by
  unfold rootedPlaq
  have h0 := smSU_hol (smF_rootedField h o R) p
  unfold SmSU at h0
  have h1 := (skewL N).contDiff.comp h0
  exact (contDiff_const (c := Real.sqrt α)).smul h1

/-- The chart `a ↦ exp(a)U` on the links of `X` is a smooth family. -/
theorem smF_chart (X : Finset (Link (Torus L))) (U : Field (Torus L) (SU N)) :
    SmF fun a : X → Lie N => expMul (extendZero X a) U := by
  intro e
  unfold SmSU expMul
  simp only [Submonoid.coe_mul]
  refine ContDiff.mul (contDiff_expSU_mat ?_) contDiff_const
  unfold extendZero
  split_ifs with he
  · exact contDiff_apply ℝ (Lie N) (⟨e, he⟩ : X)
  · exact contDiff_const

/-- A function which is `C^∞` along every smooth family of fields is `IsCk ∞` on every finite set. -/
theorem isCk_of_smooth {F : Field (Torus L) (SU N) → ℝ}
    (h : ∀ (X : Finset (Link (Torus L))) (Φ : (X → Lie N) → Field (Torus L) (SU N)), SmF Φ →
      ContDiff ℝ ∞ fun a => F (Φ a))
    (X : Finset (Link (Torus L))) : IsCk ∞ F X :=
  fun U => (h X _ (smF_chart X U)).contDiffAt

end YMFlow.M456.Proofs.SeparatedTest
