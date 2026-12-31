module

public import YMFlow.M1.Proofs.Sbar.LiftGeom
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Taylor.Taylor09

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

/-- The index set of the family: pairs `(σ, X)` with `X` retained and non empty. -/
def idx (L : ℕ+) (α : ℝ) : Finset (PointSym × Finset (Link (Torus L))) :=
  Finset.univ.filter fun p => Lib.OneStep.Ret L α p.2 ∧ p.2.Nonempty

/-- The place `σ·X̃` of the pair `p = (σ, X)`. -/
def key (p : PointSym × Finset (Link (Torus L))) : Finset (Link ℤ) := p.1.imageSet (liftSet p.2)

/-- The term `ẽ_X(V^σ)` of the pair `p = (σ, X)`. -/
def tm (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ)
    (p : PointSym × Finset (Link (Torus L))) (V : Field ℤ (SU N)) : ℝ :=
  et E p.2 ((p.1.toSym : Sym ℤ).pull V)

/-- The family `ē_Y(V) = (384 L⁴)⁻¹ Σ_σ Σ_{X retained, ≠ ∅: σ·X̃ = Y} ẽ_X(V^σ)`. -/
def eY (E : Finset (Link (Torus L)) → Field (Torus L) (SU N) → ℝ) (α : ℝ) (Y : Finset (Link ℤ))
    (V : Field ℤ (SU N)) : ℝ :=
  Lib.OneStep.fac L * ∑ p ∈ (idx L α).filter (fun p => key p = Y), tm E p V

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tm_dependsOn {p : PointSym × Finset (Link (Torus L))} :
    DependsOn (tm d.E p) ((key p : Finset (Link ℤ)) : Set (Link ℤ)) :=
  PointSym.pull_dependsOn p.1 (et_dependsOn d.E p.2 (d.E_dep p.2))

theorem tm_isCk {p : PointSym × Finset (Link (Torus L))} :
    IsCk 6 (tm d.E p) (key p) := by
  have := Lib.Taylor.isCk_pull' (p.1.toSym : Sym ℤ) (et_dependsOn d.E p.2 (d.E_dep p.2))
    (et_isCk d.E p.2 (d.E_dep p.2) (d.E_smooth p.2))
  exact this

theorem tm_gauge {p : PointSym × Finset (Link (Torus L))} (hp : p ∈ idx L α)
    (hL4 : 4 ≤ (L : ℕ)) : GaugeInv (tm d.E p) := by
  intro g V
  unfold tm
  rw [Lib.LatticeSym.pull_gaugeAct, et_gauge d p.2 (Finset.mem_filter.1 hp).2.2 (Finset.mem_filter.1 hp).2.1.2 hL4]

theorem tm_one {p : PointSym × Finset (Link (Torus L))} : tm d.E p 1 = 0 := by
  unfold tm
  rw [Lib.LatticeSym.pull_one']
  exact d.E_flat p.2

theorem eY_dependsOn (Y : Finset (Link ℤ)) : DependsOn (eY d.E α Y) (Y : Set (Link ℤ)) := by
  intro U U' h
  unfold eY
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hk : key p = Y := (Finset.mem_filter.1 hp).2
  have := tm_dependsOn d (p := p)
  rw [hk] at this
  exact this U U' h

theorem eY_isCk (Y : Finset (Link ℤ)) : IsCk 6 (eY d.E α Y) Y := by
  intro U
  have h : chart (eY d.E α Y) Y U = fun a => Lib.OneStep.fac L * ∑ p ∈ (idx L α).filter (fun p => key p = Y),
      chart (tm d.E p) Y U a := by
    funext a
    simp [chart, eY]
  rw [h]
  refine contDiffAt_const.mul (ContDiffAt.sum fun p hp => ?_)
  have hk : key p = Y := (Finset.mem_filter.1 hp).2
  have := tm_isCk d (p := p)
  rw [hk] at this
  exact this U

theorem eY_gauge (hL4 : 4 ≤ (L : ℕ)) (Y : Finset (Link ℤ)) : GaugeInv (eY d.E α Y) := by
  intro g U
  unfold eY
  congr 1
  exact Finset.sum_congr rfl fun p hp => tm_gauge d (Finset.mem_filter.1 hp).1 hL4 g U

theorem eY_flat (Y : Finset (Link ℤ)) : eY d.E α Y 1 = 0 := by
  unfold eY
  simp [tm_one d]

theorem eY_support (Y : Finset (Link ℤ)) (hY : Real.log α ^ 5 + 2 < (dOrigin Y : ℝ)) :
    eY d.E α Y = 0 := by
  funext V
  unfold eY
  rw [Finset.sum_eq_zero, mul_zero]
  · rfl
  intro p hp
  exfalso
  obtain ⟨hp1, hk⟩ := Finset.mem_filter.1 hp
  obtain ⟨-, ⟨hr1, hr2⟩, hne⟩ := Finset.mem_filter.1 hp1
  have h1 := Lib.LatticeSym.dOrigin_imageSet_le p.1 (liftSet p.2)
  have h2 := dOrigin_liftSet_le hne hr2
  have h3 : dOrigin Y ≤ sdiam p.2 + 1 := by
    rw [← hk]
    exact h1.trans (by unfold key at *; omega)
  have h4 : (dOrigin Y : ℝ) ≤ sdiam p.2 + 1 := by exact_mod_cast h3
  linarith

end

end YMFlow.M1.Sbar
