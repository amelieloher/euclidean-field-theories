module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Translating a local function (Statement 6.1)

For a function `f` of the links of `Y`, `f ∘ θ_x` depends on the links `Y + x`, is smooth when `f` is,
and is gauge invariant when `f` is (note:1310, the terms `a'_Y ∘ θ_x` of the cover sum).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KForm

variable {N : ℕ}

/-- Composition with a bijection of the index sets, an isometry of the sup norms. -/
def piIso {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β) :
    (β → Lie N) ≃ₗᵢ[ℝ] (α → Lie N) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ (Lie N) σ
  norm_map' b := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      exact norm_le_pi_norm b (σ i)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      have := norm_le_pi_norm (fun i => b (σ i)) (σ.symm j)
      change ‖b j‖ ≤ ‖fun i => b (σ i)‖
      simpa using this

theorem piIso_apply {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β) (b : β → Lie N) (i : α) :
    piIso σ b i = b (σ i) := rfl

/-- The bijection `Y → Y + x`. -/
def shiftEquiv (x : Pt ℤ) (Y : Finset (Link ℤ)) : Y ≃ shiftLinks x Y :=
  Equiv.ofBijective
    (fun e => ⟨(e.1.1 + x, e.1.2), Finset.mem_image.2 ⟨e.1, e.2, rfl⟩⟩)
    ⟨fun e e' h => by
      have h1 := congrArg Subtype.val h
      simp only [Prod.mk.injEq, add_left_inj] at h1
      exact Subtype.ext (Prod.ext h1.1 h1.2),
     fun y => by
      obtain ⟨e, he, hy⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨e, he⟩, Subtype.ext hy⟩⟩

theorem extendZero_shift (x : Pt ℤ) (Y : Finset (Link ℤ)) (b : shiftLinks x Y → Lie N) :
    translate x (extendZero (shiftLinks x Y) b) = extendZero Y (piIso (shiftEquiv x Y) b) := by
  funext e
  by_cases he : e ∈ Y
  · have : ((e.1 + x, e.2) : Link ℤ) ∈ shiftLinks x Y :=
      Finset.mem_image.2 ⟨e, he, rfl⟩
    simp only [translate, extendZero, this, he, dite_true, piIso_apply]
    rfl
  · have : ((e.1 + x, e.2) : Link ℤ) ∉ shiftLinks x Y := by
      intro h
      obtain ⟨e', he', h'⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq, add_left_inj] at h'
      exact he (by rwa [Prod.ext h'.1 h'.2] at he')
    simp [translate, extendZero, this, he]

/-- The chart of `f ∘ θ_x` on `Y + x` is the chart of `f` composed with the isometry. -/
theorem chart_shift (f : Field ℤ (SU N) → ℝ) (x : Pt ℤ) (Y : Finset (Link ℤ))
    (U : Field ℤ (SU N)) :
    chart (fun V => f (translate x V)) (shiftLinks x Y) U =
      chart f Y (translate x U) ∘ piIso (shiftEquiv x Y) := by
  funext b
  simp only [chart, Function.comp_apply]
  rw [show translate x (expMul (extendZero (shiftLinks x Y) b) U) =
    expMul (translate x (extendZero (shiftLinks x Y) b)) (translate x U) from rfl,
    extendZero_shift]

theorem isCk_shift {k : WithTop ℕ∞} {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hf : IsCk k f Y) (x : Pt ℤ) : IsCk k (fun V => f (translate x V)) (shiftLinks x Y) := by
  intro U
  rw [chart_shift]
  have h := hf (translate x U)
  have h0 : (piIso (N := N) (shiftEquiv x Y)) (0 : shiftLinks x Y → Lie N) = 0 := map_zero _
  have h' : ContDiffAt ℝ k (chart f Y (translate x U)) (piIso (shiftEquiv x Y) 0) := by
    rw [h0]; exact h
  exact h'.comp 0 (piIso (shiftEquiv x Y)).contDiff.contDiffAt

theorem dependsOn_shift {f : Field ℤ (SU N) → ℝ} {Y : Finset (Link ℤ)}
    (hf : DependsOn f (Y : Set (Link ℤ))) (x : Pt ℤ) :
    DependsOn (fun V => f (translate x V)) (shiftLinks x Y : Set (Link ℤ)) := by
  intro U U' h
  refine hf _ _ fun e he => h _ ?_
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, he, rfl⟩)

theorem gaugeInv_shift {f : Field ℤ (SU N) → ℝ} (hf : GaugeInv f) (x : Pt ℤ) :
    GaugeInv (fun V => f (translate x V)) := by
  intro g U
  have : translate x (gaugeAct g U) = gaugeAct (fun p => g (p + x)) (translate x U) := by
    funext e
    simp only [translate, gaugeAct, Link.tgt, add_right_comm]
  show f (translate x (gaugeAct g U)) = f (translate x U)
  rw [this]
  exact hf _ _

end YMFlow.M1.KForm
