module

public import SigmaModel.Defs.Compact.Energy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness on the guarded moving tangent ball, P2:L997–1005, L1033–1047
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Filter Set
open scoped Topology

/-- Radial normalization fixes a unit spin. -/
theorem hat_coe {n : ℕ} (q : Sph n) : hat (q : Amb n) = q := by
  simp [hat]

theorem normalizedExtension_coe {X E : Type*} [Zero E] {n : ℕ}
    (U : Config X n → E) (q : Config X n) :
    normalizedExtension U (fun x => (q x : Amb n)) = U q := by
  have hn (x : X) : (q x : Amb n) ≠ 0 := by
    have h : ‖(q x : Amb n)‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  rw [normalizedExtension, dite_eq_left hn]
  congr 1
  funext x
  exact Subtype.ext (hat_coe (q x))

theorem hat_smooth {n : ℕ} {v : Amb n} (hv : v ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) hat v := by
  unfold hat
  exact ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem ambientChart_open {R n : ℕ} [NeZero R] (τ : ℝ) :
    IsOpen (ambientChart (chart τ : Set (Config (Site R R) n))) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  obtain ⟨hn, hc⟩ := hv
  have hp (x : Site R R) :
      ContinuousAt (fun w : Site R R → Amb n => hat (w x)) v :=
    (hat_smooth (hn x)).continuousAt.comp (f := fun w : Site R R → Amb n => w x)
      (continuous_apply x).continuousAt
  have hnon : ∀ᶠ w : Site R R → Amb n in 𝓝 v, ∀ x, w x ≠ 0 := by
    rw [Filter.eventually_all]
    intro x
    exact (continuous_apply x).continuousAt.eventually_ne (hn x)
  have hchord : ∀ᶠ w : Site R R → Amb n in 𝓝 v,
      ∀ e : Bond R, ‖hat (w e.1) - hat (w e.tip)‖ < τ := by
    rw [Filter.eventually_all]
    intro e
    have h := hc e
    exact ((hp e.1).sub (hp e.tip)).norm.eventually_lt continuousAt_const h
  filter_upwards [hnon, hchord] with w hw hc'
  exact ⟨hw, hc'⟩

theorem graph_norm {n : ℕ} (e : Sph n) (z : Bg.SpinTangent e) (hz : ‖z‖ < 1) :
    ‖Bg.spinGraphChart e z‖ = 1 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have ht : inner ℝ (e : Amb n) (z : Amb n) = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property)
  have hs : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖Bg.spinGraphChart e z‖ ^ 2 = 1 := by
    rw [Bg.spinGraphChart, norm_add_sq_real, real_inner_smul_left, ht, mul_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), he, mul_one,
      Real.sq_sqrt hs]
    change 1 - ‖z‖ ^ 2 + 2 * 0 + ‖z‖ ^ 2 = 1
    ring
  nlinarith [norm_nonneg (Bg.spinGraphChart e z)]

theorem graph_smooth {X : Type*} [Fintype X] {n : ℕ} {T : Config X n}
    {z : TangentCoords T} (hz : ∀ x, ‖z x‖ < 1) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (movingChart (T := T)) z := by
  apply contDiffAt_pi.mpr
  intro x
  let p : TangentCoords T →L[ℝ] Bg.SpinTangent (T x) := ContinuousLinearMap.proj x
  have hc : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T => w x) z := p.contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T => ‖w x‖ ^ 2) z := hc.norm_sq ℝ
  have hpos : 0 < 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x), hz x]
  have hs : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T => Real.sqrt (1 - ‖w x‖ ^ 2)) z :=
    (contDiffAt_const.sub hnorm).sqrt (ne_of_gt hpos)
  exact (hs.smul contDiffAt_const).add
    (((Bg.SpinTangent (T x)).subtypeL.contDiff.contDiffAt).comp z hc)

theorem normalized_add {X : Type*} {n : ℕ} (U V : Config X n → ℝ) :
    normalizedExtension (fun q => U q + V q) =
      fun p => normalizedExtension U p + normalizedExtension V p := by
  funext p
  by_cases h : ∀ x, p x ≠ 0
  · simp [normalizedExtension, h]
  · simp [normalizedExtension, h]

/-- Smoothness of the normalized noise energy at positive block means. -/
theorem noise_smooth (g : Grid) (φ : ℝ → ℝ) {n : ℕ} (V : Config g.Y n)
    (q : Config g.X n) (hq : ∀ Y, g.mean φ q Y ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (fun s => g.Wzero φ s V))
      (fun x => (q x : Amb n)) := by
  let p : g.X → Amb n := fun x => (q x : Amb n)
  let m (v : g.X → Amb n) (Y : g.Y) := ∑ x, g.Q φ Y x • hat (v x)
  have hm (Y : g.Y) : m p Y = g.mean φ q Y := by
    simp [m, p, hat_coe, Grid.mean]
  have hs (Y : g.Y) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun v => m v Y) p := by
    apply ContDiffAt.sum
    intro x _
    have hn : p x ≠ 0 := norm_ne_zero_iff.mp (by simp [p])
    let A : (g.X → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj x
    have hh : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun v : g.X → Amb n => hat (v x)) p :=
      (hat_smooth hn).comp (g := hat) (f := fun v : g.X → Amb n => v x) p
        A.contDiff.contDiffAt
    exact (contDiffAt_const (c := g.Q φ Y x)).smul hh
  let f : (g.X → Amb n) → ℝ :=
    fun v => ∑ Y, ‖(V Y : Amb n) - hat (m v Y)‖ ^ 2 / 2
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f p := by
    apply ContDiffAt.sum
    intro Y _
    have hh : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun v => hat (m v Y)) p :=
      (hat_smooth (hm Y ▸ hq Y)).comp p (hs Y)
    exact ((contDiffAt_const.sub hh).norm_sq ℝ).div_const 2
  have hnon : ∀ᶠ w : g.X → Amb n in 𝓝 p, ∀ x, w x ≠ 0 := by
    rw [Filter.eventually_all]
    intro x
    exact (continuous_apply x).continuousAt.eventually_ne (norm_ne_zero_iff.mp (by simp [p]))
  apply hf.congr_of_eventuallyEq
  filter_upwards [hnon] with w hw
  simp [normalizedExtension, hw, f, m, Grid.Wzero, Grid.noiseChord, Grid.mean, unitSpin]

/-- The guarded tangent ball lies in the smooth locus of the whole energy. -/
theorem W_smooth {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ)
    (U : Config g.X n → ℝ) (K : Matrix g.X g.X ℝ) (V : Config g.Y n)
    (hU : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart τ)))
    (hdom : g.CoordinateDomain (n := n) φ K τ) (hτ : 0 < τ) (htop : τ < 1)
    (hV : V ∈ chart (8 * τ)) (T : Config g.X n)
    (hT : ∀ x, (T x : Amb n) = g.T φ K V x) {z : TangentCoords T}
    (hz : ∀ x, ‖z x‖ ≤ τ / 32) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T => g.W φ b U V w) z := by
  obtain ⟨q, hq, hqchart, hmean⟩ := (hdom V hV).2 T hT z hz
  have hqchart' : q ∈ chart τ := fun e => (hqchart e).trans (by linarith)
  have hqmem : (fun x => (q x : Amb n)) ∈ ambientChart (chart τ) := by
    refine ⟨fun x => norm_ne_zero_iff.mp (by simp), ?_⟩
    convert hqchart' using 1
    funext x
    exact Subtype.ext (hat_coe (q x))
  have he : movingChart z = fun x => (q x : Amb n) := funext fun x => (hq x).symm
  have hu : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (movingChart z) := by
    rw [he]
    exact hU.contDiffAt ((ambientChart_open τ).mem_nhds hqmem)
  have hnoise : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (fun s => g.Wzero φ s V))
      (movingChart z) := by
    rw [he]
    exact noise_smooth g φ V q (fun Y => norm_ne_zero_iff.mp (by linarith [hmean Y]))
  have hchart : ContDiffAt ℝ (↑(⊤ : ℕ∞)) movingChart z := graph_smooth (fun x => by linarith [hz x])
  have harea : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T =>
      (∑ x, Real.log (1 - ‖w x‖ ^ 2)) / (2 * b)) z := by
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro x _
    let A : TangentCoords T →L[ℝ] Bg.SpinTangent (T x) := ContinuousLinearMap.proj x
    have hA : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : TangentCoords T => w x) z := A.contDiff.contDiffAt
    have hpos : 0 < 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x), hz x]
    exact (contDiffAt_const.sub (hA.norm_sq ℝ)).log (ne_of_gt hpos)
  simp only [Grid.W, normalized_add]
  exact ((hu.add hnoise).comp z hchart).add harea

end SigmaModel.CompactMinimumComparison

