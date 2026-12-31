module

public import SigmaModel.Proofs.Compact.PassExtension.Guard
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Smooth scalar functions of chords for CompactPassExtension and CompactPassJets,
P2:L891–905, L1166, L1510. -/

@[expose] public section

namespace SigmaModel.CompactPass
open Compact Filter Set
open scoped Topology

noncomputable section

/-- Composing with the norm preserves smoothness if the scalar function has a flat core. -/
theorem smooth_norm_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f) {r c : ℝ} (hr : 0 < r)
    (hc : ∀ t, 0 ≤ t → t < r → f t = c) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun v : E => f ‖v‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hr : ‖(0 : E)‖ < r)] with z hz
    exact hc _ (norm_nonneg _) hz
  · exact hf.contDiffAt.comp v (contDiffAt_norm ℝ hv)

theorem penalty_norm_smooth (d : Tests) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => d.B s ‖z‖) := by
  apply smooth_norm_flat (penalty_smooth d s) (Real.sqrt_pos.2 hs) (c := 0)
  intro t ht ht'
  exact penalty_zero d hs (by nlinarith [Real.sq_sqrt hs.le])

theorem cutoff_norm_smooth (d : Tests) (hε : 0 < d.ε) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => ‖z‖ ^ p *
      (1 - d.chordCut.f ‖z‖)) := by
  have hs : ContDiff ℝ (↑(⊤ : ENat))
      (fun t : ℝ => t ^ p * (1 - d.chordCut.f t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hε] with v hv
      rw [d.chordCut.one _ hv.le, sub_self, mul_zero]
    · exact (Real.contDiffAt_rpow_const_of_ne ht).mul
        (contDiffAt_const.sub d.chordCut.smooth.contDiffAt)
  apply smooth_norm_flat hs hε (c := 0)
  intro t _ ht
  rw [d.chordCut.one _ ht.le, sub_self, mul_zero]

theorem wall_norm_smooth (d : Tests) (hd : d.Valid) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => d.ξ ‖z‖) := by
  have hσ : 0 < d.σ := hd.2.2.2.2.2.2.2.2.2.2.1
  have hw := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply smooth_norm_flat (CompactTestSmoothness.proof d hd).1 hσ (c := 1)
  intro t ht ht'
  have h₁ : t ^ 2 / 2 < 2 * d.σ ^ 2 := by nlinarith
  have h₂ : t ^ 2 / 2 ≤ d.σ ^ 2 / 2 := by nlinarith
  rw [Tests.ξ, ite_eq_left h₁, hw _ h₂, neg_zero, Real.exp_zero]

theorem guard_chord_smooth {τ : ℝ} (hτ : 0 < τ)
    (cτ : PassProfile (τ / 4) (τ / 2)) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => cτ.f ‖z‖) :=
  smooth_norm_flat cτ.smooth (by positivity) (fun t _ ht => cτ.one t ht.le)

theorem guard_mean_smooth (cm : PassProfile (1 / 4) (1 / 2)) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun z : Amb n => cm.f (1 - ‖z‖)) := by
  apply smooth_norm_flat (cm.smooth.comp (contDiff_const.sub contDiff_id))
    (r := 1 / 2) (by norm_num) (c := 0)
  intro t _ ht
  exact cm.zero _ (by change (1 / 2 : ℝ) ≤ 1 - t; linarith)

variable {g : Grid} {n : ℕ}

/-- The input mean before restricting the ambient spin vectors to the spheres. -/
def ambientMean (φ : ℝ → ℝ) (q : g.X → Amb n) (Y : g.Y) : Amb n :=
  ∑ x, g.Q φ Y x • q x

/-- The local exponential cost before restriction to unit spins. -/
def RawData.cost (D : RawData g n) (θ : ℝ) (j : g.TestLabel)
    (q : g.X → Amb n) (V : g.Y → Amb n) (S : g.X → Amb n) : ℝ :=
  let B := fun e : Bond g.coarse => D.d.B D.d.δ ‖V e.1 - V e.tip‖
  let R := fun x : g.X => D.d.B (D.d.kpen * D.d.δ) ‖q x - S x‖
  let input := fun a : g.InputChord => match a with
    | .inl e => ‖q e.1 - q e.tip‖
    | .inr Y => ‖V Y - hat (ambientMean (g := g) D.φ q Y)‖
  D.d.ζ * (match j with
  | .inl a => (∑ e, D.A.H a e * B e) + (∑ x, D.A.J a x * R x) -
      D.d.B (g.inputScale D.d a * D.d.δ) (input a)
  | .inr (.inl (.inl e)) => B e / 4
  | .inr (.inl (.inr (.inl e))) => (θ - 1 / 4 - ∑ a, D.A.H a e) * B e
  | .inr (.inl (.inr (.inr x))) => (1 - ∑ a, D.A.J a x) * R x
  | .inr (.inr _) => 0)

/-- The cutoff part of the raw pass. -/
def RawData.cutoff (D : RawData g n) (j : g.TestLabel)
    (q : g.X → Amb n) (V : g.Y → Amb n) (S : g.X → Amb n) : ℝ :=
  match j with
  | .inr (.inr (.inl Y)) => D.d.cut.f ((∑ e : Bond g.coarse,
      if bondDistance Y e ≤ D.d.rcut then Real.exp (-D.d.rate * bondDistance Y e) *
        (‖V e.1 - V e.tip‖ ^ p * (1 - D.d.chordCut.f ‖V e.1 - V e.tip‖)) else 0) / D.d.T)
  | .inr (.inr (.inr x)) => D.d.ξ ‖q x - S x‖
  | _ => 1

theorem RawData.pass_eq (D : RawData g n) (b θ : ℝ) (j : g.TestLabel)
    (q : Config g.X n) (V : Config g.Y n) :
    D.A.pass D.φ D.d b θ q V (D.S V) j =
      Real.exp (-b * D.cost θ j (fun x => (q x : Amb n)) (fun Y => (V Y : Amb n))
        (fun x => (D.S V x : Amb n))) *
      D.cutoff j (fun x => (q x : Amb n)) (fun Y => (V Y : Amb n))
        (fun x => (D.S V x : Amb n)) := by
  match j with
  | .inl a =>
    cases a <;> simp [Allocation.pass, RawData.cost, RawData.cutoff, chord,
      residualChord, Grid.inputChord, Grid.noiseChord, ambientMean, Grid.mean, mul_assoc]
  | .inr (.inl (.inl e)) =>
    simp [Allocation.pass, RawData.cost, RawData.cutoff, chord, mul_assoc]
    ring
  | .inr (.inl (.inr (.inl e))) =>
    simp [Allocation.pass, RawData.cost, RawData.cutoff, chord, mul_assoc]
  | .inr (.inl (.inr (.inr x))) =>
    simp [Allocation.pass, RawData.cost, RawData.cutoff, residualChord, mul_assoc]
  | .inr (.inr (.inl Y)) =>
    simp [Allocation.pass, RawData.cost, RawData.cutoff, Tests.χ, Tests.Ezero, chord, mul_assoc]
  | .inr (.inr (.inr x)) =>
    simp [Allocation.pass, RawData.cost, RawData.cutoff, residualChord]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ambientMean_smooth (φ : ℝ → ℝ) (q : E → g.X → Amb n) (w : E)
    (hq : ∀ x, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => q z x) w) (Y : g.Y) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => ambientMean φ (q z) Y) w :=
  ContDiffAt.sum fun x _ => (hq x).const_smul (g.Q φ Y x)

theorem RawData.cost_smooth (D : RawData g n) (hd : D.d.Valid) (θ : ℝ) (j : g.TestLabel)
    (q : E → g.X → Amb n) (V : E → g.Y → Amb n) (S : E → g.X → Amb n) (w : E)
    (hq : ∀ x, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => q z x) w)
    (hV : ∀ Y, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => V z Y) w)
    (hS : ∀ x, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => S z x) w)
    (hm : ∀ Y, ambientMean D.φ (q w) Y ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => D.cost θ j (q z) (V z) (S z)) w := by
  have hδ : 0 < D.d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < D.d.kpen := hd.2.1
  have hh : 0 < D.d.h := hd.1
  have hB (e : Bond g.coarse) : ContDiffAt ℝ (↑(⊤ : ENat))
      (fun z => D.d.B D.d.δ ‖V z e.1 - V z e.tip‖) w :=
    (penalty_norm_smooth _ hδ n).contDiffAt.comp w ((hV _).sub (hV _))
  have hR (x : g.X) : ContDiffAt ℝ (↑(⊤ : ENat))
      (fun z => D.d.B (D.d.kpen * D.d.δ) ‖q z x - S z x‖) w :=
    (penalty_norm_smooth _ (mul_pos hk hδ) n).contDiffAt.comp w ((hq _).sub (hS _))
  apply contDiffAt_const.mul
  match j with
  | .inl a =>
    apply ContDiffAt.sub
    · exact (ContDiffAt.sum fun e _ => contDiffAt_const.mul (hB e)).add
        (ContDiffAt.sum fun x _ => contDiffAt_const.mul (hR x))
    · cases a with
      | inl e =>
        change ContDiffAt ℝ (↑(⊤ : ENat))
          (fun z => D.d.B (1 * D.d.δ) ‖q z e.1 - q z e.tip‖) w
        rw [one_mul]
        exact (penalty_norm_smooth _ hδ n).contDiffAt.comp w ((hq e.1).sub (hq e.tip))
      | inr Y =>
        have hhat : ContDiffAt ℝ (↑(⊤ : ENat)) hat (ambientMean D.φ (q w) Y) := by
          unfold hat
          exact ((contDiffAt_norm ℝ (hm Y)).inv
            (norm_ne_zero_iff.mpr (hm Y))).smul contDiffAt_id
        have hmean : ContDiffAt ℝ (↑(⊤ : ENat))
            (fun z => hat (ambientMean D.φ (q z) Y)) w :=
          hhat.comp (f := fun z : E => ambientMean D.φ (q z) Y) (g := @hat n)
            w (ambientMean_smooth D.φ q w hq Y)
        change ContDiffAt ℝ (↑(⊤ : ENat))
          (fun z => D.d.B (D.d.h * D.d.δ) ‖V z Y - hat (ambientMean D.φ (q z) Y)‖) w
        exact (penalty_norm_smooth _ (mul_pos hh hδ) n).contDiffAt.comp w
          ((hV Y).sub hmean)
  | .inr (.inl (.inl e)) => exact (hB e).div_const _
  | .inr (.inl (.inr (.inl e))) => exact contDiffAt_const.mul (hB e)
  | .inr (.inl (.inr (.inr x))) => exact contDiffAt_const.mul (hR x)
  | .inr (.inr _) => exact contDiffAt_const

theorem RawData.cutoff_smooth (D : RawData g n) (hd : D.d.Valid) (j : g.TestLabel)
    (q : E → g.X → Amb n) (V : E → g.Y → Amb n) (S : E → g.X → Amb n) (w : E)
    (hq : ∀ x, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => q z x) w)
    (hV : ∀ Y, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => V z Y) w)
    (hS : ∀ x, ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => S z x) w) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun z => D.cutoff j (q z) (V z) (S z)) w := by
  match j with
  | .inr (.inr (.inl Y)) =>
    have hε : 0 < D.d.ε := hd.2.2.2.2.2.2.2.2.2.2.2.1
    apply D.d.cut.smooth.contDiffAt.comp w
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro e _
    split_ifs
    · exact contDiffAt_const.mul
        ((cutoff_norm_smooth _ hε n).contDiffAt.comp w ((hV _).sub (hV _)))
    · exact contDiffAt_const
  | .inr (.inr (.inr x)) =>
    exact (wall_norm_smooth _ hd n).contDiffAt.comp w ((hq _).sub (hS _))
  | .inl _ | .inr (.inl _) => exact contDiffAt_const

end
end SigmaModel.CompactPass

