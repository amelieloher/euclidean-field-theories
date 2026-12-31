module

public import SigmaModel.Proofs.Point.WaveLayer.WeightedFibre
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! Combining complementary closed gradient graphs in a finite box, L7436. -/

public section

open MeasureTheory Filter
open scoped Topology
namespace SigmaModel.WaveLayer

open Bg FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

local notation "S" => FormSp ℂ ν 0
local notation "T" => FormSp ℂ ν 1
local notation "pair" => WithLp.toLp 2

private theorem ext_add_speed (B : Smooth ℂ ι n 0) (w w' : ι → ℝ)
    (h : ∀ x, w x + w' x = 1) :
    cls ν (B.ext w) + cls ν (B.ext w') = cls ν (B.ext (fun _ => 1)) := by
  have h₁ := ((SmoothFormClass.proof ℂ ι n 0 B w).2.2 ν).2.1
  have h₂ := ((SmoothFormClass.proof ℂ ι n 0 B w').2.2 ν).2.1
  have h₀ := ((SmoothFormClass.proof ℂ ι n 0 B (fun _ => 1)).2.2 ν).2.1
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h₁, h₂, h₀, Lp.coeFn_add (cls ν (B.ext w)).val
    (cls ν (B.ext w')).val] with q hq₁ hq₂ hq₀ hq
  change ((cls ν (B.ext w)).val + (cls ν (B.ext w')).val) q =
    (cls ν (B.ext (fun _ => 1))).val q
  rw [hq, Pi.add_apply, hq₁, hq₂, hq₀]
  apply PiLp.ext
  intro I
  rw [PiLp.add_apply, weighted_ext B w q I, weighted_ext B w' q I, ← add_mul,
    ← Complex.ofReal_add, h, Complex.ofReal_one, one_mul]

private theorem fibre_single (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (hν : ν = expLaw U)
    (w : ι → ℝ) (f : S) (d e : T)
    (hd : pair (f,d) ∈ extGraph ℂ ν w 0)
    (he : pair (f,e) ∈ extGraph ℂ ν w 0) : d = e := by
  have h := (extGraph ℂ ν w 0).sub_mem hd he
  have hzero : pair ((0 : S),d-e) ∈ extGraph ℂ ν w 0 := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using h
  subst ν
  exact sub_eq_zero.mp ((ExtGraphClosed.proof ℂ ι n 0 U hU w).1 _ hzero)

/-- The common smoothing operators show that two compatible partial derivatives of the
same finite-system scalar combine to the full gradient. -/
theorem join_finite (hn : 2 ≤ n) (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (hν : ν = expLaw U)
    (w w' : ι → ℝ) (h : ∀ x, w x + w' x = 1)
    (f : S) (d e : T)
    (hd : pair (f,d) ∈ extGraph ℂ ν w 0)
    (he : pair (f,e) ∈ extGraph ℂ ν w' 0) :
    pair (f,d+e) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
  subst ν
  obtain ⟨M, hM, hlim, hcomm⟩ := FormSmoothing.proof ℂ ι n hn U hU
  let ν := expLaw U
  have hgraph (k : ℕ) : pair (M 0 k f, M 1 k d + M 1 k e) ∈
      extGraph ℂ ν (fun _ => 1) 0 := by
    obtain ⟨B,hB⟩ := hM 0 k f
    have hdM := (hcomm 0 w f d).1 hd k
    have heM := (hcomm 0 w' f e).1 he k
    have h₁ := ((SmoothFormClass.proof ℂ ι n 0 B w).2.2 ν).2.2
    have h₂ := ((SmoothFormClass.proof ℂ ι n 0 B w').2.2 ν).2.2
    have hd' := fibre_single U hU (ν := ν) rfl w (M 0 k f) _ _ hdM (hB.symm ▸ h₁)
    have he' := fibre_single U hU (ν := ν) rfl w' (M 0 k f) _ _ heM (hB.symm ▸ h₂)
    rw [hd',he',ext_add_speed B w w' h,hB]
    exact ((SmoothFormClass.proof ℂ ι n 0 B (fun _ => 1)).2.2 ν).2.2
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((WithLp.prod_continuous_toLp 2 (FormSp ℂ ν 0) (FormSp ℂ ν 1)).continuousAt.tendsto.comp
      ((hlim 0 f).prodMk_nhds ((hlim 1 d).add (hlim 1 e)))) (.of_forall hgraph)

end SigmaModel.WaveLayer
