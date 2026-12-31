module

public import SigmaModel.Statements.FormCalc.Operators
import SigmaModel.Proofs.Bg.Forms.Hodge.FiniteGap
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
import SigmaModel.Proofs.FormCalc.Response.Response
import SigmaModel.Proofs.FormCalc.Response.Graph
import SigmaModel.Proofs.FormCalc.Mass.Resolvent
import SigmaModel.Proofs.FormCalc.Mass.GradientSolution
import SigmaModel.Proofs.FormCalc.Mass.Limit

/-!
# MassPairing

Proof of the resolvent pairing and its zero-mass limit (L6272–L6281),
with the diagonal response identity at L419–L421.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal

namespace SigmaModel.FormCalc

open Bg

namespace Mass

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

private theorem positive_pairing [IsFiniteMeasure ν] (g f : FormSp ℂ ν 0)
    (Dg Df : FormSp ℂ ν 1)
    (hg : WithLp.toLp 2 (g, Dg) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (hf : WithLp.toLp 2 (f, Df) ∈ extGraph ℂ ν (fun _ => 1) 0)
    {z : ℝ} (hz : 0 < z) :
    massPairing ν z g f = ((z⁻¹ : ℝ) : ℂ) * ⟪Dg,
      (minPair (F := PairSp ℂ ν 0) (hodgeGraph ℂ ν (fun _ => (√z)⁻¹) 0) Df).fst⟫_ℂ := by
  let s := √z
  have hs : 0 < s := Real.sqrt_pos.2 hz
  let G₀ := extGraph ℂ ν (fun _ => s⁻¹) 0
  let G₁ := extGraph ℂ ν (fun _ => s⁻¹) 1
  have hf' := (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') f Df).1 hf
  have hg' := (Penalty.constSpeed_mem_iff s⁻¹ (inv_ne_zero hs.ne') g Dg).1 hg
  have hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, 0) ∈ G₁ :=
    (ExtGraphComplex.proof ℂ ι n 0 ν (fun _ => s⁻¹)).1
  let : InnerProductSpace ℂ (PairSp ℂ ν 0) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν 1 × PairSp ℂ ν 0)) :=
    WithLp.instProdInnerProductSpace
  let K := hodgeGraph ℂ ν (fun _ => s⁻¹) 0
  let : K.HasOrthogonalProjection :=
    (inferInstance : (hodgeGraph ℂ ν (fun _ => s⁻¹) 0).HasOrthogonalProjection)
  have h := resolventPairing (E := FormSp ℂ ν 0) (F := FormSp ℂ ν 1)
    (H := FormSp ℂ ν 2) G₀ G₁ K rfl hcomplex s⁻¹ g f Dg Df hg' hf'
  have hsz : s ^ 2 = z := Real.sq_sqrt hz.le
  rw [inv_pow, hsz] at h
  unfold massPairing
  rw [ite_eq_left hz]
  exact h

private theorem zero_pairing [IsProbabilityMeasure ν]
    (C : ℝ≥0)
    (hgap : ∀ (u : FormSp ℂ ν 0) (d : FormSp ℂ ν 1),
      WithLp.toLp 2 (u, d) ∈ extGraph ℂ ν (fun _ => 1) 0 →
      ⟪funCls ν (fun _ => (1 : ℂ)), u⟫_ℂ = 0 → ‖u‖ ≤ C * ‖d‖)
    (g f : FormSp ℂ ν 0) (Dg : FormSp ℂ ν 1)
    (hg : WithLp.toLp 2 (g, Dg) ∈ extGraph ℂ ν (fun _ => 1) 0) :
    ∃ W, (∃ u, WithLp.toLp 2 (u, W) ∈ extGraph ℂ ν (fun _ => 1) 0) ∧
      GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) W
        (f - ⟪funCls ν (fun _ => (1 : ℂ)), f⟫_ℂ • funCls ν (fun _ => (1 : ℂ))) ∧
      massPairing ν 0 g f = ⟪Dg, W⟫_ℂ := by
  let G := extGraph ℂ ν (fun _ => 1) 0
  let e : FormSp ℂ ν 0 := funCls ν (fun _ => 1)
  have heG : WithLp.toLp 2 (e, (0 : FormSp ℂ ν 1)) ∈ G := FiniteGap.const_graph 1
  obtain ⟨u, W, hu, hW⟩ := gradientSolution G (Submodule.isClosed_topologicalClosure _)
    e f one_inner heG C hgap
  refine ⟨W, ⟨u, hu⟩, hW, ?_⟩
  have h := congrArg (starRingEnd ℂ) (hW _ hg)
  simp only [inner_conj_symm] at h
  change ⟪g, f - ⟪e, f⟫_ℂ • e⟫_ℂ = ⟪Dg, W⟫_ℂ at h
  rw [inner_sub_right, inner_smul_right (𝕜 := ℂ) g e ⟪e, f⟫_ℂ, mul_comm] at h
  simpa only [massPairing, ite_eq_right (lt_irrefl (0 : ℝ)), e] using h

private theorem finite_gap_bound (hn : 2 ≤ n) (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ FiniteGap.SmoothOrder U) :
    ∃ C : ℝ≥0, ∀ (u : FormSp ℂ (expLaw U) 0) (d : FormSp ℂ (expLaw U) 1),
      WithLp.toLp 2 (u, d) ∈ extGraph ℂ (expLaw U) (fun _ => 1) 0 →
      ⟪funCls (expLaw U) (fun _ => (1 : ℂ)), u⟫_ℂ = 0 → ‖u‖ ≤ C * ‖d‖ := by
  obtain ⟨c, hc, hgap⟩ := FiniteGap.proof ℂ ι n hn U hU
  refine ⟨⟨(√c)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _)⟩, ?_⟩
  intro u d hu hmean
  have h := hgap u d hu hmean
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hnorm : √c * ‖u‖ ≤ ‖d‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact h
  change ‖u‖ ≤ (√c)⁻¹ * ‖d‖
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hnorm)

end Mass

/-- The finite-volume mass pairing, including its covariance limit. -/
theorem MassPairing.proof : MassPairing.Stmt := by
  intro ι _ _ _ n hn U hU ν hν G g f Dg Df hg hf
  let : IsProbabilityMeasure ν := hν
  obtain ⟨C, hgap⟩ := Mass.finite_gap_bound hn U hU
  refine ⟨fun z hz => Mass.positive_pairing g f Dg Df hg hf hz,
    Mass.zero_pairing C hgap g f Dg hg, Mass.pairing_limit C hgap g f, ?_⟩
  intro X hX hmem z hz
  subst f
  have h := (ResponseForms.proof ι n ν X hmem Df hf z hz).2.2.1
  rwa [massPairing, ite_eq_left hz]

end SigmaModel.FormCalc


