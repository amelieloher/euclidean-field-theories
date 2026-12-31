module

public import SigmaModel.Proofs.Point.WaveLayer.FirstOrder
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.FormCalc.Wave.Group
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! The conditional degree-one Hodge wave, L7423–L7426. -/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.WaveLayer

open Bg FormCalc Penalty

variable {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

local notation "S" => FormSp ℂ ν 0
local notation "T" => FormSp ℂ ν 1
local notation "V" => WithLp 2 (S × T)
local notation "pair" => WithLp.toLp 2

private theorem closed_ext (U : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (c : ℝ) :
    Spectrum.IsClosedGraph (extGraph ℂ (expLaw U) (fun _ => c) 0) := by
  obtain ⟨hs, hd, _⟩ := ExtGraphClosed.proof ℂ ι n 0 U hU (fun _ => c)
  exact ⟨Submodule.isClosed_topologicalClosure _, hs, hd⟩

private theorem adjoint_speed (c : ℝ) (hc : c ≠ 0) (a : T) (z : S) :
    GraphAdjoint (extGraph ℂ ν (fun _ => c) 0) a ((c : ℂ) • z) ↔
      GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) a z := by
  rw [constSpeed_adjoint_iff (p := 0) c hc a ((c : ℂ) • z)]
  constructor
  · intro h p hp
    have he := h p hp
    change ⟪(c : ℂ) • z, p.fst⟫_ℂ = ⟪(c : ℂ) • a, p.snd⟫_ℂ at he
    rw [inner_smul_left (𝕜 := ℂ) z p.fst (c : ℂ),
      inner_smul_left (𝕜 := ℂ) a p.snd (c : ℂ)] at he
    exact mul_left_cancel₀ (by simpa using hc) he
  · intro h p hp
    change ⟪(c : ℂ) • z, p.fst⟫_ℂ = ⟪(c : ℂ) • a, p.snd⟫_ℂ
    rw [inner_smul_left (𝕜 := ℂ) z p.fst (c : ℂ),
      inner_smul_left (𝕜 := ℂ) a p.snd (c : ℂ)]
    exact congrArg (fun x => star (c : ℂ) * x) (h p hp)

/-- The degree-zero first-order group rescaled to a nonzero constant form speed. -/
theorem scaled_group (c : ℝ) (hc : c ≠ 0)
    {W : ℝ → V →L[ℂ] V}
    (hW : IsWaveGroup (E := S) (F := T) (extGraph ℂ ν (fun _ => 1) 0) W) :
    IsWaveGroup (E := S) (F := T) (extGraph ℂ ν (fun _ => c) 0) (fun t => W (t*c)) :=
  wave_rescale (E := S) (F := T) c hc
    (fun f d => constSpeed_mem_iff (p := 0) c hc f d)
    (fun a z => (adjoint_speed c hc a z).symm) hW

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

local notation "Vg" => WithLp 2 (FunL2 ν × FormL2 ν)

/-- The isometric embedding of scalar/one-form pairs into the counting-measure space. -/
noncomputable def fibreEmbed : V →L[ℂ] Vg :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 ν) (FormL2 ν)).symm.toContinuousLinearMap.comp
    (((functionIso (μ := ν)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.fstL 2 ℂ S T)).prod
      ((siteEmbedding (μ := ν)).toContinuousLinearMap.comp (WithLp.sndL 2 ℂ S T)))

omit [IsFiniteMeasure ν] in
private theorem fibreEmbed_fst (v : V) :
    (fibreEmbed (ν := ν) v).fst = functionIso.symm v.fst := rfl

omit [IsFiniteMeasure ν] in
private theorem fibreEmbed_snd (v : V) :
    (fibreEmbed (ν := ν) v).snd = siteEmbedding v.snd := rfl

private theorem fibreEmbed_graph (x y : V)
    (hd : pair (x.fst, y.snd) ∈ extGraph ℂ ν (fun _ => 1) 0)
    (ha : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) x.snd y.fst) :
    pair ((fibreEmbed x).fst, (fibreEmbed y).snd) ∈ gradGraph ν ∧
      GraphAdjoint (gradGraph ν) (fibreEmbed x).snd (fibreEmbed y).fst := by
  rw [fibreEmbed_fst, fibreEmbed_snd, fibreEmbed_snd, fibreEmbed_fst]
  constructor
  · apply (gradient_mem_iff _ _).mpr
    refine ⟨y.snd, rfl, ?_⟩
    rwa [LinearIsometryEquiv.apply_symm_apply]
  · apply (gradient_adjoint_iff _ _).mpr
    rwa [LinearIsometryEquiv.apply_symm_apply]

/-- The evolved one-form is the finite Hodge wave for a scalar in the gradient domain.
The ambient and array descriptions agree at every time. -/
theorem fibre_hodge (U : (ι → Amb n) → ℝ) (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U)
    (hν : ν = expLaw U) (c : ℝ) (hc : c ≠ 0)
    (hG : Spectrum.IsClosedGraph (gradGraph ν))
    (W : ℝ → Vg →L[ℂ] Vg) (hW : IsWaveGroup (gradGraph ν) W)
    (f : FunL2 ν) (d : T)
    (hd : pair (functionIso f, d) ∈ extGraph ℂ ν (fun _ => 1) 0) :
    ∃ Z : ℝ → T,
      IsWave (𝕜 := ℂ) (E := T) (K := PairSp ℂ ν 0)
        (hodgeGraph ℂ ν (fun _ => c) 0) 0 (Complex.I • (c : ℂ) • d) (fun _ => 0) Z ∧
      (∀ s, siteEmbedding (Z s) = (W (s*c) (pair (f, 0))).snd) ∧
      ∀ s, ‖Z s‖ ≤ ‖f‖ := by
  have hG₀ : Spectrum.IsClosedGraph (extGraph ℂ ν (fun _ => 1) 0) :=
    hν ▸ closed_ext U hU 1
  have hGc : Spectrum.IsClosedGraph (extGraph ℂ ν (fun _ => c) 0) :=
    hν ▸ closed_ext U hU c
  obtain ⟨P, hP, _⟩ := WaveGroup.proof S T (extGraph ℂ ν (fun _ => 1) 0) hG₀
  let x : V := pair (functionIso f, 0)
  let y : V := pair (0, d)
  let Z : ℝ → T := fun s => (P (s*c) x).snd
  have hzero : GraphAdjoint (extGraph ℂ ν (fun _ => 1) 0) (0 : T) (0 : S) :=
    fun v _ => by simp
  have hscaled := scaled_group c hc hP
  have hd' := (constSpeed_mem_iff (p := 0) c hc _ _).mp hd
  refine ⟨Z, ?_, ?_, ?_⟩
  · exact wave_joint (extGraph ℂ ν (fun _ => c) 1)
      (ExtGraphComplex.proof ℂ ι n 0 ν (fun _ => c)).1 hGc hscaled _ _ hd'
  · intro s
    have h := wave_intertwine (fibreEmbed (ν := ν)) hG hG₀ hW hP
      fibreEmbed_graph x y hd hzero (s*c)
    have hx : fibreEmbed x = pair (f, 0) := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change (fibreEmbed x).fst = f
        rw [fibreEmbed_fst]
        exact functionIso.symm_apply_apply f
      · change (fibreEmbed x).snd = 0
        rw [fibreEmbed_snd]
        exact map_zero siteEmbedding
    rw [hx] at h
    have he := (congrArg WithLp.snd h).symm
    rw [fibreEmbed_snd] at he
    exact he
  · intro s
    calc
      ‖Z s‖ ≤ ‖P (s*c) x‖ := WithLp.norm_snd_le S _
      _ = ‖x‖ := wave_norm hP _ _
      _ = ‖f‖ := by simp [x]

end SigmaModel.WaveLayer
