module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# `SpectrumWaveGraph.Stmt`

The closed self-adjoint block graph in L7402–L7407.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg
namespace SpectrumWaveGraph

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "V" => WithLp 2 (E × F)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem adjoint_iff_orthogonal (G : Submodule ℂ V) (a : F) (z : E) :
    GraphAdjoint G a z ↔ WithLp.toLp 2 (z, -a) ∈ Gᗮ := by
  rw [Submodule.mem_orthogonal']
  simp [GraphAdjoint, WithLp.prod_inner_apply, inner_neg_left, ← sub_eq_add_neg, sub_eq_zero]


private theorem adjoint_domain_dense (G : Submodule ℂ V)
    (hG : Spectrum.IsClosedGraph G) : Dense {a : F | ∃ z : E, GraphAdjoint G a z} := by
  let D := Gᗮ.map (WithLp.sndL 2 ℂ E F).toLinearMap
  have hD : (D : Set F) = {a | ∃ z : E, GraphAdjoint G a z} := by
    ext a
    constructor
    · rintro ⟨p, hp, hp'⟩
      change p.snd = a at hp'
      refine ⟨-p.fst, (adjoint_iff_orthogonal G a _).mpr ?_⟩
      rw [← hp']
      exact Gᗮ.neg_mem hp
    · rintro ⟨z, hz⟩
      exact ⟨WithLp.toLp 2 (-z, a), by
        have hneg := Gᗮ.neg_mem ((adjoint_iff_orthogonal G a z).mp hz)
        change WithLp.toLp 2 (-z, -(-a)) ∈ Gᗮ at hneg
        rwa [neg_neg] at hneg, rfl⟩
  rw [← hD, dense_iff_closure_eq, ← D.topologicalClosure_coe,
    ← D.orthogonal_orthogonal_eq_closure]
  have hbot : Dᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro a ha
    apply hG.single_valued
    have ha' : WithLp.toLp 2 ((0 : E), a) ∈ Gᗮᗮ := by
      rw [Submodule.mem_orthogonal'] at ha ⊢
      intro p hp
      simpa [WithLp.prod_inner_apply] using ha p.snd ⟨p, hp, rfl⟩
    change WithLp.toLp 2 ((0 : E), a) ∈ (Gᗮᗮ : Set V) at ha'
    rwa [G.orthogonal_orthogonal_eq_closure, G.topologicalClosure_coe,
      hG.closed.closure_eq] at ha'
  simp [hbot]


private theorem block_selfAdjoint (G : Submodule ℂ V) (hG : Spectrum.IsClosedGraph G)
    (K : Submodule ℂ (WithLp 2 (V × V)))
    (hK : ∀ f z : E, ∀ a d : F,
      WithLp.toLp 2 (WithLp.toLp 2 (f, a), WithLp.toLp 2 (z, d)) ∈ K ↔
        WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G a z) :
    ∀ x y : V, WithLp.toLp 2 (x, y) ∈ K ↔ GraphAdjoint K x y := by
  intro x y
  change WithLp.toLp 2 (WithLp.toLp 2 (x.fst, x.snd), WithLp.toLp 2 (y.fst, y.snd)) ∈ K ↔ _
  rw [hK]
  constructor
  · rintro ⟨hGx, hGy⟩ p hp
    have hp' := (hK p.fst.fst p.snd.fst p.fst.snd p.snd.snd).mp hp
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪y.fst, p.fst.fst⟫_ℂ + ⟪y.snd, p.fst.snd⟫_ℂ =
      ⟪x.fst, p.snd.fst⟫_ℂ + ⟪x.snd, p.snd.snd⟫_ℂ
    have he₁ := hGy _ hp'.1
    change ⟪y.fst, p.fst.fst⟫_ℂ = ⟪x.snd, p.snd.snd⟫_ℂ at he₁
    have he₂ := hp'.2 _ hGx
    change ⟪p.snd.fst, x.fst⟫_ℂ = ⟪p.fst.snd, y.snd⟫_ℂ at he₂
    rw [he₁, ← inner_conj_symm y.snd, ← inner_conj_symm x.fst, ← he₂, add_comm]
  · intro h
    constructor
    · have hm : WithLp.toLp 2 (x.fst, y.snd) ∈ (Gᗮᗮ : Set V) := by
        apply (Submodule.mem_orthogonal' _ _).mpr
        intro p hp
        have ha : GraphAdjoint G (-p.snd) p.fst := by
          apply (adjoint_iff_orthogonal G _ _).mpr
          rw [neg_neg]
          exact hp
        have he := h _ ((hK 0 p.fst (-p.snd) 0).mpr ⟨G.zero_mem, ha⟩)
        simpa [WithLp.prod_inner_apply, inner_neg_right, ← sub_eq_add_neg, eq_neg_iff_add_eq_zero]
          using he.symm
      rwa [G.orthogonal_orthogonal_eq_closure, G.topologicalClosure_coe,
        hG.closed.closure_eq] at hm
    · intro p hp
      have he := h _ ((hK p.fst 0 0 p.snd).mpr ⟨hp, by simp [GraphAdjoint]⟩)
      simpa [WithLp.prod_inner_apply] using he


private theorem block_exists (G : Submodule ℂ V) (hG : Spectrum.IsClosedGraph G) :
    ∃ K : Submodule ℂ (WithLp 2 (V × V)), Spectrum.IsClosedGraph K ∧
      (∀ f z : E, ∀ a d : F,
        WithLp.toLp 2 (WithLp.toLp 2 (f, a), WithLp.toLp 2 (z, d)) ∈ K ↔
          WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G a z) ∧
      ∀ x y : V, WithLp.toLp 2 (x, y) ∈ K ↔ GraphAdjoint K x y := by
  let toV := (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap
  let first := WithLp.fstL 2 ℂ V V
  let second := WithLp.sndL 2 ℂ V V
  let fstV := WithLp.fstL 2 ℂ E F
  let sndV := WithLp.sndL 2 ℂ E F
  let p := toV ∘L ((fstV ∘L first).prod (sndV ∘L second))
  let q := toV ∘L ((fstV ∘L second).prod (-(sndV ∘L first)))
  let K := G.comap p.toLinearMap ⊓ Gᗮ.comap q.toLinearMap
  have hK (f z : E) (a d : F) :
      WithLp.toLp 2 (WithLp.toLp 2 (f, a), WithLp.toLp 2 (z, d)) ∈ K ↔
        WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G a z :=
    and_congr_right fun _ => (adjoint_iff_orthogonal G a z).symm
  refine ⟨K, ⟨?_, ?_, ?_⟩, hK, block_selfAdjoint G hG K hK⟩
  · exact (hG.closed.preimage p.continuous).inter
      (G.isClosed_orthogonal.preimage q.continuous)
  · intro y hy
    have hy' := (hK 0 y.fst 0 y.snd).mp hy
    have hd := hG.single_valued _ hy'.1
    have hz : y.fst = 0 := by
      apply hG.dense_domain.eq_zero_of_inner_left ℂ
      rintro f ⟨d, hd⟩
      simpa using hy'.2 (WithLp.toLp 2 (f, d)) hd
    change y = WithLp.toLp 2 (0, 0)
    calc
      y = WithLp.toLp 2 (y.fst, y.snd) := rfl
      _ = _ := by rw [hz, hd]
  · let e := (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toHomeomorph
    have hd := hG.dense_domain.prod (adjoint_domain_dense G hG)
    apply (e.isOpenQuotientMap.dense_preimage_iff.mpr hd).mono
    intro x hx
    rcases hx with ⟨⟨d, hd⟩, ⟨z, hz⟩⟩
    exact ⟨WithLp.toLp 2 (z, d), (hK x.fst z x.snd d).mpr ⟨hd, hz⟩⟩

end SpectrumWaveGraph

open SpectrumWaveGraph in
/-- The first-order wave graph is closed, densely defined and self-adjoint. -/
theorem SpectrumWaveGraph.proof : SpectrumWaveGraph.Stmt := by
  intro E _ _ _ F _ _ _ G hG
  exact block_exists G hG

end SigmaModel.Bg

