module

public import Phi44Eps.Proofs.S20.Constants.Continuity
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.RiemannSums.Pair
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Sums over momenta and integrals (Lemma 20.12)

Paper `paper/phi44eps.tex`, line 9148: "Since the side of the torus is large, sums over momenta may be replaced by integrals." For fixed `ε`, `c_Ξ`, for `r₀` in a compact interval of positive lengths and `t, t'` in a compact interval this is
uniform (`tripleRiemannSum`). The sums over the torus are continuous in the levels.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

/-- The integral over two momenta in the Brillouin zone, with `(2π)⁻⁶`. -/
@[expose] noncomputable def zoneInt (S₁ S₂ S₃ : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, S₁ (lapSymbol p.1) * S₂ (lapSymbol p.2) * S₃ (lapSymbol (p.1 + p.2))

theorem exists_riemann {ε c a b L η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) (ha : 0 < a) (hη : 0 < η) : ∃ n₀ : ℕ, ∀ B : LowerBlock, B.ε = ε → B.cΞ = c → n₀ ≤ B.N →
    a ≤ B.r₀ → B.r₀ ≤ b → ∀ t ∈ Icc 0 L, |∑ x, B.op (B.symPsi t t) x ^ 3 - zoneInt (B.symPsi t t) (B.symPsi t t) (B.symPsi t t)| ≤ η ∧
      ∀ t' ∈ Icc 0 L, |∑ x, B.op (B.symCovU t t') x ^ 2 * B.op (B.symk t * B.symk t') x - zoneInt (B.symCovU t t') (B.symCovU t t') (B.symk t * B.symk t')| ≤ η := by
  let T := ↥(Icc a b ×ˢ (Icc 0 L ×ˢ Icc 0 L))
  have hT : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f : T → ℝ → ℝ := fun τ => (block ε c τ.1.1).symPsi τ.1.2.1 τ.1.2.1
  let g : T → ℝ → ℝ := fun τ => (block ε c τ.1.1).symCovU τ.1.2.1 τ.1.2.2
  let h : T → ℝ → ℝ := fun τ => (block ε c τ.1.1).symk τ.1.2.1 * (block ε c τ.1.1).symk τ.1.2.2
  let Z := ↥((univ : Set T) ×ˢ Ici (0 : ℝ))
  have hv : Continuous fun z : Z => (z.1.1.1 : ℝ × ℝ × ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have r0 : Continuous fun z : Z => z.1.1.1.1 := continuous_fst.comp hv
  have rp (z : Z) : 0 < z.1.1.1.1 := ha.trans_le z.1.1.2.1.1
  have tc : Continuous fun z : Z => z.1.1.1.2.1 := continuous_fst.comp (continuous_snd.comp hv)
  have tc' : Continuous fun z : Z => z.1.1.1.2.2 := continuous_snd.comp (continuous_snd.comp hv)
  have Xc : Continuous fun z : Z => z.1.2 := continuous_snd.comp continuous_subtype_val
  have X0 (z : Z) : 0 ≤ z.1.2 := z.2.2
  have cf : ContinuousOn (fun p : T × ℝ => f p.1 p.2) (univ ×ˢ Ici 0) := continuousOn_iff_continuous_domRestrict.2 (cont_symPsi c hε hε1 r0 rp tc Xc X0)
  have cg : ContinuousOn (fun p : T × ℝ => g p.1 p.2) (univ ×ˢ Ici 0) := continuousOn_iff_continuous_domRestrict.2 (cont_symCovU c hε hε1 r0 rp tc' Xc X0 tc)
  have ch : ContinuousOn (fun p : T × ℝ => h p.1 p.2) (univ ×ˢ Ici 0) :=
    continuousOn_iff_continuous_domRestrict.2 ((cont_symk c hε hε1 r0 rp tc Xc X0).mul (cont_symk c hε hε1 r0 rp tc' Xc X0))
  obtain ⟨n₁, h₁⟩ := tripleRiemannSum T ![f, f, f] (by intro i; fin_cases i <;> exact cf) η hη
  obtain ⟨n₂, h₂⟩ := tripleRiemannSum T ![g, g, h] (by intro i; fin_cases i; exacts [cg, cg, ch]) η hη
  refine ⟨max n₁ n₂, fun B e1 e2 hN hra hrb t ht => ⟨?_, fun t' ht' => ?_⟩⟩
  · subst e1 e2
    have := h₁ B.N ((le_max_left _ _).trans hN) ⟨(B.r₀, t, t), ⟨hra, hrb⟩, ht, ht⟩
    simp only [pow_succ _ 2, pow_two]
    exact this
  · subst e1 e2
    have := h₂ B.N ((le_max_right _ _).trans hN) ⟨(B.r₀, t, t'), ⟨hra, hrb⟩, ht, ht'⟩
    simp only [pow_two (B.op _ _)]
    exact this

section

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

theorem continuousOn_symPsi (t : ℝ) : ContinuousOn (B.symPsi t t) (Ici 0) :=
  continuousOn_iff_continuous_domRestrict.2 (cont_symPsi (Z := Ici (0 : ℝ)) (r := fun _ => B.r₀) (t := fun _ => t) (X := fun z => z.1) B.cΞ hε hε1 continuous_const (fun _ => hr)
    continuous_const continuous_subtype_val fun z => z.2)

theorem continuousOn_symCovU (t t' : ℝ) : ContinuousOn (B.symCovU t t') (Ici 0) :=
  continuousOn_iff_continuous_domRestrict.2 (cont_symCovU (Z := Ici (0 : ℝ)) (r := fun _ => B.r₀) (s := fun _ => t) (t := fun _ => t') (X := fun z => z.1) B.cΞ hε hε1
    continuous_const (fun _ => hr) continuous_const continuous_subtype_val (fun z => z.2) continuous_const)

theorem continuousOn_symk (t : ℝ) : ContinuousOn (B.symk t) (Ici 0) :=
  continuousOn_iff_continuous_domRestrict.2 (cont_symk (Z := Ici (0 : ℝ)) (r := fun _ => B.r₀) (t := fun _ => t) (X := fun z => z.1) B.cΞ hε hε1 continuous_const (fun _ => hr)
    continuous_const continuous_subtype_val fun z => z.2)

/-- `t ↦ ∑ₓ Ψ_{t,t}(x)³` is continuous. -/
theorem continuous_sum_psi : Continuous fun t => ∑ x, B.op (B.symPsi t t) x ^ 3 := by
  refine continuous_finsetSum _ fun x _ => Continuous.pow (continuous_const.mul (continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const)) 3
  exact cont_symPsi (Z := ℝ) (r := fun _ => B.r₀) (t := fun t => t) (X := fun _ => lapSymbol (torusMomentum k)) B.cΞ hε hε1 continuous_const (fun _ => hr) continuous_id
    continuous_const fun _ => Fourier.lapSymbol_nonneg _

/-- `(t,t') ↦ ∑ₓ 𝒞ᵘ_{t,t'}(x)² (k_t k_{t'})(x)` is continuous. -/
theorem continuous_sum_cov : Continuous fun p : ℝ × ℝ => ∑ x, B.op (B.symCovU p.1 p.2) x ^ 2 * B.op (B.symk p.1 * B.symk p.2) x := by
  have hk (k : TorusSite B.N) : 0 ≤ lapSymbol (torusMomentum k) := Fourier.lapSymbol_nonneg _
  refine continuous_finsetSum _ fun x _ => Continuous.mul (Continuous.pow (continuous_const.mul (continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const)) 2)
    (continuous_const.mul (continuous_finsetSum _ fun k _ => Continuous.mul ?_ continuous_const))
  · exact cont_symCovU (Z := ℝ × ℝ) (r := fun _ => B.r₀) (s := fun p => p.1) (t := fun p => p.2) (X := fun _ => lapSymbol (torusMomentum k)) B.cΞ hε hε1 continuous_const
      (fun _ => hr) continuous_snd continuous_const (fun _ => hk k) continuous_fst
  · exact (cont_symk (Z := ℝ × ℝ) (r := fun _ => B.r₀) (t := fun p => p.1) (X := fun _ => lapSymbol (torusMomentum k)) B.cΞ hε hε1 continuous_const
      (fun _ => hr) continuous_fst continuous_const fun _ => hk k).mul (cont_symk (Z := ℝ × ℝ) (r := fun _ => B.r₀) (t := fun p => p.2)
      (X := fun _ => lapSymbol (torusMomentum k)) B.cΞ hε hε1 continuous_const (fun _ => hr) continuous_snd continuous_const fun _ => hk k)

end

end Phi44Eps.Proofs.LowerConst
