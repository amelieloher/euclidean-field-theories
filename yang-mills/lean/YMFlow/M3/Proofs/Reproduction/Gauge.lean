module

public import YMFlow.Lib.Laplace.RQ7
public import YMFlow.M3.Proofs.Reproduction.Uniq
public import YMFlow.Lib.Haar.PB3
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.SUChart.SUChart06

/-!
# Part (ii) from the invariance of the Laplace integral under constant conjugation

If `laplaceIntV(exp(Ad_g B)) = laplaceIntV(exp B)` for constant `g` (the invariance of the integral, l.output (i) of
M2: Haar measure, the tree, the region, `Q_e` and `ρ` behave under `U ↦ gUg⁻¹`), then two expansions with the same
integral give `F_h(exp(Ad_g B)) = F_h(exp B)` near `0` (uniqueness of expansions in powers of `β`), so the first
derivative of `F_h ∘ exp` at `0` is invariant under `Ad`, hence `0` (`dirDeriv_one_eq_zero`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- **Part (ii)**, given the invariance of the Laplace integral under constant conjugation. -/
theorem part_ii_of (K : Construction N ε) {L : ℕ+} (W : Fin 3 → LocalAction N c Cj)
    (hconj : ∀ (g : SU N) (c' : ℝ), 0 < c' → c' ≤ K.δ₀ / 4 → ∀ (β : ℝ), 0 < β → ∀ (B : Field (Torus L) (Lie N)),
      laplaceIntV K W L c' β (expField (YMFlow.Lib.Laplace.adFieldL g B)) = laplaceIntV K W L c' β (expField B))
    {F : Fin 4 → Field (Torus L) (SU N) → ℝ} (hF : IsLaplaceCoeffs K W L F) (h : Fin 4) (f : Link (Torus L))
    (Y : Lie N) : dirDeriv (fun B => F h (expField B)) 0 ![f] ![Y] = 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨hs, c₀, hc₀, hc₀δ, hexp⟩ := hF
  obtain ⟨c'', C, β₀, κ, hc'', hβ₀, hb⟩ := hexp c₀ hc₀ le_rfl
  have hd : DifferentiableAt ℝ (fun B : Field (Torus L) (Lie N) => F h (expField B)) 0 := by
    have h1 := ((YMFlow.Lib.Haar.isSmooth_iff_isSmoothT (F h)).2 (hs h) 1).differentiableAt (by simp)
    have e : (fun a : Field (Torus L) (Lie N) => F h (HS.expMul a 1)) = fun B => F h (expField B) := by
      funext a; congr 1; funext e; simp [HS.expMul, expField]
    rwa [e] at h1
  refine YMFlow.Lib.Laplace.dirDeriv_one_eq_zero hd (fun g => ?_) f Y
  filter_upwards [ball_mem_nhds (0 : Field (Torus L) (Lie N)) hc''] with B hB
  rw [mem_ball, dist_zero_right] at hB
  have hV : ∀ e, absSU (expField B e) ≤ c'' := fun e =>
    ((YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (norm_le_pi_norm B e)).trans hB.le
  have hV' : ∀ e, absSU (expField (YMFlow.Lib.Laplace.adFieldL g B) e) ≤ c'' := fun e => by
    have : expField (YMFlow.Lib.Laplace.adFieldL g B) e = g * expField B e * g⁻¹ := YMFlow.Lib.SUChart.expSU_adSU g (B e)
    rw [this, YMFlow.Lib.Haar.absSU_conj]; exact hV e
  have hzero := beta_coeffs_zero (fun i => F i (expField (YMFlow.Lib.Laplace.adFieldL g B)) - F i (expField B)) (2 * C) β₀
    (fun β hβ => by
      obtain ⟨-, h1⟩ := hb β hβ _ hV'
      obtain ⟨-, h2⟩ := hb β hβ _ hV
      rw [hconj g c₀ hc₀ hc₀δ β (hβ₀.trans_le hβ) B] at h1
      have e : ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * (F i (expField (YMFlow.Lib.Laplace.adFieldL g B)) - F i (expField B)) =
          (-Real.log (laplaceIntV K W L c₀ β (expField B)) - κ β -
            ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * F i (expField B)) -
          (-Real.log (laplaceIntV K W L c₀ β (expField B)) - κ β -
            ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * F i (expField (YMFlow.Lib.Laplace.adFieldL g B))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      calc _ ≤ |-Real.log (laplaceIntV K W L c₀ β (expField B)) - κ β -
            ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * F i (expField B)| +
          |-Real.log (laplaceIntV K W L c₀ β (expField B)) - κ β -
            ∑ i : Fin 4, β ^ ((1 : ℝ) - (i : ℕ)) * F i (expField (YMFlow.Lib.Laplace.adFieldL g B))| := abs_sub _ _
        _ ≤ C * β ^ (-3 : ℝ) + C * β ^ (-3 : ℝ) := add_le_add h2 h1
        _ = 2 * C * β ^ (-3 : ℝ) := by ring) h
  exact sub_eq_zero.1 hzero

end YMFlow.M3.Proofs.Reproduction
