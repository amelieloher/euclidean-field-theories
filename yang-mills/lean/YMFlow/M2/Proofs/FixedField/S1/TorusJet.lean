module

public import YMFlow.M2.Proofs.FixedField.S1.PtorPoly
public import YMFlow.M2.Proofs.FixedField.S1.Unique
public import YMFlow.M2.Proofs.FixedField.S1.RadiusEx

/-!
# l.fixedfield: the derivatives at `0` of the torus block average through one critical family

For a torus block average `P` and a critical family `U_*` at fixed radii `(r₀, r'₀)`: `D²P₀(0)`, `D³P₁(0)`,
`D⁴P₂(0)`, `D²P₂(0)` are the symmetrised derivatives of `𝒢`, `𝓗` built from `U_*`. (The radius of
`step1` is chosen per torus below `r₀`; the families agree near `V = 1` by uniqueness.)
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric Equiv

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

theorem torus_jets (hN : 0 < N) (H : HaarChart N) {P : ℕ → Field (Torus Lc) (Lie N) → ℝ}
    (hP : IsTorusBlockAverage K W Lc P) {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀)
    (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {Ustar₀ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hT₀ : CritT K (W 0) Lc r₀ r'₀ cH₀ Ustar₀) :
    (∀ v : Fin 2 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 2 (P 0) 0 v =
      1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 (Gc K W Ustar₀) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 3 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 3 (P 1) 0 v =
      1 / 6 * ∑ σ : Perm (Fin 3), iteratedFDeriv ℝ 3 (Gc K W Ustar₀) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 4 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 4 (P 2) 0 v =
      1 / 24 * ∑ σ : Perm (Fin 4), iteratedFDeriv ℝ 4 (Gc K W Ustar₀) 0 (fun i => v (σ i))) ∧
    (∀ v : Fin 2 → Field (Torus Lc) (Lie N), iteratedFDeriv ℝ 2 (P 2) 0 v =
      1 / 2 * ∑ σ : Perm (Fin 2), iteratedFDeriv ℝ 2 (Hc K W Ustar₀) 0 (fun i => v (σ i))) := by
  obtain ⟨-, c₀T, hc₀T, -, hexp⟩ := hP
  obtain ⟨δ, C, hR⟩ := exists_rad K W Lc H
  have hδ := hR.δ_pos
  have hC := hR.one_le_C
  have hC2 : 0 < 3 * C ^ 2 := by positivity
  set r := min r₀ (min c₀T (δ / (3 * C ^ 2))) with hrdef
  have hr : 0 < r := lt_min hr₀ (lt_min hc₀T (div_pos hδ hC2))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrc : r ≤ c₀T := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ2 : 3 * C ^ 2 * r ≤ δ := by
    have : r ≤ δ / (3 * C ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hC2] at this; linarith
  obtain ⟨s, hs, hBs⟩ := hcrit r hr hrr₀
  have hr' : 0 < min s r'₀ := lt_min hs hr'₀
  obtain ⟨cH, hcH, hT⟩ := critT_of_body hr' (hBs _ hr' (min_le_left _ _))
  obtain ⟨Ustar, hU⟩ := hT Lc
  have hBE : BlockExp K W Lc r P := fun B => hexp r hr hrc B 2
  obtain ⟨d0, d1, d2, d3⟩ := ptor_derivs hN hR hU hcH hr hr' hrδ2 hBE
  have heq := ustar_eq_of_body hB₀ hU hrr₀ hT₀.crit
  obtain ⟨hG, hH⟩ := Gc_Hc_eventuallyEq (W := W) hN (lt_min hr' hr'₀) heq
  have eG : ∀ k, iteratedFDeriv ℝ k (Gc K W Ustar) 0 = iteratedFDeriv ℝ k (Gc K W Ustar₀) 0 :=
    fun k => (hG.iteratedFDeriv ℝ k).eq_of_nhds
  have eH : ∀ k, iteratedFDeriv ℝ k (Hc K W Ustar) 0 = iteratedFDeriv ℝ k (Hc K W Ustar₀) 0 :=
    fun k => (hH.iteratedFDeriv ℝ k).eq_of_nhds
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [d0, eG]
  · rw [d1, eG]
  · rw [d2, eG]
  · rw [d3, eH]

end YMFlow.M2.Proofs.FixedField.S1
