module

public import YMFlow.M2.Proofs.FixedField.S1.Limit
public import YMFlow.M2.Proofs.FixedField.S4.TorDer
public import YMFlow.M2.Proofs.FixedField.S4.Cmp

/-!
# l.fixedfield, helper: small radii on one torus

On a torus, for any `ρ > 0` and `c₀ > 0`, there is a critical family at a radius `r < ρ`, `r ≤ c₀`, with `Rad` and
`3C²r ≤ δ`, equal near `V = 1` to a given family at the radii `r₀, r'₀` (`small_family`). Functions of `V` that agree
near `V = 1` have the same jets at `B = 0` (`coarse_germ`). With the block expansion at that radius, `D¹𝒢(0) = 0`
(`gc_d1`, from `ptor_coeffs`). The jets of `F = Φ(U_*(·), ·)` are those of `𝒢` (`jetF_FL`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (absSU_expSU_le)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- **A family at a small radius**, equal near `V = 1` to the given one. -/
theorem small_family (H : HaarChart N) {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀)
    (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hT₀ : CritT K (W 0) Lc r₀ r'₀ cH₀ UT)
    {ρ c₀ : ℝ} (hρ : 0 < ρ) (hc₀ : 0 < c₀) :
    ∃ δ C r r' cH : ℝ, ∃ Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N),
      Rad K W Lc H δ C ∧ CritT K (W 0) Lc r r' cH Ustar ∧ 0 < r ∧ 0 < r' ∧ 0 < cH ∧ 3 * C ^ 2 * r ≤ δ ∧
        r < ρ ∧ r ≤ c₀ ∧ ∃ η > 0, ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ η) → Ustar V = UT V := by
  obtain ⟨δ, C, hR⟩ := exists_rad K W Lc H
  have hδ := hR.δ_pos
  have hC := hR.one_le_C
  have hC2 : 0 < 3 * C ^ 2 := by positivity
  set r := min r₀ (min (ρ / 2) (min c₀ (δ / (3 * C ^ 2)))) with hrdef
  have hr : 0 < r := lt_min hr₀ (lt_min (by linarith) (lt_min hc₀ (div_pos hδ hC2)))
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrρ : r < ρ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hrc : r ≤ c₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ2 : 3 * C ^ 2 * r ≤ δ := by
    have : r ≤ δ / (3 * C ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hC2] at this; linarith
  obtain ⟨s, hs, hBs⟩ := hcrit r hr hrr₀
  have hr' : 0 < min s r'₀ := lt_min hs hr'₀
  obtain ⟨cH, hcH, hT⟩ := critT_of_body hr' (hBs _ hr' (min_le_left _ _))
  obtain ⟨Ustar, hU⟩ := hT Lc
  refine ⟨δ, C, r, min s r'₀, cH, Ustar, hR, hU, hr, hr', hcH, hrδ2, hrρ, hrc, min (min s r'₀) r'₀,
    lt_min hr' hr'₀, fun V hV => ?_⟩
  exact ustar_eq_of_body hB₀ hU hrr₀ hT₀.crit V hV

/-- Functions of `V` which agree near `V = 1` agree near `B = 0` in the chart. -/
theorem coarse_germ (hN : 0 < N) {F F' : Field (Torus Lc) (SU N) → ℝ} {η : ℝ} (hη : 0 < η)
    (h : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ η) → F V = F' V) :
    coarseChart F 1 =ᶠ[𝓝 0] coarseChart F' 1 := by
  have hB : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ‖B‖ < η := by
    have := (continuous_norm (E := Field (Torus Lc) (Lie N))).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hη)
  filter_upwards [hB] with B hBη
  refine h _ fun f => ?_
  rw [expMul_one_eq]
  exact (absSU_expSU_le hN _).trans ((norm_le_pi_norm B f).trans hBη.le)

theorem coarse_FL (U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) :
    coarseChart (FL K W U) 1 = Gc K W U := by
  funext B
  simp only [coarseChart, expMul_one_eq, Gc_eq_FL]

theorem jetF_FL (U : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (k : ℕ)
    (ls : Fin k → Link (Torus Lc)) (Zs : Fin k → Lie N) :
    jetF (FL K W U) k ls Zs = dirDeriv (Gc K W U) 0 ls Zs := by
  unfold jetF
  rw [coarse_FL]

/-- **`D¹𝒢(0) = 0`** at a radius with the block expansion. -/
theorem gc_d1 (hN : 0 < N) {H : HaarChart N} {δ C r r' cH : ℝ} {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r')
    (hrδ2 : 3 * C ^ 2 * r ≤ δ) {P : ℕ → Field (Torus Lc) (Lie N) → ℝ} (hP : BlockExp K W Lc r P) :
    fderiv ℝ (Gc K W Ustar) 0 = 0 := by
  have hrδ : 3 * C * r ≤ δ := by
    have h1 := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  have hd : DifferentiableAt ℝ (Gc K W Ustar) 0 :=
    (contDiffAt_Gc hN hR hT hrδ hr').differentiableAt (by norm_num)
  ext1 B
  have h0 := (ptor_coeffs hN hR hT hcH hr hr' hrδ2 B (hP B)).1
  have hl : HasDerivAt (fun σ : ℝ => σ • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
  have hd' : HasFDerivAt (Gc K W Ustar) (fderiv ℝ (Gc K W Ustar) 0) ((0 : ℝ) • B) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  have hc := hd'.comp_hasDerivAt (0 : ℝ) hl
  have he : gfun K W Ustar B = fun σ => Gc K W Ustar (σ • B) := funext fun σ => gfun_eq_Gc K W Ustar B σ
  rw [he] at h0
  rw [← hc.deriv]
  exact h0

end YMFlow.M2.Proofs.FixedField.S4
