module

public import YMFlow.M2.Proofs.FixedField.S4.TEnv1

/-!
# l.fixedfield, helper: `GoodB` holds near `B = 0`

On a torus with `Rad`, `CritT` and `3C²r ≤ δ`, the hypotheses `GoodB` of the torus envelope hold for every coarse
field `B` near `0` (`good_eventually`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.SUChart (expSU_zero')

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- `bch(0, B) = B` near `0`, link by link. -/
theorem eventually_Bch_zero_left {ι : Type} [Fintype ι] :
    ∀ᶠ B in 𝓝 (0 : ι → Lie N), Bch ((0 : ι → Lie N), B) = B := by
  have ht : Tendsto (fun B : ι → Lie N => ((0 : ι → Lie N), B)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun B : ι → Lie N => ((0 : ι → Lie N), B)) := by fun_prop
    exact this.tendsto' _ _ rfl
  have hc : Tendsto (fun B : ι → Lie N => Bch ((0 : ι → Lie N), B)) (𝓝 0) (𝓝 0) := by
    have := ((contDiffAt_Bch (N := N) (ι := ι) 0).continuousAt.tendsto).comp ht
    rwa [Bch_zero] at this
  have hinj : ∀ᶠ B in 𝓝 (0 : ι → Lie N), ∀ e,
      expSU (Bch ((0 : ι → Lie N), B) e) = expSU (B e) → Bch ((0 : ι → Lie N), B) e = B e := by
    refine eventually_all.2 fun e => ?_
    have h1 : Tendsto (fun B : ι → Lie N => Bch ((0 : ι → Lie N), B) e) (𝓝 0) (𝓝 0) :=
      ((continuous_apply e).tendsto 0).comp hc
    have h2 : Tendsto (fun B : ι → Lie N => B e) (𝓝 0) (𝓝 0) := (continuous_apply e).tendsto' _ _ rfl
    exact (h1.prodMk_nhds h2).eventually eventually_expSU_inj
  filter_upwards [ht.eventually eventually_expSU_Bch, hinj] with B h1 h2
  funext e
  refine h2 e ?_
  rw [h1 e]
  simp [expSU_zero']

variable {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

/-- **The hypotheses of the torus envelope hold near `B = 0`.** -/
theorem good_eventually (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hr : 0 < r) (hr' : 0 < r') (hcH : 0 < cH) (hrδ2 : 3 * C ^ 2 * r ≤ δ)
    (g g' : Link (Torus Lc)) (u u' : Lie N) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), GoodB K W Ustar H δ C r r' cH g g' u u' B := by
  have hδ := hR.δ_pos
  have hB1 : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ‖B‖ ≤ r' ∧ ‖B‖ ≤ δ := by
    have h := (continuous_norm (E := Field (Torus Lc) (Lie N))).tendsto 0
    rw [norm_zero] at h
    exact (h.eventually (ge_mem_nhds hr')).and (h.eventually (ge_mem_nhds hδ))
  have hb0 : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), βc g g' u u' B 0 = B := by
    filter_upwards [eventually_Bch_zero_left] with B hB
    have h0 : bF g g' u u' (0 : ℝ × ℝ) = 0 := by simp [bF]
    unfold βc
    rw [h0]
    exact hB
  have ht : Tendsto (fun B : Field (Torus Lc) (Lie N) => ((0 : Field (Torus Lc) (Lie N)), B)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun B : Field (Torus Lc) (Lie N) => ((0 : Field (Torus Lc) (Lie N)), B)) := by
      fun_prop
    exact this.tendsto' _ _ rfl
  have hbsm : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)),
      ContDiffAt ℝ 6 (Bch (N := N) (ι := Link (Torus Lc))) (0, B) := by
    have h : ContDiffAt ℝ 6 (Bch (N := N) (ι := Link (Torus Lc))) 0 := by
      exact_mod_cast contDiffAt_Bch (N := N) (ι := Link (Torus Lc)) 6
    exact ht.eventually (h.eventually (by simp))
  have hlsm : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ContDiffAt ℝ 6 (Lf K Ustar) B := by
    have h : ContDiffAt ℝ 6 (Lf K Ustar) 0 := by exact_mod_cast contDiffAt_Lf K Ustar hT.smooth 6
    exact h.eventually (by simp)
  have hev : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ∀ᶠ b in 𝓝 (0 : ℝ × ℝ),
      ‖βc g g' u u' B b‖ ≤ r' ∧ ‖βc g g' u u' B b‖ ≤ δ ∧
        expField (βc g g' u u' B b) = expMul (bF g g' u u' b) (expField B) := by
    set Φ : Field (Torus Lc) (Lie N) × (ℝ × ℝ) → Field (Torus Lc) (Lie N) × Field (Torus Lc) (Lie N) :=
      fun p => (bF g g' u u' p.2, p.1) with hΦdef
    have hΦ : Continuous Φ := by
      simp only [hΦdef, bF]
      fun_prop
    have hΦt : Tendsto Φ (𝓝 0) (𝓝 0) := hΦ.tendsto' _ _ (by simp [hΦdef, bF])
    have hc : Tendsto (fun p => Bch (Φ p)) (𝓝 0) (𝓝 0) := by
      have := ((contDiffAt_Bch (N := N) (ι := Link (Torus Lc)) 0).continuousAt.tendsto).comp hΦt
      rwa [Bch_zero] at this
    have hn : Tendsto (fun p => ‖Bch (Φ p)‖) (𝓝 0) (𝓝 0) := by
      have := ((continuous_norm (E := Field (Torus Lc) (Lie N))).tendsto 0).comp hc
      rwa [norm_zero] at this
    have hsmall : ∀ᶠ p in 𝓝 (0 : Field (Torus Lc) (Lie N) × (ℝ × ℝ)), ‖Bch (Φ p)‖ < min r' δ :=
      hn.eventually (gt_mem_nhds (lt_min hr' hδ))
    have hexp : ∀ᶠ p in 𝓝 (0 : Field (Torus Lc) (Lie N) × (ℝ × ℝ)),
        ∀ e, expSU (Bch (Φ p) e) = expSU ((Φ p).1 e) * expSU ((Φ p).2 e) :=
      hΦt.eventually eventually_expSU_Bch
    have hall : ∀ᶠ p in 𝓝 ((0 : Field (Torus Lc) (Lie N)), (0 : ℝ × ℝ)),
        ‖Bch (Φ p)‖ < min r' δ ∧ ∀ e, expSU (Bch (Φ p) e) = expSU ((Φ p).1 e) * expSU ((Φ p).2 e) :=
      hsmall.and hexp
    rw [nhds_prod_eq] at hall
    filter_upwards [hall.curry] with B hB
    filter_upwards [hB] with b hb
    obtain ⟨h1, h2⟩ := hb
    refine ⟨(lt_of_lt_of_le h1 (min_le_left _ _)).le, (lt_of_lt_of_le h1 (min_le_right _ _)).le, ?_⟩
    funext e
    exact h2 e
  filter_upwards [hB1, hb0, hbsm, hlsm, hev] with B h1 h2 h3 h4 h5
  exact { hN := hN, hR := hR, hT := hT, hr := hr, hcH := hcH, hrδ2 := hrδ2, hB := h1, b0 := h2, bsm := h3,
          lsm := h4, ev := h5 }

end YMFlow.M2.Proofs.FixedField.S4
