module

public import YMFlow.M2.Proofs.Polynomials.S2Sum

/-!
# Polynomials, helper (Step 2): the sums of the bounds of `F_e(𝓜_𝓡 f)`

From the two bounds of every `F_e` (`S2Fe`: the derivatives of `𝓡` all bounded by `τ`, or those with the links
`e₂, e` bounded by `C_β e^{-κ|e₂-e|}`), with the near links (`|e - o'| ≤ L⁵`) bounded by the first and the far ones
by the second:
`Σ_e F_e ≤ M (T_n + T_a + T_b)` and `Σ_{e far} F_e ≤ M (T_a + T_b)`, with
`T_n = τ_p τ (d+1+(1+L⁵)⁸4B₂⁴) R_Γ K_b`, `T_a = τ_p τ e^{-rL⁵/2}(d+1) R_Γ K_b`,
`T_b = τ_p e^{-aL⁵/2} C₀ C_β K_b (4ptSum(c₀/2)) P_κ`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial
open scoped ENNReal

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem feM_mul_ofReal (d : ℕ) (x : ℝ) :
    (feM N d : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal ((feM N d : ℝ) * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem sum_free_filter_le {L : ℕ+} (p : Link (Torus L) → Prop) [DecidablePred p] (g : Link (Torus L) → ℝ)
    (hg : ∀ e, 0 ≤ g e) :
    ∑ e ∈ Finset.univ.filter (fun e : FreeT b L => p e.1), g e.1 ≤ ∑ e ∈ Finset.univ.filter p, g e := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact YMFlow.Lib.Series.sum_free_le (b := b) (fun e => if p e then g e else 0) fun e => by
    split_ifs
    · exact hg e
    · exact le_rfl

/-- A link far from `o'` is far from `𝒴`. -/
theorem far_posDistTo {L : ℕ+} {Yset : Finset (Pt (Torus L))} (hY : Yset.Nonempty) {o' : Pt (Torus L)} {Lg : ℝ}
    (hLb : 2 * (b : ℝ) ≤ Lg) (hL1 : 1 ≤ Lg) (hYo : ∀ y ∈ Yset, (pdist y o' : ℝ) ≤ b * Lg ^ 4)
    (e : Link (Torus L)) (he : Lg ^ 5 < (pdist e.1 o' : ℝ)) : Lg ^ 5 / 2 ≤ (posDistTo Yset e.1 : ℝ) := by
  obtain ⟨y, hy, hyd⟩ := exists_posDistTo hY e.1
  have ht := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps e.1 y o'
  have ht' : (pdist e.1 o' : ℝ) ≤ (pdist e.1 y : ℝ) + (pdist y o' : ℝ) := by exact_mod_cast ht
  have hyo := hYo y hy
  have hb4 : (b : ℝ) * Lg ^ 4 ≤ Lg ^ 5 / 2 := by
    have h4 : 0 ≤ Lg ^ 4 := by positivity
    nlinarith
  rw [hyd]
  linarith

section Prem

variable {Yset : Finset (Pt (Torus Lf))} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {J : Link (Torus Lf) → Link (Torus Lc) → ℝ} {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}

/-- **The sums of the bounds of `F_e`.** -/
theorem sums_le (hP : P.DegLE d) {r : ℝ} (hr : 0 ≤ r) {Kb : ℝ}
    (hKb : ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
      YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d ≤ Kb)
    {RΓ : ℝ} (hRΓ0 : 0 ≤ RΓ) (hRΓ : ∀ e, ∑ e', |Γ e e'| ≤ RΓ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hΓd : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (hY : Yset.Nonempty) (o' : Pt (Torus Lf)) {Lg : ℝ} (hL1 : 1 ≤ Lg) (hLb : 2 * (b : ℝ) ≤ Lg)
    (hYo : ∀ y ∈ Yset, (pdist y o' : ℝ) ≤ b * Lg ^ 4)
    {τp τ Cβ κ a Pκ : ℝ} (hτp : 0 ≤ τp) (hτ : 0 ≤ τ) (hCβ : 0 ≤ Cβ) (ha0 : 0 ≤ a) (har : a ≤ r)
    (hac : a ≤ c₀ / 2) (haκ : a ≤ κ / 2)
    (hg : ∀ e₂ : Link (Torus Lf), ∑ e : Link (Torus Lf), Real.exp (-(κ / 2 * (pdist e₂.1 e.1 : ℝ))) ≤ Pκ)
    (FS : Link (Torus Lf) → ℝ≥0∞)
    (hn : ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e (ENNReal.ofReal τ) (fun _ => ENNReal.ofReal τ))
    (hf : ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e (ENNReal.ofReal τ)
      (fun e₂ => ENNReal.ofReal (Cβ * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ)))))) :
    (∑ e : FreeT b Lf, FS e.1 ≤ ENNReal.ofReal ((feM N d : ℝ) *
      (τp * τ * ((d + 1 + (1 + Lg ^ 5) ^ 8 * (4 * B2 ^ 4)) * (RΓ * Kb)) +
        (τp * τ * (Real.exp (-(r * (Lg ^ 5 / 2))) * ((d + 1) * (RΓ * Kb))) +
          τp * (Real.exp (-(a * (Lg ^ 5 / 2))) * (C₀ * Cβ * Kb * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) * Pκ)))))) ∧
    ∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => Lg ^ 5 < (pdist e.1.1 o' : ℝ)), FS e.1 ≤
      ENNReal.ofReal ((feM N d : ℝ) *
        (τp * τ * (Real.exp (-(r * (Lg ^ 5 / 2))) * ((d + 1) * (RΓ * Kb))) +
          τp * (Real.exp (-(a * (Lg ^ 5 / 2))) * (C₀ * Cβ * Kb * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) * Pκ)))) := by
  classical
  set far : Link (Torus Lf) → Prop := fun e => Lg ^ 5 < (pdist e.1 o' : ℝ) with hfar_def
  set c1 : Link (Torus Lf) → TIdx Lf N → ℝ := fun e k => ∑ a, cs (Q1 Γ J P k e a) d
  have hc1 : ∀ e k, 0 ≤ c1 e k := fun e k => Finset.sum_nonneg fun _ _ => cs_nonneg _ _
  set Xn : Link (Torus Lf) → ℝ := fun e => ∑ k : TIdx Lf N, |gT Γ k| *
    (τp * c1 e k * τ + τp * cs (Q0 Γ J P k) d * τ) with hXn
  set Xf : Link (Torus Lf) → ℝ := fun e => ∑ k : TIdx Lf N, |gT Γ k| *
    (τp * c1 e k * τ + τp * cs (Q0 Γ J P k) d * (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ))))) with hXf
  have hXn0 : ∀ e, 0 ≤ Xn e := fun e => Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
    (add_nonneg (mul_nonneg (mul_nonneg hτp (hc1 e k)) hτ) (mul_nonneg (mul_nonneg hτp (cs_nonneg _ _)) hτ))
  have hXf0 : ∀ e, 0 ≤ Xf e := fun e => Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
    (add_nonneg (mul_nonneg (mul_nonneg hτp (hc1 e k)) hτ)
      (mul_nonneg (mul_nonneg hτp (cs_nonneg _ _)) (mul_nonneg hCβ (Real.exp_pos _).le)))
  have hFn : ∀ e, FS e ≤ ENNReal.ofReal ((feM N d : ℝ) * Xn e) := fun e => by
    refine (hn e).trans (le_of_eq ?_)
    rw [feX_ofReal Γ J P d hτp hτ e (δ := fun _ => τ) (fun _ => hτ), feM_mul_ofReal]
  have hFf : ∀ e, FS e ≤ ENNReal.ofReal ((feM N d : ℝ) * Xf e) := fun e => by
    refine (hf e).trans (le_of_eq ?_)
    rw [feX_ofReal Γ J P d hτp hτ e (δ := fun e₂ => Cβ * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ))))
      (fun _ => mul_nonneg hCβ (Real.exp_pos _).le), feM_mul_ofReal]
  set X : Link (Torus Lf) → ℝ := fun e => if far e then Xf e else Xn e with hX
  have hX0 : ∀ e, 0 ≤ (feM N d : ℝ) * X e := fun e => mul_nonneg (Nat.cast_nonneg _) (by
    simp only [hX]; split_ifs; exacts [hXf0 e, hXn0 e])
  have hFX : ∀ e, FS e ≤ ENNReal.ofReal ((feM N d : ℝ) * X e) := fun e => by
    simp only [hX]; split_ifs; exacts [hFf e, hFn e]
  -- the far sum
  have hR0 : ∀ e ∈ Finset.univ.filter far, Lg ^ 5 / 2 ≤ (posDistTo Yset e.1 : ℝ) := fun e he =>
    far_posDistTo hY hLb hL1 hYo e (Finset.mem_filter.1 he).2
  have hfarS : ∑ e ∈ Finset.univ.filter far, Xf e ≤
      τp * τ * (Real.exp (-(r * (Lg ^ 5 / 2))) * ((d + 1) * (RΓ * Kb))) +
        τp * (Real.exp (-(a * (Lg ^ 5 / 2))) * (C₀ * Cβ * Kb * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) * Pκ)) := by
    have e1 : ∀ e k, |gT Γ k| * (τp * c1 e k * τ + τp * cs (Q0 Γ J P k) d *
        (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ))))) =
        τp * τ * (|gT Γ k| * c1 e k) + τp * (|gT Γ k| * (cs (Q0 Γ J P k) d *
          (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ)))))) := fun e k => by ring
    simp only [hXf]
    simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτp hτ)) (mul_le_mul_of_nonneg_left ?_ hτp)
    · exact sumA_le hr hKb hP hRΓ0 hRΓ _ hR0
    · exact sumB_le hr hKb hc₀ hC₀ hΓd _ hR0 ha0 har hac haκ hCβ hg
  have hnearS : ∑ e ∈ Finset.univ.filter (fun e => ¬ far e), Xn e ≤
      τp * τ * ((d + 1 + (1 + Lg ^ 5) ^ 8 * (4 * B2 ^ 4)) * (RΓ * Kb)) :=
    sum_near_le hP hr hKb hRΓ0 hRΓ hτp hτ o' (by positivity) _ fun e he =>
      not_lt.1 (Finset.mem_filter.1 he).2
  refine ⟨?_, ?_⟩
  · calc ∑ e : FreeT b Lf, FS e.1 ≤ ∑ e : FreeT b Lf, ENNReal.ofReal ((feM N d : ℝ) * X e.1) :=
          Finset.sum_le_sum fun e _ => hFX e.1
      _ = ENNReal.ofReal (∑ e : FreeT b Lf, (feM N d : ℝ) * X e.1) :=
          (ENNReal.ofReal_sum_of_nonneg fun e _ => hX0 e.1).symm
      _ ≤ ENNReal.ofReal (∑ e : Link (Torus Lf), (feM N d : ℝ) * X e) :=
          ENNReal.ofReal_le_ofReal (YMFlow.Lib.Series.sum_free_le _ hX0)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          simp only [hX]
          rw [Finset.sum_ite]
          linarith
  · calc ∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => Lg ^ 5 < (pdist e.1.1 o' : ℝ)), FS e.1
        ≤ ∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => far e.1), ENNReal.ofReal ((feM N d : ℝ) * Xf e.1) :=
          Finset.sum_le_sum fun e _ => hFf e.1
      _ = ENNReal.ofReal (∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => far e.1), (feM N d : ℝ) * Xf e.1) :=
          (ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hXf0 e.1)).symm
      _ ≤ ENNReal.ofReal (∑ e ∈ Finset.univ.filter far, (feM N d : ℝ) * Xf e) :=
          ENNReal.ofReal_le_ofReal (sum_free_filter_le far _ fun e => mul_nonneg (Nat.cast_nonneg _) (hXf0 e))
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hfarS (Nat.cast_nonneg _)

end Prem

end YMFlow.M2.Proofs.Polynomials
