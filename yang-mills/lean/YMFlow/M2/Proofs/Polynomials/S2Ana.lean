module

public import YMFlow.M2.Proofs.Polynomials.S2Prem
public import YMFlow.M2.Proofs.Polynomials.Consts

/-!
# Polynomials, helper (Step 2): the two premises of l.hsequation for `𝓜_𝓡 f`, the analysis

With `L = log β ≥ 1`, `τ_p ≤ c_τ L^{k_τ}`, `τ = C_T(ε₁) β^{-u+ε₁}`, `C_β = C_E β^{C_E}`, `κ = c_E/(1+L²)`:
the near terms are at most a power of `L` times `τ`, so at most `K β^{-u+ε}` (`YMFlow.Lib.Misc.log_rpow_le`); the far terms carry
`e^{-aL⁵/2} ≤ e^{-a₀L³/2}` (`a ≥ a₀/L²`), smaller than every power of `β` (`cubic_exp_le`).
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial
open scoped ENNReal

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- `L^k e^{-aL³} β^C ≤ K β^{-w}` for `L = log β ≥ 1`. -/
theorem superpoly {a : ℝ} (ha : 0 < a) (k : ℕ) (C w : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℝ, 0 < β → 1 ≤ Real.log β →
    Real.log β ^ k * Real.exp (-(a * Real.log β ^ 3)) * β ^ C ≤ K * β ^ (-w) := by
  obtain ⟨K, hK, h⟩ := cubic_exp_le ha (le_max_right (w + C) 0) k
  refine ⟨K, hK, fun β hβ hL => ?_⟩
  have h1 := h (Real.log β) hL
  rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos hβ]
  calc Real.log β ^ k * Real.exp (-(a * Real.log β ^ 3)) * Real.exp (Real.log β * C)
      ≤ K * Real.exp (-(max (w + C) 0 * Real.log β)) * Real.exp (Real.log β * C) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = K * Real.exp (-(max (w + C) 0 * Real.log β) + Real.log β * C) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ K * Real.exp (Real.log β * -w) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
        have : (w + C) * Real.log β ≤ max (w + C) 0 * Real.log β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        nlinarith

/-- The constant of the sums of `e^{-κ|x-e|/2}`, `κ = c_E/(1+L²)`. -/
def cPk (cE : ℝ) : ℝ := 2 ^ 8 * (1 + (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8) * (4 * B2 ^ 4)

theorem cPk_nonneg {cE : ℝ} (hcE : 0 < cE) : 0 ≤ cPk cE := by
  unfold cPk; have := B2_nonneg; positivity

theorem sum_exp_kappa_le {L : ℕ+} {cE Lg : ℝ} (hcE : 0 < cE) (hL : 1 ≤ Lg) (x : Pt (Torus L)) :
    ∑ e : Link (Torus L), Real.exp (-(cE / (1 + Lg ^ 2) / 2 * (pdist x e.1 : ℝ))) ≤ cPk cE * Lg ^ 16 := by
  set κ := cE / (1 + Lg ^ 2) / 2 with hκ
  have hL2 : 1 + Lg ^ 2 ≤ 2 * Lg ^ 2 := by nlinarith
  have hκ0 : 0 < κ := by positivity
  have hκ1 : cE / (4 * Lg ^ 2) ≤ κ := by
    rw [hκ, div_div]
    exact div_le_div_of_nonneg_left hcE.le (by positivity) (by linarith)
  have hX : (Nat.factorial 8 : ℝ) / κ ^ 8 ≤ (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8 * Lg ^ 16 := by
    have h8 : (cE / (4 * Lg ^ 2)) ^ 8 ≤ κ ^ 8 := pow_le_pow_left₀ (by positivity) hκ1 8
    calc (Nat.factorial 8 : ℝ) / κ ^ 8 ≤ (Nat.factorial 8 : ℝ) / (cE / (4 * Lg ^ 2)) ^ 8 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h8
      _ = (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8 * Lg ^ 16 := by
          field_simp
  have hL16 : 1 ≤ Lg ^ 16 := one_le_pow₀ hL
  have hY : 1 + (Nat.factorial 8 : ℝ) / κ ^ 8 ≤ (1 + (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8) * Lg ^ 16 := by
    have : 0 ≤ (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8 := by positivity
    nlinarith
  calc ∑ e : Link (Torus L), Real.exp (-(κ * (pdist x e.1 : ℝ)))
      ≤ ∑ e : Link (Torus L), 2 ^ 8 * (1 + (Nat.factorial 8 : ℝ) / κ ^ 8) * ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ :=
        Finset.sum_le_sum fun e _ => exp_neg_le_inv_pow hκ0 (Nat.cast_nonneg _)
    _ = 2 ^ 8 * (1 + (Nat.factorial 8 : ℝ) / κ ^ 8) * ∑ e : Link (Torus L), ((1 + (pdist x e.1 : ℝ)) ^ 8)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ 8 * ((1 + (Nat.factorial 8 : ℝ) * (4 / cE) ^ 8) * Lg ^ 16) * (4 * B2 ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) (sum_link_poly_le L x)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = cPk cE * Lg ^ 16 := by unfold cPk; ring

/-- The rate of the far terms: `a ≥ a₀/L²`. -/
theorem rate_le {r c₀ cE Lg : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀) (hcE : 0 < cE) (hL : 1 ≤ Lg) :
    min r (min (c₀ / 2) (cE / 4)) / 2 * Lg ^ 3 ≤
      min r (min (c₀ / 2) (cE / (1 + Lg ^ 2) / 2)) * (Lg ^ 5 / 2) := by
  set a0 := min r (min (c₀ / 2) (cE / 4))
  have hL2 : 1 ≤ Lg ^ 2 := one_le_pow₀ hL
  have h0 : 0 < a0 := lt_min hr (lt_min (by linarith) (by linarith))
  have hk : a0 ≤ cE / (1 + Lg ^ 2) / 2 * Lg ^ 2 := by
    have : cE / 4 ≤ cE / (1 + Lg ^ 2) / 2 * Lg ^ 2 := by
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact (min_le_right _ _).trans ((min_le_right _ _).trans this)
  have hmin : a0 ≤ min r (min (c₀ / 2) (cE / (1 + Lg ^ 2) / 2)) * Lg ^ 2 := by
    rcases min_choice r (min (c₀ / 2) (cE / (1 + Lg ^ 2) / 2)) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans (le_mul_of_one_le_right hr.le hL2)
    · rcases min_choice (c₀ / 2) (cE / (1 + Lg ^ 2) / 2) with h' | h' <;> rw [h']
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (le_mul_of_one_le_right (by linarith) hL2)
      · exact hk
  have e : min r (min (c₀ / 2) (cE / (1 + Lg ^ 2) / 2)) * (Lg ^ 5 / 2) =
      min r (min (c₀ / 2) (cE / (1 + Lg ^ 2) / 2)) * Lg ^ 2 * Lg ^ 3 / 2 := by ring
  rw [e]
  have : 0 ≤ Lg ^ 3 := by positivity
  nlinarith

/-- The near terms: `τ_p τ ((d+1+(1+L⁵)⁸W)Z + E(d+1)Z) ≤ c_τ τ (2(d+1)+2⁸W) Z L^{k_τ+40}`. -/
theorem near_terms_le {τp τ cτ Lg W Z Er : ℝ} {kτ : ℕ} (d : ℕ) (hτp0 : 0 ≤ τp) (hτp : τp ≤ cτ * Lg ^ kτ)
    (hτ : 0 ≤ τ) (hL : 1 ≤ Lg) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1) :
    τp * τ * ((d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z) + τp * τ * (Er * ((d + 1) * Z)) ≤
      cτ * τ * ((2 * (d + 1) + 2 ^ 8 * W) * Z) * Lg ^ (kτ + 40) := by
  have h5 : 1 ≤ Lg ^ 5 := one_le_pow₀ hL
  have h40 : 1 ≤ Lg ^ 40 := one_le_pow₀ hL
  have hp : (1 + Lg ^ 5) ^ 8 ≤ 2 ^ 8 * Lg ^ 40 := by
    calc (1 + Lg ^ 5) ^ 8 ≤ (2 * Lg ^ 5) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = 2 ^ 8 * Lg ^ 40 := by ring
  have hd : (0 : ℝ) ≤ d + 1 := by positivity
  have hQ : (d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z + Er * ((d + 1) * Z) ≤
      (2 * (d + 1) + 2 ^ 8 * W) * Z * Lg ^ 40 := by
    have h1 : (1 + Lg ^ 5) ^ 8 * W ≤ 2 ^ 8 * Lg ^ 40 * W := mul_le_mul_of_nonneg_right hp hW
    have h2 : Er * ((d + 1) * Z) ≤ (d + 1) * Z := mul_le_of_le_one_left (mul_nonneg hd hZ) hEr
    have h3 : (d + 1 : ℝ) ≤ (d + 1) * Lg ^ 40 := le_mul_of_one_le_right hd h40
    have h4 : (d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z ≤ (d + 1 + 2 ^ 8 * Lg ^ 40 * W) * Z :=
      mul_le_mul_of_nonneg_right (by linarith) hZ
    have h5' : (d + 1 : ℝ) * Z ≤ (d + 1) * Lg ^ 40 * Z := mul_le_mul_of_nonneg_right h3 hZ
    nlinarith
  have hQ0 : 0 ≤ (d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z + Er * ((d + 1) * Z) := by positivity
  calc τp * τ * ((d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z) + τp * τ * (Er * ((d + 1) * Z))
      = τp * τ * ((d + 1 + (1 + Lg ^ 5) ^ 8 * W) * Z + Er * ((d + 1) * Z)) := by ring
    _ ≤ (cτ * Lg ^ kτ) * τ * ((2 * (d + 1) + 2 ^ 8 * W) * Z * Lg ^ 40) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hτp hτ) hQ hQ0 ((mul_nonneg hτp0 hτ).trans
          (mul_le_mul_of_nonneg_right hτp hτ))
    _ = _ := by ring

/-- **The two premises of l.hsequation from the bounds of every `F_e`** (`w = u`). -/
theorem prem_le (b d : ℕ) {r : ℝ} (hr : 0 < r) {Kb RΓ c₀ C₀ cτ CE cE u : ℝ} (hKb0 : 0 ≤ Kb) (hRΓ0 : 0 ≤ RΓ)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hcτ : 0 ≤ cτ) (kτ : ℕ) (CT : ℝ → ℝ) (hCT : ∀ x, 0 ≤ CT x) (hu : 0 ≤ u)
    (hCE : 0 ≤ CE) (hcE : 0 < cE) :
    ∃ (Cf Cfar : ℝ → ℝ) (A₁ : ℝ), ∀ (Lc Lf : ℕ+) (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
      (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N)
      (Yset : Finset (Pt (Torus Lf))) (o' : Pt (Torus Lf)) (β τp : ℝ) (FS : Link (Torus Lf) → ℝ≥0∞),
      P.DegLE d →
      (∑ x : Link (Torus Lf), ∑ α : LieIdx N,
        YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d ≤ Kb) →
      (∀ e, ∑ e', |Γ e e'| ≤ RΓ) →
      (∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) →
      Yset.Nonempty → (∀ y ∈ Yset, (pdist y o' : ℝ) ≤ b * Real.log β ^ 4) → A₁ ≤ β →
      0 ≤ τp → τp ≤ cτ * Real.log β ^ kτ →
      (∀ ε₁ : ℝ, 0 < ε₁ → ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e
        (ENNReal.ofReal (CT ε₁ * β ^ (-u + ε₁))) (fun _ => ENNReal.ofReal (CT ε₁ * β ^ (-u + ε₁)))) →
      (∀ ε₁ : ℝ, 0 < ε₁ → ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e
        (ENNReal.ofReal (CT ε₁ * β ^ (-u + ε₁)))
        (fun e₂ => ENNReal.ofReal (CE * β ^ CE * Real.exp (-(cE / (1 + Real.log β ^ 2) * (pdist e₂.1 e.1 : ℝ)))))) →
      (∀ ε' : ℝ, 0 < ε' → ∑ e : FreeT b Lf, FS e.1 ≤ ENNReal.ofReal (Cf ε' * β ^ (-u + ε'))) ∧
      (∀ v : ℝ, ∑ e ∈ Finset.univ.filter (fun e : FreeT b Lf => Real.log β ^ 5 < (pdist e.1.1 o' : ℝ)),
        FS e.1 ≤ ENNReal.ofReal (Cfar v * β ^ (-v))) := by
  set a0 := min r (min (c₀ / 2) (cE / 4)) with ha0_def
  have ha0 : 0 < a0 := lt_min hr (lt_min (by linarith) (by linarith))
  set P2 := 4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2) with hP2_def
  have hP2 : 0 ≤ P2 := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (YMFlow.Lib.LatticeSym.sum_link_le (1 : ℕ+) (half_pos hc₀) (0 : Pt (Torus (1 : ℕ+))))
  set W : ℝ := 4 * B2 ^ 4 with hW_def
  have hW : 0 ≤ W := by have := B2_nonneg; positivity
  set Z : ℝ := RΓ * Kb with hZ_def
  have hZ : 0 ≤ Z := mul_nonneg hRΓ0 hKb0
  obtain ⟨K1, hK1, hS1⟩ := superpoly (half_pos ha0) (kτ + 16) CE u
  have hS2 := fun v : ℝ => superpoly (half_pos ha0) (kτ + 16) (1 + CE) v
  have hlog := fun (ε' : ℝ) (h : 0 < ε') => YMFlow.Lib.Misc.log_rpow_le (D := ((kτ + 40 : ℕ) : ℝ)) (Nat.cast_nonneg _) (half_pos h)
  set Kl : ℝ → ℝ := fun ε' => if h : 0 < ε' then Classical.choose (hlog ε' h) else 0 with hKl_def
  set K2 : ℝ → ℝ := fun v => Classical.choose (hS2 v) with hK2_def
  set Mn : ℝ → ℝ := fun ε' => cτ * CT (ε' / 2) * ((2 * (d + 1) + 2 ^ 8 * W) * Z) with hMn_def
  set Mb := cτ * (C₀ * CE * Kb * P2 * cPk cE) with hMb_def
  set Ma := cτ * (CT 1 * ((d + 1) * Z)) with hMa_def
  refine ⟨fun ε' => (feM N d : ℝ) * (Mn ε' * Kl ε' + Mb * K1), fun v => (feM N d : ℝ) * ((Ma + Mb) * K2 v),
    Real.exp (max 1 (2 * b)), fun Lc Lf Γ J P Yset o' β τp FS hP hKb hRΓ hΓd hY hYo hβ hτp0 hτp hn hf => ?_⟩
  have hβ1 : 1 ≤ β := (Real.one_le_exp (by positivity)).trans hβ
  have hβ0 : 0 < β := by linarith
  have hLb' : max 1 (2 * (b : ℝ)) ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).2 hβ
  have hL1 : 1 ≤ Real.log β := (le_max_left _ _).trans hLb'
  have hLb : 2 * (b : ℝ) ≤ Real.log β := (le_max_right _ _).trans hLb'
  have hg : ∀ e₂ : Link (Torus Lf), ∑ e : Link (Torus Lf),
      Real.exp (-(cE / (1 + Real.log β ^ 2) / 2 * (pdist e₂.1 e.1 : ℝ))) ≤ cPk cE * Real.log β ^ 16 :=
    fun e₂ => sum_exp_kappa_le hcE hL1 e₂.1
  have hCβ : 0 ≤ CE * β ^ CE := by positivity
  set a := min r (min (c₀ / 2) (cE / (1 + Real.log β ^ 2) / 2)) with ha_def
  have ha : 0 ≤ a := le_min hr.le (le_min (by positivity) (by positivity))
  have har : a ≤ r := min_le_left _ _
  have hac : a ≤ c₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haκ : a ≤ cE / (1 + Real.log β ^ 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrate : a0 / 2 * Real.log β ^ 3 ≤ a * (Real.log β ^ 5 / 2) := rate_le hr hc₀ hcE hL1
  have hL5 : 0 ≤ Real.log β ^ 5 / 2 := by positivity
  have hEa : Real.exp (-(a * (Real.log β ^ 5 / 2))) ≤ Real.exp (-(a0 / 2 * Real.log β ^ 3)) :=
    Real.exp_le_exp.2 (by linarith)
  have hEr : Real.exp (-(r * (Real.log β ^ 5 / 2))) ≤ Real.exp (-(a0 / 2 * Real.log β ^ 3)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hcP := cPk_nonneg hcE
  have hL16 : 0 ≤ Real.log β ^ 16 := by positivity
  -- the far `δ` terms
  have hTb : τp * (Real.exp (-(a * (Real.log β ^ 5 / 2))) * (C₀ * (CE * β ^ CE) * Kb * P2 *
      (cPk cE * Real.log β ^ 16))) ≤
      Mb * (Real.log β ^ (kτ + 16) * Real.exp (-(a0 / 2 * Real.log β ^ 3)) * β ^ CE) := by
    have hB0 : 0 ≤ C₀ * (CE * β ^ CE) * Kb * P2 * (cPk cE * Real.log β ^ 16) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hCβ) hKb0) hP2) (mul_nonneg hcP hL16)
    calc τp * (Real.exp (-(a * (Real.log β ^ 5 / 2))) * (C₀ * (CE * β ^ CE) * Kb * P2 *
          (cPk cE * Real.log β ^ 16)))
        ≤ (cτ * Real.log β ^ kτ) * (Real.exp (-(a0 / 2 * Real.log β ^ 3)) *
            (C₀ * (CE * β ^ CE) * Kb * P2 * (cPk cE * Real.log β ^ 16))) :=
          mul_le_mul hτp (mul_le_mul_of_nonneg_right hEa hB0) (mul_nonneg (Real.exp_pos _).le hB0)
            (hτp0.trans hτp)
      _ = _ := by rw [hMb_def]; ring
  have hX0 : 0 ≤ Real.log β ^ (kτ + 16) * Real.exp (-(a0 / 2 * Real.log β ^ 3)) := by positivity
  have hMb0 : 0 ≤ Mb := mul_nonneg hcτ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀ hCE) hKb0) hP2) hcP)
  refine ⟨fun ε' hε' => ?_, fun v => ?_⟩
  · have hτ : 0 ≤ CT (ε' / 2) * β ^ (-u + ε' / 2) := mul_nonneg (hCT _) (by positivity)
    have hs := (sums_le hP hr.le hKb hRΓ0 hRΓ hc₀ hC₀ hΓd hY o' hL1 hLb hYo hτp0 hτ hCβ ha har hac haκ hg FS
      (hn (ε' / 2) (half_pos hε')) (hf (ε' / 2) (half_pos hε'))).1
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    show _ ≤ (feM N d : ℝ) * (Mn ε' * Kl ε' + Mb * K1) * β ^ (-u + ε')
    rw [mul_assoc (feM N d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hKl := Classical.choose_spec (hlog ε' hε')
    have hKle : Kl ε' = Classical.choose (hlog ε' hε') := by simp only [hKl_def, dif_pos hε']
    have hlogb : Real.log β ^ (kτ + 40) ≤ Kl ε' * β ^ (ε' / 2) := by
      rw [hKle, ← Real.rpow_natCast]; exact hKl.2 β hβ1
    have hn' := near_terms_le d hτp0 hτp hτ hL1 hW hZ (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith) : Real.exp (-(r * (Real.log β ^ 5 / 2))) ≤ 1)
    have hβe : β ^ (ε' / 2) * β ^ (-u + ε' / 2) = β ^ (-u + ε') := by
      rw [← Real.rpow_add hβ0]; ring_nf
    have hMn0 : 0 ≤ Mn ε' := by
      simp only [hMn_def]; exact mul_nonneg (mul_nonneg hcτ (hCT _)) (by positivity)
    have hA : τp * (CT (ε' / 2) * β ^ (-u + ε' / 2)) * ((d + 1 + (1 + Real.log β ^ 5) ^ 8 * W) * Z) +
        τp * (CT (ε' / 2) * β ^ (-u + ε' / 2)) * (Real.exp (-(r * (Real.log β ^ 5 / 2))) * ((d + 1) * Z)) ≤
        Mn ε' * Kl ε' * β ^ (-u + ε') := by
      refine hn'.trans ?_
      calc cτ * (CT (ε' / 2) * β ^ (-u + ε' / 2)) * ((2 * (d + 1) + 2 ^ 8 * W) * Z) * Real.log β ^ (kτ + 40)
          = Mn ε' * Real.log β ^ (kτ + 40) * β ^ (-u + ε' / 2) := by simp only [hMn_def]; ring
        _ ≤ Mn ε' * (Kl ε' * β ^ (ε' / 2)) * β ^ (-u + ε' / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogb hMn0) (by positivity)
        _ = Mn ε' * Kl ε' * (β ^ (ε' / 2) * β ^ (-u + ε' / 2)) := by ring
        _ = _ := by rw [hβe]
    have hB : τp * (Real.exp (-(a * (Real.log β ^ 5 / 2))) * (C₀ * (CE * β ^ CE) * Kb * P2 *
        (cPk cE * Real.log β ^ 16))) ≤ Mb * K1 * β ^ (-u + ε') := by
      refine hTb.trans ?_
      have h1 := hS1 β hβ0 hL1
      have h2 : β ^ (-u) ≤ β ^ (-u + ε') := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      calc Mb * (Real.log β ^ (kτ + 16) * Real.exp (-(a0 / 2 * Real.log β ^ 3)) * β ^ CE)
          ≤ Mb * (K1 * β ^ (-u)) := mul_le_mul_of_nonneg_left h1 hMb0
        _ ≤ Mb * (K1 * β ^ (-u + ε')) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK1) hMb0
        _ = _ := by ring
    have e : (Mn ε' * Kl ε' + Mb * K1) * β ^ (-u + ε') = Mn ε' * Kl ε' * β ^ (-u + ε') + Mb * K1 * β ^ (-u + ε') := by
      ring
    rw [e]
    linarith
  · have hτ : 0 ≤ CT 1 * β ^ (-u + 1) := mul_nonneg (hCT _) (by positivity)
    have hs := (sums_le hP hr.le hKb hRΓ0 hRΓ hc₀ hC₀ hΓd hY o' hL1 hLb hYo hτp0 hτ hCβ ha har hac haκ hg FS
      (hn 1 one_pos) (hf 1 one_pos)).2
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    show _ ≤ (feM N d : ℝ) * ((Ma + Mb) * K2 v) * β ^ (-v)
    rw [mul_assoc (feM N d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨hK20, hK2⟩ := Classical.choose_spec (hS2 v)
    set X := Real.log β ^ (kτ + 16) * Real.exp (-(a0 / 2 * Real.log β ^ 3)) * β ^ (1 + CE) with hX_def
    have hXK : X ≤ K2 v * β ^ (-v) := hK2 β hβ0 hL1
    have hβC : β ^ CE ≤ β ^ (1 + CE) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hβu : β ^ (-u + 1) ≤ β ^ (1 + CE) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have hLk : Real.log β ^ kτ ≤ Real.log β ^ (kτ + 16) := pow_le_pow_right₀ hL1 (by omega)
    have hA : τp * (CT 1 * β ^ (-u + 1)) * (Real.exp (-(r * (Real.log β ^ 5 / 2))) * ((d + 1) * Z)) ≤ Ma * X := by
      have hd : (0 : ℝ) ≤ (d + 1) * Z := mul_nonneg (by positivity) hZ
      have hc16 : 0 ≤ cτ * Real.log β ^ (kτ + 16) := mul_nonneg hcτ (pow_nonneg (by linarith) _)
      calc τp * (CT 1 * β ^ (-u + 1)) * (Real.exp (-(r * (Real.log β ^ 5 / 2))) * ((d + 1) * Z))
          ≤ (cτ * Real.log β ^ (kτ + 16)) * (CT 1 * β ^ (1 + CE)) *
              (Real.exp (-(a0 / 2 * Real.log β ^ 3)) * ((d + 1) * Z)) := by
            refine mul_le_mul (mul_le_mul (hτp.trans (mul_le_mul_of_nonneg_left hLk hcτ))
              (mul_le_mul_of_nonneg_left hβu (hCT _)) hτ hc16)
              (mul_le_mul_of_nonneg_right hEr hd) (mul_nonneg (Real.exp_pos _).le hd)
              (mul_nonneg hc16 (mul_nonneg (hCT _) (Real.rpow_nonneg hβ0.le _)))
        _ = Ma * X := by rw [hMa_def, hX_def]; ring
    have hB : τp * (Real.exp (-(a * (Real.log β ^ 5 / 2))) * (C₀ * (CE * β ^ CE) * Kb * P2 *
        (cPk cE * Real.log β ^ 16))) ≤ Mb * X :=
      hTb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβC hX0) hMb0)
    have hMa0 : 0 ≤ Ma := mul_nonneg hcτ (mul_nonneg (hCT _) (mul_nonneg (by positivity) hZ))
    calc τp * (CT 1 * β ^ (-u + 1)) * (Real.exp (-(r * (Real.log β ^ 5 / 2))) * ((d + 1) * Z)) +
          τp * (Real.exp (-(a * (Real.log β ^ 5 / 2))) * (C₀ * (CE * β ^ CE) * Kb * P2 *
            (cPk cE * Real.log β ^ 16)))
        ≤ Ma * X + Mb * X := add_le_add hA hB
      _ = (Ma + Mb) * X := (add_mul _ _ _).symm
      _ ≤ (Ma + Mb) * (K2 v * β ^ (-v)) := mul_le_mul_of_nonneg_left hXK (add_nonneg hMa0 hMb0)
      _ = _ := by ring

end YMFlow.M2.Proofs.Polynomials
