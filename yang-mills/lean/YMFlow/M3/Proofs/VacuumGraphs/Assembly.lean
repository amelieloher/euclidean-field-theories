module

public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Laplace.RQ15

/-!
# The assembly: uniqueness of the coefficients of an asymptotic expansion

`coef_unique`: if `X(s) = s⁻²A + B + s²C + O(s³)` and `X(s) = s⁻²A' + B' + s²C' + s⁴E + O(s⁶)` as `s → 0⁺`,
then `A = A'`, `B = B'`, `C = C'`. `assemble`: from `IsLaplaceCoeffs` (with `β = s⁻²`) and the expansion
`ExpandAt` of `-log laplaceIntV` with the coefficient `graphSumT` of `β⁻¹` at every coarse field near the flat
field, `F₂ - graphSumT` is the same number at every such field: `κ = F₂(1) - graphSumT(1)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow

theorem eq_zero_of_le_mul {x M s₁ : ℝ} (hs₁ : 0 < s₁) (h : ∀ s, 0 < s → s ≤ s₁ → |x| ≤ M * s) : x = 0 := by
  by_contra hx
  have hx0 : 0 < |x| := abs_pos.2 hx
  set s := min s₁ (|x| / (|M| + 1)) with hs
  have hs0 : 0 < s := lt_min hs₁ (by positivity)
  have h1 := h s hs0 (min_le_left _ _)
  have h2 : s ≤ |x| / (|M| + 1) := min_le_right _ _
  have h3 : M * s ≤ |M| * s := mul_le_mul_of_nonneg_right (le_abs_self M) hs0.le
  have h4 : (|M| + 1) * s ≤ |x| := by rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  nlinarith

/-- **Uniqueness of the coefficients** of an asymptotic expansion in `s → 0⁺`. -/
theorem coef_unique {X : ℝ → ℝ} {A B C A' B' C' E K₁ K₂ s₁ : ℝ} (hs₁ : 0 < s₁)
    (h1 : ∀ s, 0 < s → s ≤ s₁ → |X s - ((s ^ 2)⁻¹ * A + B + s ^ 2 * C)| ≤ K₁ * s ^ 3)
    (h2 : ∀ s, 0 < s → s ≤ s₁ → |X s - ((s ^ 2)⁻¹ * A' + B' + s ^ 2 * C' + s ^ 4 * E)| ≤ K₂ * s ^ 6) :
    A = A' ∧ B = B' ∧ C = C' := by
  set s₂ := min s₁ 1 with hs₂
  have hs₂0 : 0 < s₂ := lt_min hs₁ one_pos
  set K := |K₁| + |K₂| with hK
  -- the difference `d s = s⁻²ΔA + ΔB + s²ΔC - s⁴E` is `O(s³)`
  have hd : ∀ s, 0 < s → s ≤ s₂ →
      |(s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E| ≤ K * s ^ 3 := by
    intro s hs hss
    have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
    have e1 := h1 s hs (hss.trans (min_le_left _ _))
    have e2 := h2 s hs (hss.trans (min_le_left _ _))
    have hs6 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    have e : (s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E =
        (X s - ((s ^ 2)⁻¹ * A' + B' + s ^ 2 * C' + s ^ 4 * E)) - (X s - ((s ^ 2)⁻¹ * A + B + s ^ 2 * C)) := by ring
    rw [e]
    calc _ ≤ |X s - ((s ^ 2)⁻¹ * A' + B' + s ^ 2 * C' + s ^ 4 * E)| + |X s - ((s ^ 2)⁻¹ * A + B + s ^ 2 * C)| :=
          abs_sub _ _
      _ ≤ K₂ * s ^ 6 + K₁ * s ^ 3 := add_le_add e2 e1
      _ ≤ |K₂| * s ^ 3 + |K₁| * s ^ 3 :=
          add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self K₂) (by positivity)).trans
              (mul_le_mul_of_nonneg_left hs6 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity))
      _ = K * s ^ 3 := by ring
  have hA : A = A' := by
    refine sub_eq_zero.1 (eq_zero_of_le_mul hs₂0 (M := K + |B - B'| + |C - C'| + |E|) fun s hs hss => ?_)
    have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
    have h := hd s hs hss
    have e : A - A' = s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E) -
        s ^ 2 * (B - B') - s ^ 4 * (C - C') + s ^ 6 * E := by field_simp; ring
    rw [e]
    have p2 : s ^ 2 ≤ s := by nlinarith
    have p3 : s ^ 3 ≤ 1 := pow_le_one₀ hs.le hs1
    have p4 : s ^ 4 ≤ s := by nlinarith [pow_le_one₀ (n := 3) hs.le hs1]
    have p6 : s ^ 6 ≤ s := by nlinarith [pow_le_one₀ (n := 5) hs.le hs1]
    have q1 : |s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E)| ≤ K * s := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ s * (K * s ^ 3) := mul_le_mul p2 h (abs_nonneg _) hs.le
        _ ≤ s * K := by gcongr; exact mul_le_of_le_one_right (by positivity) p3
        _ = K * s := by ring
    have q2 : |s ^ 2 * (B - B')| ≤ |B - B'| * s := by
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr
    have q3 : |s ^ 4 * (C - C')| ≤ |C - C'| * s := by
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr
    have q4 : |s ^ 6 * E| ≤ |E| * s := by
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr
    calc _ ≤ |s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E)| +
          |s ^ 2 * (B - B')| + |s ^ 4 * (C - C')| + |s ^ 6 * E| := by
          have t1 := abs_sub (s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E) -
            s ^ 2 * (B - B')) (s ^ 4 * (C - C'))
          have t2 := abs_sub (s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E))
            (s ^ 2 * (B - B'))
          have t3 := abs_add_le (s ^ 2 * ((s ^ 2)⁻¹ * (A - A') + (B - B') + s ^ 2 * (C - C') - s ^ 4 * E) -
            s ^ 2 * (B - B') - s ^ 4 * (C - C')) (s ^ 6 * E)
          linarith
      _ ≤ K * s + |B - B'| * s + |C - C'| * s + |E| * s := by linarith
      _ = (K + |B - B'| + |C - C'| + |E|) * s := by ring
  subst hA
  have hB : B = B' := by
    refine sub_eq_zero.1 (eq_zero_of_le_mul hs₂0 (M := K + |C - C'| + |E|) fun s hs hss => ?_)
    have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
    have h := hd s hs hss
    simp only [sub_self, mul_zero, zero_add] at h
    have e : B - B' = ((B - B') + s ^ 2 * (C - C') - s ^ 4 * E) - s ^ 2 * (C - C') + s ^ 4 * E := by ring
    rw [e]
    have p2 : s ^ 2 ≤ s := by nlinarith
    have p3 : s ^ 3 ≤ s := by nlinarith [pow_le_one₀ (n := 2) hs.le hs1]
    have p4 : s ^ 4 ≤ s := by nlinarith [pow_le_one₀ (n := 3) hs.le hs1]
    have q2 : |s ^ 2 * (C - C')| ≤ |C - C'| * s := by
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr
    have q3 : |s ^ 4 * E| ≤ |E| * s := by
      rw [abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr
    have q1 : K * s ^ 3 ≤ K * s := mul_le_mul_of_nonneg_left p3 (by positivity)
    have t1 := abs_sub ((B - B') + s ^ 2 * (C - C') - s ^ 4 * E) (s ^ 2 * (C - C'))
    have t2 := abs_add_le ((B - B') + s ^ 2 * (C - C') - s ^ 4 * E - s ^ 2 * (C - C')) (s ^ 4 * E)
    nlinarith
  subst hB
  refine ⟨rfl, rfl, sub_eq_zero.1 (eq_zero_of_le_mul hs₂0 (M := K + |E|) fun s hs hss => ?_)⟩
  have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
  have h := hd s hs hss
  simp only [sub_self, mul_zero, zero_add] at h
  have e : C - C' = (s ^ 2)⁻¹ * (s ^ 2 * (C - C') - s ^ 4 * E) + s ^ 2 * E := by field_simp; ring
  rw [e]
  have hs2 : 0 < s ^ 2 := by positivity
  have q1 : |(s ^ 2)⁻¹ * (s ^ 2 * (C - C') - s ^ 4 * E)| ≤ K * s := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs2), inv_mul_le_iff₀ hs2]
    calc _ ≤ K * s ^ 3 := h
      _ = s ^ 2 * (K * s) := by ring
  have q2 : |s ^ 2 * E| ≤ |E| * s := by
    rw [abs_mul, abs_of_pos hs2, mul_comm]; gcongr; nlinarith
  calc _ ≤ |(s ^ 2)⁻¹ * (s ^ 2 * (C - C') - s ^ 4 * E)| + |s ^ 2 * E| := abs_add_le _ _
    _ ≤ K * s + |E| * s := add_le_add q1 q2
    _ = (K + |E|) * s := by ring

theorem rpow_inv_sq {s : ℝ} (hs : 0 < s) (k : ℕ) : ((s ^ 2)⁻¹) ^ (-(k : ℝ)) = s ^ (2 * k) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv, ← pow_mul]

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The expansion of `-log laplaceIntV` at the coarse field `V` in `s = β^{-1/2}`, with the coefficient
`graphSumT` of `s² = β⁻¹` at every critical point `U` (`D log s` with one `D` for all fields). -/
def ExpandAt (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+) (c' : ℝ) {T : Type}
    {TT : ℕ+ → Type} (G : GaugeCond N T TT) (H : HaarChart N) (D : ℝ) (V : Field (Torus Lc) (SU N)) : Prop :=
  ∀ (Lf : ℕ+) (U : Field (Torus Lf) (SU N)), IsCriticalT K (W 0) c' V U →
    ∃ A₁ A₀ C s₁ : ℝ, 0 < s₁ ∧ ∀ s, 0 < s → s ≤ s₁ →
      |-Real.log (laplaceIntV K W Lc c' ((s ^ 2)⁻¹) V) - ((s ^ 2)⁻¹ * A₁ + D * Real.log s + A₀ +
        s ^ 2 * graphSumT K (W 0) (W 1) (W 2) H V U (G.tgT Lf) (G.onT Lf) 2 le_rfl)| ≤ C * s ^ 3

/-- The expansion of `IsLaplaceCoeffs` at the radius `c'`. -/
def FExp (K : Construction N ε) (W : Fin 3 → LocalAction N c Cj) (Lc : ℕ+) (c' : ℝ)
    (F : Fin 4 → Field (Torus Lc) (SU N) → ℝ) : Prop :=
  ∃ (c'' C β₀ : ℝ) (κ : ℝ → ℝ), 0 < c'' ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ V : Field (Torus Lc) (SU N),
    (∀ f, absSU (V f) ≤ c'') →
      0 < laplaceIntV K W Lc c' β V ∧
      |-Real.log (laplaceIntV K W Lc c' β V) - κ β - ∑ h : Fin 4, β ^ ((1 : ℝ) - h) * F h V| ≤ C * β ^ (-3 : ℝ)

/-- `FExp` in the variable `s = β^{-1/2}`. -/
theorem fexp_s {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ+} {c' : ℝ}
    {F : Fin 4 → Field (Torus Lc) (SU N) → ℝ} (hF : FExp K W Lc c' F) :
    ∃ (c'' C s₁ : ℝ) (κ : ℝ → ℝ), 0 < c'' ∧ 0 < s₁ ∧ ∀ s, 0 < s → s ≤ s₁ → ∀ V : Field (Torus Lc) (SU N),
      (∀ f, absSU (V f) ≤ c'') →
      |-Real.log (laplaceIntV K W Lc c' ((s ^ 2)⁻¹) V) - κ ((s ^ 2)⁻¹) -
        ((s ^ 2)⁻¹ * F 0 V + F 1 V + s ^ 2 * F 2 V + s ^ 4 * F 3 V)| ≤ C * s ^ 6 := by
  obtain ⟨c'', C, β₀, κ, hc'', hβ₀, h⟩ := hF
  refine ⟨c'', C, Real.sqrt β₀⁻¹, κ, hc'', Real.sqrt_pos.2 (inv_pos.2 hβ₀), fun s hs hss V hV => ?_⟩
  have hs2 : s ^ 2 ≤ β₀⁻¹ := by
    have := pow_le_pow_left₀ hs.le hss 2
    rwa [Real.sq_sqrt (inv_pos.2 hβ₀).le] at this
  have hβ : β₀ ≤ (s ^ 2)⁻¹ := by
    rw [le_inv_comm₀ hβ₀ (by positivity)]; exact hs2
  have := (h _ hβ V hV).2
  have e : ((s ^ 2)⁻¹) ^ (-3 : ℝ) = s ^ 6 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, rpow_inv_sq hs]
  rw [e, YMFlow.Lib.Laplace.sum_four_rpow hs (fun h => F h V)] at this
  exact this

/-- The difference of two expansions with the same `D log s`. -/
theorem diff_expand {x y a₁ a₀ g b₁ b₀ g' D C C' s : ℝ}
    (hx : |x - ((s ^ 2)⁻¹ * a₁ + D * Real.log s + a₀ + s ^ 2 * g)| ≤ C * s ^ 3)
    (hy : |y - ((s ^ 2)⁻¹ * b₁ + D * Real.log s + b₀ + s ^ 2 * g')| ≤ C' * s ^ 3) :
    |(x - y) - ((s ^ 2)⁻¹ * (a₁ - b₁) + (a₀ - b₀) + s ^ 2 * (g - g'))| ≤ (C + C') * s ^ 3 := by
  have e : (x - y) - ((s ^ 2)⁻¹ * (a₁ - b₁) + (a₀ - b₀) + s ^ 2 * (g - g')) =
      (x - ((s ^ 2)⁻¹ * a₁ + D * Real.log s + a₀ + s ^ 2 * g)) -
        (y - ((s ^ 2)⁻¹ * b₁ + D * Real.log s + b₀ + s ^ 2 * g')) := by ring
  rw [e, add_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

/-- The difference of two `IsLaplaceCoeffs` expansions with the same `κ β`. -/
theorem diff_fexp {x y k a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ C s : ℝ}
    (hx : |x - k - ((s ^ 2)⁻¹ * a₀ + a₁ + s ^ 2 * a₂ + s ^ 4 * a₃)| ≤ C * s ^ 6)
    (hy : |y - k - ((s ^ 2)⁻¹ * b₀ + b₁ + s ^ 2 * b₂ + s ^ 4 * b₃)| ≤ C * s ^ 6) :
    |(x - y) - ((s ^ 2)⁻¹ * (a₀ - b₀) + (a₁ - b₁) + s ^ 2 * (a₂ - b₂) + s ^ 4 * (a₃ - b₃))| ≤
      (C + C) * s ^ 6 := by
  have e : (x - y) - ((s ^ 2)⁻¹ * (a₀ - b₀) + (a₁ - b₁) + s ^ 2 * (a₂ - b₂) + s ^ 4 * (a₃ - b₃)) =
      (x - k - ((s ^ 2)⁻¹ * a₀ + a₁ + s ^ 2 * a₂ + s ^ 4 * a₃)) -
        (y - k - ((s ^ 2)⁻¹ * b₀ + b₁ + s ^ 2 * b₂ + s ^ 4 * b₃)) := by ring
  rw [e, add_mul]
  exact (abs_sub _ _).trans (add_le_add hx hy)

/-- **The assembly.** The expansion of `IsLaplaceCoeffs` and the graph expansion `ExpandAt` at every coarse
field near the flat field (with a critical point `U₀` of the flat field) give `F₂ = graphSumT + κ`. -/
theorem assemble {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ+} {c' : ℝ}
    {F : Fin 4 → Field (Torus Lc) (SU N) → ℝ} {T : Type} {TT : ℕ+ → Type} {G : GaugeCond N T TT}
    {H : HaarChart N} {D c₁ : ℝ} (hN : 1 ≤ N) (hF : FExp K W Lc c' F) (hc₁ : 0 < c₁)
    (hE : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ c₁) → ExpandAt K W Lc c' G H D V)
    {Lf₀ : ℕ+} {U₀ : Field (Torus Lf₀) (SU N)} (hU₀ : IsCriticalT K (W 0) c' (1 : Field (Torus Lc) (SU N)) U₀) :
    ∃ c'' : ℝ, 0 < c'' ∧ ∃ κ : ℝ, ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ c'') →
      ∀ (Lf : ℕ+) (U : Field (Torus Lf) (SU N)), IsCriticalT K (W 0) c' V U →
        F 2 V = graphSumT K (W 0) (W 1) (W 2) H V U (G.tgT Lf) (G.onT Lf) 2 le_rfl + κ := by
  obtain ⟨cF, CF, sF, κf, hcF, hsF, hFs⟩ := fexp_s hF
  have h1 : ∀ f : Link (Torus Lc), absSU ((1 : Field (Torus Lc) (SU N)) f) ≤ min cF c₁ := fun f => by
    rw [show (1 : Field (Torus Lc) (SU N)) f = 1 from rfl, YMFlow.Lib.Critical.absSU_one hN]
    exact (lt_min hcF hc₁).le
  refine ⟨min cF c₁, lt_min hcF hc₁,
    F 2 1 - graphSumT K (W 0) (W 1) (W 2) H (1 : Field (Torus Lc) (SU N)) U₀ (G.tgT Lf₀) (G.onT Lf₀) 2 le_rfl, fun V hV Lf U hU => ?_⟩
  have hVc : ∀ f, absSU (V f) ≤ c₁ := fun f => (hV f).trans (min_le_right _ _)
  have hVF : ∀ f, absSU (V f) ≤ cF := fun f => (hV f).trans (min_le_left _ _)
  have h1c : ∀ f, absSU ((1 : Field (Torus Lc) (SU N)) f) ≤ c₁ := fun f => (h1 f).trans (min_le_right _ _)
  have h1F : ∀ f, absSU ((1 : Field (Torus Lc) (SU N)) f) ≤ cF := fun f => (h1 f).trans (min_le_left _ _)
  obtain ⟨A₁, A₀, C, s₁, hs₁, hX⟩ := hE V hVc Lf U hU
  obtain ⟨B₁, B₀, C', s₁', hs₁', hY⟩ := hE 1 h1c Lf₀ U₀ hU₀
  set s₂ := min (min s₁ s₁') sF with hs₂
  have hs₂0 : 0 < s₂ := lt_min (lt_min hs₁ hs₁') hsF
  have r := (coef_unique hs₂0
    (X := fun s => -Real.log (laplaceIntV K W Lc c' ((s ^ 2)⁻¹) V) -
      -Real.log (laplaceIntV K W Lc c' ((s ^ 2)⁻¹) (1 : Field (Torus Lc) (SU N))))
    (fun s hs hss => diff_expand
      (hX s hs (hss.trans ((min_le_left _ _).trans (min_le_left _ _))))
      (hY s hs (hss.trans ((min_le_left _ _).trans (min_le_right _ _)))))
    (fun s hs hss => diff_fexp
      (hFs s hs (hss.trans (min_le_right _ _)) V hVF)
      (hFs s hs (hss.trans (min_le_right _ _)) 1 h1F))).2.2
  linarith

end YMFlow.M3.Proofs.VacuumGraphs
