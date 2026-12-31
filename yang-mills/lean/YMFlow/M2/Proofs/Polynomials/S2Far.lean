module

public import YMFlow.M2.Proofs.Polynomials.S2Rate

/-!
# Polynomials, helper (Step 2): the sums of the bound of `F_e` over the links far from `𝒴`

For the links `e` at distance at least `R₀` from `𝒴`:
* the terms with a derivative of the polynomial factor at `e`:
  `Σ_e Σ_k |Γ(e₁,e₂)| Σ_a |∂_{e,a}br_k| ≤ e^{-rR₀}(d+1) R_Γ K_b` (`sumA_le`);
* the terms with the decay `e^{-κ|e₂-e|}` of the derivatives of `𝓡`:
  `Σ_e Σ_k |Γ(e₁,e₂)| |br_k| C_β e^{-κ|e₂-e|} ≤ e^{-aR₀} C₀ C_β K_b (4ptSum(c₀/2)) (4ptSum(κ/2))` for
  `a ≤ r, c₀/2, κ/2` (`sumB_le`), from `|e - 𝒴| ≤ |e₁ - 𝒴| + |e₁ - e₂| + |e₂ - e|`.
Here `K_b` bounds the weighted norms of the brackets (`sum_tot_bracket_le`).
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

section Far

variable {Yset : Finset (Pt (Torus Lf))} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
  {J : Link (Torus Lf) → Link (Torus Lc) → ℝ} {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}
  {r : ℝ} (hr : 0 ≤ r) {Kb : ℝ}
  (hKb : ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
    YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d ≤ Kb)

include hKb in
/-- The sum over the terms of the products with the bracket norms. -/
theorem sum_gT_tot_le {RΓ : ℝ} (hRΓ0 : 0 ≤ RΓ) (hRΓ : ∀ e, ∑ e', |Γ e e'| ≤ RΓ) :
    ∑ k : TIdx Lf N, |gT Γ k| *
        YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset k.1.1) (Q0 Γ J P k) d ≤ RΓ * Kb := by
  rw [sum_TIdx]
  simp only [gT, Q0]
  have h1 : ∀ e₁ : Link (Torus Lf), ∑ e₂ : Link (Torus Lf), ∑ α : LieIdx N, |Γ e₁ e₂| *
      YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset e₁.1) (MFam.bracket Γ J P e₁ α) d ≤
      RΓ * ∑ α : LieIdx N,
        YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset e₁.1) (MFam.bracket Γ J P e₁ α) d := by
    intro e₁
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hRΓ e₁)
      (Finset.sum_nonneg fun _ _ => YMFlow.Lib.Poly.tot_nonneg _ _ _ _)
  refine (Finset.sum_le_sum fun e₁ _ => h1 e₁).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hKb hRΓ0

include hr hKb in
/-- **The far terms with a derivative of the polynomial factor at `e`.** -/
theorem sumA_le (hP : P.DegLE d) {RΓ : ℝ} (hRΓ0 : 0 ≤ RΓ) (hRΓ : ∀ e, ∑ e', |Γ e e'| ≤ RΓ)
    (S : Finset (Link (Torus Lf))) {R0 : ℝ} (hS : ∀ e ∈ S, R0 ≤ (posDistTo Yset e.1 : ℝ)) :
    ∑ e ∈ S, ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d ≤
      Real.exp (-(r * R0)) * ((d + 1) * (RΓ * Kb)) := by
  set tt := fun (ρ0 : ℕ) (F : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) =>
    YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r ρ0 F d
  have h1 : ∀ e ∈ S, ∀ k a, cs (Q1 Γ J P k e a) d ≤ Real.exp (-(r * R0)) * tt (posDistTo Yset e.1) (Q1 Γ J P k e a) :=
    fun e he k a => by
      refine (cs_le_tot (b := b) (Yset := Yset) hr (posDistTo Yset e.1) _ d).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (YMFlow.Lib.Poly.tot_nonneg _ _ _ _))
      have : (R0 : ℝ) ≤ posDistTo Yset e.1 := hS e he
      nlinarith
  have htt : ∀ ρ0 F, 0 ≤ tt ρ0 F := fun ρ0 F => YMFlow.Lib.Poly.tot_nonneg _ _ _ _
  calc ∑ e ∈ S, ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, cs (Q1 Γ J P k e a) d
      ≤ ∑ e ∈ S, ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, Real.exp (-(r * R0)) * tt (posDistTo Yset e.1) (Q1 Γ J P k e a) :=
        Finset.sum_le_sum fun e he => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => h1 e he k a) (abs_nonneg _)
    _ ≤ ∑ e, ∑ k : TIdx Lf N, |gT Γ k| * ∑ a, Real.exp (-(r * R0)) * tt (posDistTo Yset e.1) (Q1 Γ J P k e a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
          Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
            (Finset.sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (htt _ _))
    _ = Real.exp (-(r * R0)) * ∑ k : TIdx Lf N, |gT Γ k| *
          ∑ e : Link (Torus Lf), ∑ a, tt (posDistTo Yset e.1) (MFam.dfine (Q0 Γ J P k) e a) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Q1, ← Finset.mul_sum]
        ring
    _ ≤ Real.exp (-(r * R0)) * ∑ k : TIdx Lf N, |gT Γ k| * ((d + 1) * tt (posDistTo Yset k.1.1) (Q0 Γ J P k)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (Real.exp_pos _).le
        refine (sum_tot_dfine_le' (b := b) (Yset := Yset) r (Q0_degLE hP k)).trans ?_
        exact mul_le_mul_of_nonneg_left (tot_mono hr (Nat.zero_le _) _ d) (by positivity)
    _ = Real.exp (-(r * R0)) * ((d + 1) * ∑ k : TIdx Lf N, |gT Γ k| * tt (posDistTo Yset k.1.1) (Q0 Γ J P k)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ Real.exp (-(r * R0)) * ((d + 1) * (RΓ * Kb)) := by
        gcongr
        exact sum_gT_tot_le hKb hRΓ0 hRΓ

include hr hKb in
/-- **The far terms with the decay of the derivatives of `𝓡`.** -/
theorem sumB_le {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hΓd : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ))))
    (S : Finset (Link (Torus Lf))) {R0 : ℝ} (hS : ∀ e ∈ S, R0 ≤ (posDistTo Yset e.1 : ℝ))
    {κ a Cβ : ℝ} (ha0 : 0 ≤ a) (har : a ≤ r) (hac : a ≤ c₀ / 2) (haκ : a ≤ κ / 2) (hCβ : 0 ≤ Cβ)
    {Pκ : ℝ} (hg : ∀ e₂ : Link (Torus Lf), ∑ e : Link (Torus Lf), Real.exp (-(κ / 2 * (pdist e₂.1 e.1 : ℝ))) ≤ Pκ) :
    ∑ e ∈ S, ∑ k : TIdx Lf N, |gT Γ k| * (cs (Q0 Γ J P k) d *
        (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ))))) ≤
      Real.exp (-(a * R0)) * (C₀ * Cβ * Kb * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) * Pκ) := by
  set tt := fun (x : Link (Torus Lf)) (α : LieIdx N) =>
    YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d
  have htt : ∀ x α, 0 ≤ tt x α := fun x α => YMFlow.Lib.Poly.tot_nonneg _ _ _ _
  set g := fun (e₂ e : Link (Torus Lf)) => Real.exp (-(κ / 2 * (pdist e₂.1 e.1 : ℝ)))
  set h := fun (e₁ e₂ : Link (Torus Lf)) => Real.exp (-(c₀ / 2 * (pdist e₁.1 e₂.1 : ℝ)))
  set E := Real.exp (-(a * R0))
  have hpt : ∀ e ∈ S, ∀ e₁ e₂ : Link (Torus Lf), ∀ α : LieIdx N,
      |Γ e₁ e₂| * (cs (MFam.bracket Γ J P e₁ α) d * (Cβ * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ))))) ≤
        C₀ * Cβ * E * (tt e₁ α * (h e₁ e₂ * g e₂ e)) := by
    intro e he e₁ e₂ α
    have hcs := cs_le_tot (b := b) (Yset := Yset) hr (posDistTo Yset e₁.1) (MFam.bracket Γ J P e₁ α) d
    have hΓ := hΓd e₁ e₂
    have t1 := YMFlow.Lib.LatticeSym.posDistTo_le Yset e₁.1 e₂.1
    have t2 := YMFlow.Lib.LatticeSym.posDistTo_le Yset e₂.1 e.1
    have hR : (R0 : ℝ) ≤ (posDistTo Yset e₁.1 : ℝ) + (pdist e₁.1 e₂.1 : ℝ) + (pdist e₂.1 e.1 : ℝ) := by
      have := hS e he
      have h3 : (posDistTo Yset e.1 : ℝ) ≤ (posDistTo Yset e₁.1 : ℝ) + (pdist e₁.1 e₂.1 : ℝ) + (pdist e₂.1 e.1 : ℝ) := by
        exact_mod_cast (show posDistTo Yset e.1 ≤ posDistTo Yset e₁.1 + pdist e₁.1 e₂.1 + pdist e₂.1 e.1 by omega)
      linarith
    have p1 : (0 : ℝ) ≤ posDistTo Yset e₁.1 := Nat.cast_nonneg _
    have p2 : (0 : ℝ) ≤ pdist e₁.1 e₂.1 := Nat.cast_nonneg _
    have p3 : (0 : ℝ) ≤ pdist e₂.1 e.1 := Nat.cast_nonneg _
    have hexp : Real.exp (-(r * (posDistTo Yset e₁.1 : ℝ))) * Real.exp (-(c₀ * (pdist e₁.1 e₂.1 : ℝ))) *
        Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ))) ≤ E * (h e₁ e₂ * g e₂ e) := by
      simp only [E, h, g, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left hR ha0]
    have htt0 := htt e₁ α
    calc |Γ e₁ e₂| * (cs (MFam.bracket Γ J P e₁ α) d * (Cβ * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ)))))
        ≤ (C₀ * Real.exp (-(c₀ * (pdist e₁.1 e₂.1 : ℝ)))) *
            ((Real.exp (-(r * (posDistTo Yset e₁.1 : ℝ))) * tt e₁ α) *
              (Cβ * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ))))) := by
          refine mul_le_mul hΓ (mul_le_mul_of_nonneg_right hcs (by positivity)) (mul_nonneg (cs_nonneg _ _) (by positivity)) (by positivity)
      _ = C₀ * Cβ * tt e₁ α * (Real.exp (-(r * (posDistTo Yset e₁.1 : ℝ))) *
            Real.exp (-(c₀ * (pdist e₁.1 e₂.1 : ℝ))) * Real.exp (-(κ * (pdist e₂.1 e.1 : ℝ)))) := by ring
      _ ≤ C₀ * Cβ * tt e₁ α * (E * (h e₁ e₂ * g e₂ e)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C₀ * Cβ * E * (tt e₁ α * (h e₁ e₂ * g e₂ e)) := by ring
  have hh : ∀ e₁, ∑ e₂ : Link (Torus Lf), h e₁ e₂ ≤ 4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2) := fun e₁ =>
    YMFlow.Lib.LatticeSym.sum_link_le Lf (half_pos hc₀) e₁.1
  have hP1 : 0 ≤ Pκ :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hg (Classical.arbitrary _))
  have hP2 : 0 ≤ 4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hh (Classical.arbitrary _))
  have hKb0 : 0 ≤ Kb := (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun α _ => htt x α).trans hKb
  set P1 := Pκ
  set P2 := 4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)
  have hk : ∀ k : TIdx Lf N, ∑ e ∈ S, |gT Γ k| * (cs (Q0 Γ J P k) d *
      (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ))))) ≤ C₀ * Cβ * E * P1 * (tt k.1 k.2.2 * h k.1 k.2.1) := by
    intro k
    calc ∑ e ∈ S, |gT Γ k| * (cs (Q0 Γ J P k) d * (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ)))))
        ≤ ∑ e ∈ S, C₀ * Cβ * E * (tt k.1 k.2.2 * (h k.1 k.2.1 * g k.2.1 e)) :=
          Finset.sum_le_sum fun e he => hpt e he k.1 k.2.1 k.2.2
      _ = C₀ * Cβ * E * (tt k.1 k.2.2 * h k.1 k.2.1) * ∑ e ∈ S, g k.2.1 e := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ C₀ * Cβ * E * (tt k.1 k.2.2 * h k.1 k.2.1) * P1 := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun e _ _ => (Real.exp_pos _).le).trans (hg k.2.1)) ?_
          have := htt k.1 k.2.2
          positivity
      _ = _ := by ring
  calc ∑ e ∈ S, ∑ k : TIdx Lf N, |gT Γ k| * (cs (Q0 Γ J P k) d *
        (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ)))))
      = ∑ k : TIdx Lf N, ∑ e ∈ S, |gT Γ k| * (cs (Q0 Γ J P k) d *
        (Cβ * Real.exp (-(κ * (pdist k.2.1.1 e.1 : ℝ))))) := Finset.sum_comm
    _ ≤ ∑ k : TIdx Lf N, C₀ * Cβ * E * P1 * (tt k.1 k.2.2 * h k.1 k.2.1) := Finset.sum_le_sum fun k _ => hk k
    _ = C₀ * Cβ * E * P1 * ∑ e₁ : Link (Torus Lf), ∑ α : LieIdx N, tt e₁ α * ∑ e₂ : Link (Torus Lf), h e₁ e₂ := by
        rw [sum_TIdx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C₀ * Cβ * E * P1 * ∑ e₁ : Link (Torus Lf), ∑ α : LieIdx N, tt e₁ α * P2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun α _ =>
          mul_le_mul_of_nonneg_left (hh e₁) (htt _ _)) (by positivity)
    _ ≤ C₀ * Cβ * E * P1 * (Kb * P2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp_rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hKb hP2
    _ = _ := by ring

end Far

end YMFlow.M2.Proofs.Polynomials
