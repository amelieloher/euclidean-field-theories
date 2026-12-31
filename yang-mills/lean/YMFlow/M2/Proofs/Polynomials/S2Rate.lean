module

public import YMFlow.M2.Proofs.Polynomials.S2Gauss
public import YMFlow.M2.Proofs.Polynomials.Consts
public import YMFlow.M2.Proofs.Polynomials.Lattice

/-!
# Polynomials, helper (Step 2): the coefficients of the brackets at a positive rate

For a polynomial local at `𝒴` with rate `ν` and `0 ≤ r ≤ min(ν, c₀/2)`: the rows of the slot kernel of
`A ↦ ϑA + (1-ϑ)JB` have weighted sums at most `1 + C₀ 4 ptSum(c₀/2)`, so (library `sum_nrm_bracket_le`) the brackets
`f_{[e₁]}` have coefficients decaying as `e^{-r dist(e₁, 𝒴)}`, and so do their derivatives at a link `e` in the
distance of `e`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial
open scoped ENNReal

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- **The weighted row sums of the slot kernel.** -/
theorem sum_slotTheta_exp_le (hb : (Lf : ℕ) = b * Lc) {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hr : r ≤ c₀ / 2)
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (a : Link (Torus Lf) ⊕ Link (Torus Lc)) :
    ∑ b', |slotTheta J ϑ a b'| * Real.exp (r * (pdist (posAllT b Lc Lf a) (posAllT b Lc Lf b') : ℕ)) ≤
      1 + C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) := by
  have hS : 0 ≤ C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) :=
    mul_nonneg hC₀ ((Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (YMFlow.Lib.LatticeSym.sum_link_le Lf (half_pos hc₀) (0 : Pt (Torus Lf))))
  rw [Fintype.sum_sum_type]
  rcases a with x | c'
  · have h1 : ∑ x' : Link (Torus Lf), |slotTheta J ϑ (Sum.inl x) (Sum.inl x')| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inl x')) : ℕ)) ≤ 1 := by
      rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [slotTheta, Ne.symm hx']) (by simp)]
      simp only [slotTheta, if_true, posAllT, YMFlow.Lib.Poly.pdist_self', Nat.cast_zero, mul_zero,
        Real.exp_zero, mul_one, abs_of_nonneg hϑ.1]
      exact hϑ.2
    have h2 : ∑ f : Link (Torus Lc), |slotTheta J ϑ (Sum.inl x) (Sum.inr f)| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inr f)) : ℕ)) ≤
        C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) := by
      have hf : ∀ f : Link (Torus Lc), |slotTheta J ϑ (Sum.inl x) (Sum.inr f)| *
          Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inl x)) (posAllT b Lc Lf (Sum.inr f)) : ℕ)) ≤
          C₀ * Real.exp (-(c₀ / 2 * (pdist x.1 (coarsePosT b Lf f.1) : ℝ))) := fun f => by
        simp only [slotTheta, posAllT, abs_mul, abs_of_nonneg (by linarith [hϑ.2] : (0 : ℝ) ≤ 1 - ϑ)]
        have hp : (0 : ℝ) ≤ (pdist x.1 (coarsePosT b Lf f.1) : ℝ) := Nat.cast_nonneg _
        have hJf := hJ x f
        calc (1 - ϑ) * |J x f| * Real.exp (r * (pdist x.1 (coarsePosT b Lf f.1) : ℝ))
            ≤ 1 * (C₀ * Real.exp (-(c₀ * (pdist x.1 (coarsePosT b Lf f.1) : ℝ)))) *
                Real.exp (c₀ / 2 * (pdist x.1 (coarsePosT b Lf f.1) : ℝ)) := by
              gcongr
              all_goals linarith [hϑ.1]
          _ = C₀ * Real.exp (-(c₀ / 2 * (pdist x.1 (coarsePosT b Lf f.1) : ℝ))) := by
              rw [one_mul, mul_assoc, ← Real.exp_add]
              congr 2
              ring
      refine (Finset.sum_le_sum fun f _ => hf f).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (YMFlow.Lib.LatticeSym.sum_coarse_le b hb (half_pos hc₀) x.1) hC₀
    linarith
  · have h1 : ∑ x' : Link (Torus Lf), |slotTheta J ϑ (Sum.inr c') (Sum.inl x')| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inr c')) (posAllT b Lc Lf (Sum.inl x')) : ℕ)) = 0 := by
      simp [slotTheta]
    have h2 : ∑ f : Link (Torus Lc), |slotTheta J ϑ (Sum.inr c') (Sum.inr f)| *
        Real.exp (r * (pdist (posAllT b Lc Lf (Sum.inr c')) (posAllT b Lc Lf (Sum.inr f)) : ℕ)) = 1 := by
      rw [Finset.sum_eq_single c' (fun f _ hf => by simp [slotTheta, Ne.symm hf]) (by simp)]
      simp [slotTheta, YMFlow.Lib.Poly.pdist_self']
    rw [h1, h2]
    linarith

/-- The total weighted norm of a polynomial at a rate below its rate of locality. -/
theorem ofReal_tot_le_polyLocNorm {Yset : Finset (Pt (Torus Lf))} {r ν : ℝ} (hr : 0 ≤ r) (hrν : r ≤ ν)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    ENNReal.ofReal (YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d) ≤
      polyLocNorm (posAllT b Lc Lf) Yset ν P := by
  unfold YMFlow.Lib.Poly.tot YMFlow.Lib.Poly.nrm
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun s _ => by positivity]
  refine (ENNReal.sum_le_tsum _).trans' (Finset.sum_le_sum fun a _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by positivity]
  refine (ENNReal.sum_le_tsum _).trans' (Finset.sum_le_sum fun s _ => ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.enorm_eq_ofReal_abs]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [Nat.zero_max]
  exact YMFlow.Lib.Poly.exp_le_exp_of hr hrν le_rfl

/-- A coefficient sum is at most `e^{-rρ₀}` times the weighted norm with the extra radius `ρ₀`. -/
theorem cs_le_tot {Yset : Finset (Pt (Torus Lf))} {r : ℝ} (hr : 0 ≤ r) (ρ0 : ℕ)
    (F : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    cs F d ≤ Real.exp (-(r * ρ0)) * YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r ρ0 F d := by
  unfold cs YMFlow.Lib.Poly.tot
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => YMFlow.Lib.Poly.sum_abs_le_nrm hr ρ0 _

/-- The weighted norm is monotone in the extra radius. -/
theorem tot_mono {Yset : Finset (Pt (Torus Lf))} {r : ℝ} (hr : 0 ≤ r) {ρ0 ρ1 : ℕ} (h : ρ0 ≤ ρ1)
    (F : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) :
    YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r ρ0 F d ≤ YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r ρ1 F d := by
  unfold YMFlow.Lib.Poly.tot YMFlow.Lib.Poly.nrm
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact YMFlow.Lib.Poly.exp_le_exp_of hr le_rfl (max_le_max h le_rfl)

/-- **The weighted norms of the brackets.** -/
theorem sum_tot_bracket_le (hb : (Lf : ℕ) = b * Lc) {Yset : Finset (Pt (Torus Lf))}
    {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    {c₀ C₀ r : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (hrc : r ≤ c₀ / 2)
    (hΓ : ∀ x y, |Γ x y| ≤ C₀)
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * (pdist e.1 (coarsePosT b Lf f.1) : ℝ))))
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ} (hP : P.DegLE d) :
    ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
        YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α) d ≤
      (d + 1) * ((1 + C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2))) ^ d *
        (YMFlow.Lib.Poly.heatC C₀ d * ((d + 1) * YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d))) := by
  set K := 1 + C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2))
  have hK1 : 1 ≤ K := by
    have : 0 ≤ C₀ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) :=
      mul_nonneg hC₀ ((Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
        (YMFlow.Lib.LatticeSym.sum_link_le Lf (half_pos hc₀) (0 : Pt (Torus Lf))))
    linarith
  have hK : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∑ b', |slotTheta J ϑ a b'| *
      Real.exp (r * (pdist (posAllT b Lc Lf a) (posAllT b Lc Lf b') : ℕ)) ≤ K := fun ϑ hϑ a =>
    sum_slotTheta_exp_le hb hc₀ hC₀ hrc hJ hϑ a
  unfold YMFlow.Lib.Poly.tot
  simp_rw [Finset.sum_comm (s := Finset.univ (α := LieIdx N)) (t := Finset.range (d + 1))]
  rw [Finset.sum_comm]
  have hH := YMFlow.Lib.Poly.heatC_nonneg hC₀ d
  have htot := YMFlow.Lib.Poly.tot_nonneg (pos := posAllT b Lc Lf) (Ys := Yset) r 0 P d
  calc ∑ a ∈ Finset.range (d + 1), ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
        YMFlow.Lib.Poly.nrm (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.bracket Γ J P x α a)
      ≤ ∑ _a ∈ Finset.range (d + 1), K ^ d * (YMFlow.Lib.Poly.heatC C₀ d *
          ((d + 1) * YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 P d)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h := YMFlow.Lib.Poly.sum_nrm_bracket_le (pos := posAllT b Lc Lf) (Ys := Yset) hr Γ J hC₀ hΓ
          (by linarith) hK hP a
        refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 ?_) (by positivity))
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        unfold YMFlow.Lib.Poly.tot
        push_cast
        ring

/-- The weighted norms of the derivatives (library `sum_tot_dfine_le`). -/
theorem sum_tot_dfine_le' {Yset : Finset (Pt (Torus Lf))} (r : ℝ) {Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N}
    {d : ℕ} (hQ : Q.DegLE d) :
    ∑ x : Link (Torus Lf), ∑ α : LieIdx N,
        YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r (posDistTo Yset x.1) (MFam.dfine Q x α) d ≤
      (d + 1) * YMFlow.Lib.Poly.tot (posAllT b Lc Lf) Yset r 0 Q d :=
  YMFlow.Lib.Poly.sum_tot_dfine_le (pos := posAllT b Lc Lf) (Ys := Yset) r hQ

end YMFlow.M2.Proofs.Polynomials
