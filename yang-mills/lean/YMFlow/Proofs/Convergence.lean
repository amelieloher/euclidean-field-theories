module

public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute convergence of the sums of part (i) and of part (ii) of Definition d.admissible

For a family `W : LocalTerms N c Cj`, whose rate is positive (`W.c_pos`; sections/02-construction.tex:70,
"positive constants"): the sum over `X` in `W.onTorus` converges absolutely (`summable_onTorus`), the sum over the pairs
`(x, X)` in `W.hessian` converges absolutely (`summable_hessian`), and every entry of `W.symbol k` is
an absolutely convergent sum (`summable_symbol_row`). Hence Mathlib's value `0` of a divergent `tsum`
does not occur in these definitions.

The argument (sections/02-construction.tex:48, "$\sum_X\exp(c\,d(X))\,\|a_X\|_{C^j}\le C_j$"): every link of
`X` has its base point within distance `d(X)` of the origin, so `|X| ≤ 4(2d(X)+1)⁴`
(`card_le_ball`), and a power of `|X|` is at most a constant times `exp(c d(X))` (`card_pow_le_exp`).
A pair `(x, X)` of the second derivative at `e, e'` is determined by `X` and the link `e - x ∈ X`, so
each `X` occurs at most `|X|` times; in a row of the symbol, `(z, x, X)` is determined by `X` and the
two links `-x`, `z - x` of `X`, so each `X` occurs at most `|X|²` times.

Also here: the curl square of a finitely supported field is the sum over all plaquettes
(`curlSq_eq_tsum`).
-/

public section

noncomputable section

namespace YMFlow

open scoped ENNReal

variable {N : ℕ}

/-! ## The curl square -/

/-- A plaquette with a boundary link in `S` belongs to `plaqAround S`. -/
theorem mem_plaqAround {S : Finset (Link ℤ)} {p : Plaq ℤ} (h : ∃ k, p.links k ∈ S) :
    p ∈ plaqAround S := by
  obtain ⟨k, hk⟩ := h
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨p.links k, hk, Finset.mem_image.2 ?_⟩, ⟨k, hk⟩⟩
  obtain ⟨y, ij⟩ := p
  fin_cases k
  · exact ⟨(0, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(1, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(2, ij), Finset.mem_univ _, by simp [Plaq.links]⟩
  · exact ⟨(0, ij), Finset.mem_univ _, by simp [Plaq.links]⟩

/-- The curl of a finitely supported field vanishes outside `plaqAround` of its support. -/
theorem curl_eq_zero_of_notMem {A : Link ℤ →₀ ℝ} {p : Plaq ℤ}
    (h : p ∉ plaqAround A.support) : curl (⇑A) p = 0 := by
  have hz : ∀ k, A (p.links k) = 0 := fun k => by
    by_contra hk
    exact h (mem_plaqAround ⟨k, Finsupp.mem_support_iff.2 hk⟩)
  have e : curl (⇑A) p = A (p.links 0) + A (p.links 1) - A (p.links 2) - A (p.links 3) := rfl
  rw [e, hz 0, hz 1, hz 2, hz 3]
  ring

/-- `curlSq A` is the sum of `(curl A)(p)²` over all plaquettes of `ℤ⁴` (sections/02-construction.tex:52). -/
theorem curlSq_eq_tsum (A : Link ℤ →₀ ℝ) : curlSq A = ∑' p : Plaq ℤ, curl (⇑A) p ^ 2 :=
  (tsum_eq_sum fun p hp => by simp [curl_eq_zero_of_notMem hp]).symm

/-! ## Counting links -/

/-- `ballLinks ρ` has `4 (2ρ+1)⁴` links. -/
theorem card_ballLinks (ρ : ℕ) : (ballLinks ρ).card = (2 * ρ + 1) ^ 4 * 4 := by
  simp only [ballLinks, Finset.card_product, Fintype.card_piFinset, Int.card_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  omega

/-- Every link of `X` has its base point within distance `d(X)` of the origin. -/
theorem subset_ballLinks (X : Finset (Link ℤ)) : X ⊆ ballLinks (dOrigin X) := by
  intro e he
  simp only [ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true]
  intro i
  have h1 : CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i) ≤ pdist e.1 0 :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
  have h2 : pdist e.1 0 ≤ X.sup fun e => pdist e.1 0 := Finset.le_sup (f := fun e => pdist e.1 0) he
  have h3 : (X.sup fun e => pdist e.1 0) ≤ dOrigin X := le_max_right _ _
  have h4 : Int.natAbs (e.1 i) ≤ dOrigin X := by
    have : CoordAbs.cabs (e.1 i - (0 : Pt ℤ) i) = Int.natAbs (e.1 i) := by
      simp [CoordAbs.cabs]
    omega
  rcases Int.natAbs_eq (e.1 i) with h | h <;> constructor <;> omega

/-- `|X| ≤ 4 (2 d(X) + 1)⁴`. -/
theorem card_le_ball (X : Finset (Link ℤ)) :
    (X.card : ℝ) ≤ 4 * (2 * (dOrigin X : ℝ) + 1) ^ 4 := by
  have h := Finset.card_le_card (subset_ballLinks X)
  rw [card_ballLinks] at h
  have h' : (X.card : ℝ) ≤ (((2 * dOrigin X + 1) ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- A power of `|X|` is at most a constant times `exp(c d(X))`, for `c > 0`. -/
theorem card_pow_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) (X : Finset (Link ℤ)) :
    (X.card : ℝ) ^ k ≤
      64 ^ k * (4 * k).factorial * Real.exp c / c ^ (4 * k) * Real.exp (c * dOrigin X) := by
  set d : ℝ := (dOrigin X : ℝ) with hd_def
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h1 : (X.card : ℝ) ≤ 64 * (d + 1) ^ 4 := by
    have h2 : (2 * d + 1) ^ 4 ≤ (2 * (d + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h3 := card_le_ball X
    rw [← hd_def] at h3
    calc (X.card : ℝ) ≤ 4 * (2 * d + 1) ^ 4 := h3
      _ ≤ 4 * (2 * (d + 1)) ^ 4 := by linarith
      _ = 64 * (d + 1) ^ 4 := by ring
  have h3 : (X.card : ℝ) ^ k ≤ 64 ^ k * (d + 1) ^ (4 * k) := by
    calc (X.card : ℝ) ^ k ≤ (64 * (d + 1) ^ 4) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 k
      _ = 64 ^ k * (d + 1) ^ (4 * k) := by rw [mul_pow, ← pow_mul]
  have h4 : (c * (d + 1)) ^ (4 * k) / (4 * k).factorial ≤ Real.exp (c * (d + 1)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hc4 : 0 < c ^ (4 * k) := pow_pos hc _
  have hf : (0 : ℝ) < (4 * k).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h6 : (d + 1) ^ (4 * k) ≤ (4 * k).factorial * Real.exp (c * (d + 1)) / c ^ (4 * k) := by
    rw [le_div_iff₀ hc4]
    rw [div_le_iff₀ hf, mul_pow] at h4
    linarith
  have h7 : Real.exp (c * (d + 1)) = Real.exp c * Real.exp (c * d) := by
    rw [← Real.exp_add]
    ring_nf
  calc (X.card : ℝ) ^ k ≤ 64 ^ k * (d + 1) ^ (4 * k) := h3
    _ ≤ 64 ^ k * ((4 * k).factorial * Real.exp (c * (d + 1)) / c ^ (4 * k)) := by gcongr
    _ = _ := by rw [h7]; ring

/-! ## The weighted norms of the family -/

namespace LocalTerms

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The weighted sum of part (i) is finite. -/
theorem weighted_ne_top (W : LocalTerms N c Cj) (j : ℕ) :
    ∑' X, ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable j)

/-- Every `‖a_X‖_{C^j}` is finite. -/
theorem cNorm_ne_top (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (W.a X) X j ≠ ⊤ := by
  intro h
  have h1 := ENNReal.ne_top_of_tsum_ne_top (W.weighted_ne_top j) X
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at h1
  exact h1 rfl

/-- `‖D^i a_X(U)‖ ≤ ‖a_X‖_{C^j}` for `i ≤ j`. -/
theorem norm_derivX_le (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (U : Field ℤ (SU N))
    {i j : ℕ} (hij : i ≤ j) : ‖derivX (W.a X) X U i‖ ≤ (cNorm (W.a X) X j).toReal := by
  have h1 : (‖derivX (W.a X) X U i‖₊ : ℝ≥0∞) ≤ cNorm (W.a X) X j :=
    ((le_iSup (fun U => (‖derivX (W.a X) X U i‖₊ : ℝ≥0∞)) U : _ ≤ supDeriv (W.a X) X i)).trans
      (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (j + 1)) => supDeriv (W.a X) X i) i
        (Finset.mem_range.2 (by omega)))
  have h2 := ENNReal.toReal_mono (W.cNorm_ne_top X j) h1
  simpa using h2

/-- `∑_X |X|^k ‖a_X‖_{C^j}` converges. -/
theorem summable_card_pow_mul (W : LocalTerms N c Cj) (k j : ℕ) :
    Summable fun X : Finset (Link ℤ) => (X.card : ℝ) ^ k * (cNorm (W.a X) X j).toReal := by
  have hs := ENNReal.summable_toReal (W.weighted_ne_top j)
  refine Summable.of_nonneg_of_le
    (fun X => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)
    (fun X => ?_) (hs.mul_left (64 ^ k * (4 * k).factorial * Real.exp c / c ^ (4 * k)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_pow_le_exp W.c_pos k X) ENNReal.toReal_nonneg

/-! ## `W` on a torus -/

/-- `exp 0 = 1` in `SU(N)`. -/
theorem expSU_zero : expSU (0 : Lie N) = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0 : ↥(lieSub N)) : Matrix (Fin N) (Fin N) ℂ) = 1
  rw [ZeroMemClass.coe_zero]
  exact NormedSpace.exp_zero

/-- The chart of `f` at `V`, evaluated at `0`, is `f V`. -/
theorem chart_zero (f : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    chart f X V 0 = f V := by
  have h1 : extendZero X (0 : X → Lie N) = 0 := by
    funext e
    simp [extendZero]
  have h2 : expMul (0 : Field ℤ (Lie N)) V = V := by
    funext e
    simp [expMul, expSU_zero]
  simp only [chart, h1, h2]

/-- `|a_X(V)| ≤ ‖a_X‖_{C^0}`. -/
theorem norm_le_cNorm (W : LocalTerms N c Cj) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) :
    ‖W.a X V‖ ≤ (cNorm (W.a X) X 0).toReal := by
  have h := W.norm_derivX_le X V (le_refl 0)
  rwa [derivX, norm_iteratedFDeriv_zero, chart_zero] at h

/-- The inner sum of `W.onTorus` converges absolutely. -/
theorem summable_onTorus (W : LocalTerms N c Cj) {L : ℕ+}
    (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) :
    Summable fun X : Finset (Link ℤ) => ‖W.a X (translate (liftPt x) (periodic L U))‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun X => W.norm_le_cNorm X _)
    (by simpa using W.summable_card_pow_mul 0 0)

/-! ## The second derivative -/

/-- A term of the second derivative is at most `‖a_X‖_{C^2} ‖X'‖ ‖Y'‖`. -/
theorem norm_hessTerm_le (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N)
    (t : HessIdx e e') :
    ‖W.hessTerm e e' X' Y' t‖ ≤ (cNorm (W.a t.1.2) t.1.2 2).toReal * (‖X'‖ * ‖Y'‖) := by
  have h1 := (derivX (W.a t.1.2) t.1.2 1 2).le_opNorm
    ![Pi.single ⟨(e.1 - t.1.1, e.2), t.2.1⟩ X', Pi.single ⟨(e'.1 - t.1.1, e'.2), t.2.2⟩ Y']
  rw [Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single] at h1
  calc ‖W.hessTerm e e' X' Y' t‖ ≤ ‖derivX (W.a t.1.2) t.1.2 1 2‖ * (‖X'‖ * ‖Y'‖) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right (W.norm_derivX_le _ _ le_rfl) (by positivity)

/-- The sum defining `W.hessian e e' X' Y'` converges absolutely. -/
theorem summable_hessian (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) :
    Summable fun t : HessIdx e e' => ‖W.hessTerm e e' X' Y' t‖ := by
  let ι : HessIdx e e' → (Σ X : Finset (Link ℤ), ↥X) := fun t => ⟨t.1.2, ⟨(e.1 - t.1.1, e.2), t.2.1⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, X₁⟩, h₁⟩ ⟨⟨x₂, X₂⟩, h₂⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg (fun σ : (Σ X : Finset (Link ℤ), ↥X) => (σ.2 : Link ℤ)) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    subst h'
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X) → ℝ := fun σ => (cNorm (W.a σ.1) σ.1 2).toReal * (‖X'‖ * ‖Y'‖)
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 1 * (cNorm (W.a X) X 2).toReal * (‖X'‖ * ‖Y'‖) := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const]
      ring
    simp only [h]
    exact (W.summable_card_pow_mul 1 2).mul_right _
  exact Summable.of_nonneg_of_le (f := G ∘ ι) (g := fun t => ‖W.hessTerm e e' X' Y' t‖)
    (fun _ => norm_nonneg _) (fun t => W.norm_hessTerm_le e e' X' Y' t)
    (Summable.comp_injective (f := G) (i := ι) hG hι)

/-! ## The symbol -/

/-- `∑_z ∑_{(x,X)} |term|` over a row converges. -/
theorem summable_norm_hessian_row (W : LocalTerms N c Cj) (i i' : Dir)
    (X' Y' : Lie N) :
    Summable fun z : Pt ℤ =>
      ∑' t : HessIdx ((0 : Pt ℤ), i) (z, i'), ‖W.hessTerm (0, i) (z, i') X' Y' t‖ := by
  let F : (Σ z : Pt ℤ, HessIdx ((0 : Pt ℤ), i) (z, i')) → ℝ :=
    fun σ => ‖W.hessTerm (0, i) (σ.1, i') X' Y' σ.2‖
  let ι : (Σ z : Pt ℤ, HessIdx ((0 : Pt ℤ), i) (z, i')) → (Σ X : Finset (Link ℤ), ↥X × ↥X) :=
    fun σ => ⟨σ.2.1.2, (⟨((0 : Pt ℤ) - σ.2.1.1, i), σ.2.2.1⟩, ⟨(σ.1 - σ.2.1.1, i'), σ.2.2.2⟩)⟩
  have hι : Function.Injective ι := by
    rintro ⟨z₁, ⟨⟨x₁, X₁⟩, h₁⟩⟩ ⟨z₂, ⟨⟨x₂, X₂⟩, h₂⟩⟩ h
    have hX : X₁ = X₂ := congrArg Sigma.fst h
    subst hX
    have h' := congrArg
      (fun σ : (Σ X : Finset (Link ℤ), ↥X × ↥X) => ((σ.2.1 : Link ℤ), (σ.2.2 : Link ℤ))) h
    simp only [ι, Prod.mk.injEq, sub_right_inj, and_true] at h'
    obtain ⟨rfl, h''⟩ := h'
    simp only [sub_left_inj] at h''
    subst h''
    rfl
  let G : (Σ X : Finset (Link ℤ), ↥X × ↥X) → ℝ :=
    fun σ => (cNorm (W.a σ.1) σ.1 2).toReal * (‖X'‖ * ‖Y'‖)
  have hG : Summable G := by
    refine (summable_sigma_of_nonneg fun σ => by positivity).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have h : ∀ X : Finset (Link ℤ), ∑' y : ↥X × ↥X, G ⟨X, y⟩ =
        (X.card : ℝ) ^ 2 * (cNorm (W.a X) X 2).toReal * (‖X'‖ * ‖Y'‖) := fun X => by
      rw [tsum_fintype]
      simp [G, Finset.sum_const, Finset.card_univ]
      ring
    simp only [h]
    exact (W.summable_card_pow_mul 2 2).mul_right _
  have hF : Summable F := Summable.of_nonneg_of_le (f := G ∘ ι) (g := F) (fun _ => norm_nonneg _)
    (fun σ => W.norm_hessTerm_le _ _ X' Y' σ.2) (Summable.comp_injective (f := G) (i := ι) hG hι)
  exact ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hF).2

/-- Every entry of `W.symbol k` is an absolutely convergent sum over `z`. -/
theorem summable_symbol_row (W : LocalTerms N c Cj) (k : Dir → ℝ) (i i' : Dir) :
    Summable fun z : Pt ℤ =>
      ‖(W.kernel (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ := by
  have hexp : ∀ z : Pt ℤ, ‖Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))‖ = 1 := by
    intro z
    rw [Complex.norm_exp]
    simp
  have hh : ∀ X' Y' : Lie N, Summable fun z : Pt ℤ => |W.hessian (0, i) (z, i') X' Y'| :=
    fun X' Y' => Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun z => by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm (W.summable_hessian _ _ X' Y'))
      (W.summable_norm_hessian_row i i' X' Y')
  have hrow : Summable fun z : Pt ℤ => |W.kernel (0, i) (z, i')| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((summable_sum (s := Finset.univ) fun a _ => hh (stdOrthonormalBasis ℝ (Lie N) a)
        (stdOrthonormalBasis ℝ (Lie N) a)).mul_left |(Module.finrank ℝ (Lie N) : ℝ)⁻¹|)
    rw [LocalTerms.kernel, scalarPart, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
  refine hrow.congr fun z => ?_
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]

end LocalTerms

end YMFlow
