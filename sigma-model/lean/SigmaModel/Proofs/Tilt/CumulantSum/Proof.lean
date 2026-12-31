module

public import SigmaModel.Statements.Tilt.Upper
public import SigmaModel.Proofs.Tilt.CumulantSum.Multilinear
public import SigmaModel.Proofs.Tilt.CumulantSum.ExpSum

/-!
# u.tilt.cumulantsum

Target: `TiltCumulantSum.Stmt`, P2:L5255–5259, from the cumulant bound by the diameter
`TiltCumulantDiameter.Stmt` (P2:L5247–5254).

The cumulant of the sum is expanded over all tuples in `I`. The constant tuples give the single
site cumulants. A nonconstant tuple has diameter at least `s`, and at least the average distance of
its points from its first point; the resulting exponential weight factorizes over the points.
-/

public section

open MeasureTheory Finset

namespace SigmaModel.TiltCumulantSum

/-- A diameter bound for the joint cumulants of a family indexed by a torus gives an extensive
bound for the difference between the cumulant of the sum over a separated set and the sum of the
single site cumulants. -/
theorem separated_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m p : ℕ} [NeZero m]
    (hp : 1 ≤ p) (Z : Site m m → Ω → ℂ)
    (hZ : ∀ (b : Finset (Fin p)) (g : b → Site m m),
      Integrable (fun ω => ∏ i : b, Z (g i) ω) μ)
    {C c K s : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hcum : ∀ x : Fin p → Site m m, ‖Bg.jointCumulant μ (fun i => Z (x i))‖ ≤
      C * Real.exp (-c * (⨆ i : Fin p, ⨆ k : Fin p, (siteDist (x i) (x k) : ℝ))))
    (hK : ∀ x : Site m m,
      ∑ y : Site m m, Real.exp (-(c / (2 * p)) * (siteDist x y : ℝ)) ≤ K)
    (I : Finset (Site m m)) (hsep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → s ≤ siteDist x y) :
    ‖Bg.jointCumulant μ (fun _ : Fin p => fun ω => ∑ x ∈ I, Z x ω) -
        ∑ x ∈ I, Bg.jointCumulant μ (fun _ : Fin p => Z x)‖ ≤
      C * K ^ p * I.card * Real.exp (-(c / 2) * s) := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  have : Nonempty (Fin p) := ⟨i₀⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  let w (x y : Site m m) : ℝ := Real.exp (-(c / (2 * p)) * (siteDist x y : ℝ))
  let T : Finset (Fin p → Site m m) := Fintype.piFinset fun _ => I
  let D : Finset (Fin p → Site m m) := I.image (Function.const (Fin p))
  let κ (g : Fin p → Site m m) : ℂ := Bg.jointCumulant μ (fun i => Z (g i))
  have hDT : D ⊆ T := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    exact Fintype.mem_piFinset.2 fun _ => hx
  have hdiag : ∑ g ∈ D, κ g = ∑ x ∈ I, Bg.jointCumulant μ (fun _ : Fin p => Z x) :=
    sum_image fun x _ y _ h => congrFun h i₀
  have hsum : Bg.jointCumulant μ (fun _ : Fin p => fun ω => ∑ x ∈ I, Z x ω) = ∑ g ∈ T, κ g :=
    jointCumulant_sum μ (fun _ : Fin p => Z) (fun _ => I) hZ
  have hdiff : Bg.jointCumulant μ (fun _ : Fin p => fun ω => ∑ x ∈ I, Z x ω) -
      ∑ x ∈ I, Bg.jointCumulant μ (fun _ : Fin p => Z x) = ∑ g ∈ T \ D, κ g := by
    rw [hsum, ← hdiag, ← sum_sdiff hDT, add_sub_cancel_right]
  have hterm : ∀ g ∈ T \ D,
      ‖κ g‖ ≤ C * Real.exp (-(c / 2) * s) * ∏ i, w (g i₀) (g i) := by
    intro g hg
    obtain ⟨hgT, hgD⟩ := mem_sdiff.1 hg
    have hgI := Fintype.mem_piFinset.1 hgT
    let d : ℝ := ⨆ i : Fin p, ⨆ k : Fin p, (siteDist (g i) (g k) : ℝ)
    have hle (i k : Fin p) : (siteDist (g i) (g k) : ℝ) ≤ d :=
      le_trans (le_ciSup (f := fun k => (siteDist (g i) (g k) : ℝ))
          (Set.finite_range _).bddAbove k)
        (le_ciSup (f := fun i => ⨆ k : Fin p, (siteDist (g i) (g k) : ℝ))
          (Set.finite_range _).bddAbove i)
    have hs : s ≤ d := by
      have hne : ∃ i, g i ≠ g i₀ := by
        by_contra! h
        exact hgD (mem_image.2 ⟨g i₀, hgI i₀, funext fun i => (h i).symm⟩)
      obtain ⟨i, hi⟩ := hne
      exact (hsep _ (hgI i) _ (hgI i₀) hi).trans (hle i i₀)
    have havg : ∑ i, (siteDist (g i₀) (g i) : ℝ) ≤ p * d := by
      refine (sum_le_sum fun i _ => hle i₀ i).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hexp : -c * d ≤
        -(c / 2) * s + ∑ i, -(c / (2 * p)) * (siteDist (g i₀) (g i) : ℝ) := by
      rw [← mul_sum]
      have h1 : c / 2 * s ≤ c / 2 * d := mul_le_mul_of_nonneg_left hs (by positivity)
      have h2 : c / (2 * p) * ∑ i, (siteDist (g i₀) (g i) : ℝ) ≤ c / 2 * d := by
        refine (mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq ?_
        field_simp
      linarith
    refine (hcum g).trans ?_
    rw [mul_assoc, ← Real.exp_sum, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC
  have hw0 (x y : Site m m) : 0 ≤ w x y := (Real.exp_pos _).le
  have hweight : ∑ g ∈ T, ∏ i, w (g i₀) (g i) ≤ I.card * K ^ p := by
    have hfirst : ∀ g ∈ T, ∏ i, w (g i₀) (g i) ≤ ∑ x ∈ I, ∏ i, w x (g i) := fun g hg =>
      single_le_sum (f := fun x => ∏ i, w x (g i)) (fun x _ => prod_nonneg fun i _ => hw0 _ _)
        (Fintype.mem_piFinset.1 hg i₀)
    refine (sum_le_sum hfirst).trans ?_
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    refine (sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => hw0 _ _).trans ?_
    rw [← Fintype.prod_sum fun (_ : Fin p) y => w x y, prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun y _ => hw0 _ _) (hK x) p
  rw [hdiff]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  have hsub : ∑ g ∈ T \ D, ∏ i, w (g i₀) (g i) ≤ I.card * K ^ p :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun g _ _ => prod_nonneg fun i _ => hw0 _ _).trans hweight
  refine (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
  ring

/-- The complex test of the microscopic averages is continuous in the spins. -/
theorem continuous_complexTest {n L J m j : ℕ} {β : ℝ} [NeZero (m * L ^ j)]
    (A : Finset (Site 0 0))
    {X : Config (Site (m * L ^ J) (m * L ^ J)) n → Site (m * L ^ j) (m * L ^ j) → Amb n}
    (hX : Tilt.MicroscopicRead n L J m j β X) (u : A × Fin n → ℂ) (x : Site m m) :
    Continuous (Tilt.complexTest L j A X u x) := by
  have hXc (z : Site (m * L ^ j) (m * L ^ j)) : Continuous fun q => X q z := by
    simp only [hX _ z]
    fun_prop
  unfold Tilt.complexTest
  refine continuous_finsetSum _ fun a _ => continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  exact (PiLp.continuous_apply 2 _ a.2).comp (hXc (Tilt.placed L j x a.1))

end SigmaModel.TiltCumulantSum

namespace SigmaModel

open TiltCumulantSum

/-- u.tilt.cumulantsum (P2:L5255–5259), from the diameter bound for the cumulants. -/
theorem TiltCumulantSum.proof_of (h : TiltCumulantDiameter.Stmt) : TiltCumulantSum.Stmt := by
  intro n hn
  obtain ⟨β₀, hβ₀, h⟩ := h n hn
  refine ⟨β₀, hβ₀, fun L hL a b ha hb M j A U p hU hp => ?_⟩
  obtain ⟨C, c, hC, hc, h⟩ := h L hL a b ha hb M j A U p hU hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨K, hK, hsum⟩ := sum_exp_siteDist_le (c := c / (2 * p)) (by positivity)
  refine ⟨C * K ^ p, c / 2, mul_pos hC (pow_pos hK p), by positivity, ?_⟩
  intro u hu β hβ J hJ haJ hbJ m hm _ _ _ X hX P hM I s _ hsep Z
  have : IsProbabilityMeasure P := isProbabilityMeasure_torusLaw (by omega) β _ _
  have hZc (x : Site m m) : Continuous (Z x) := continuous_complexTest A hX u x
  refine separated_bound P hp Z (fun b g => ?_) hC.le hc.le
    (h u hu β hβ J hJ haJ hbJ m hm X hX hM) (hsum m) I hsep
  exact (continuous_finsetProd _ fun i _ => hZc (g i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end SigmaModel
