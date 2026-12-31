module

public import SigmaModel.Proofs.Obs.FreeStep.OutputKernel
public import SigmaModel.Proofs.Obs.FreeStep.Symmetry
public import SigmaModel.Proofs.Obs.FreeStep.Overlap
public import SigmaModel.Proofs.Obs.FreeStep.RealBounds

/-!
# FreeStep

The one-step class improvement of L785–L789, with the principal alias removed as at L802–L847
and L6683–L6695. The side threshold depends on the input class. The output strip and the real
inequality constants depend on the grid weight bounds.
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace SigmaModel.FreeStep

private theorem cube_latticeSymbol_ne_zero {x : Fin 2 → ℝ}
    (hx : ∀ i, |x i| ≤ Real.pi) (h0 : x ≠ 0) : latticeSymbol x ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  have hi2 : 0 < ∑ i, x i ^ 2 := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  exact ((mul_pos (by positivity : 0 < 4 / Real.pi ^ 2) hi2).trans_le
    (latticeSymbol_ge_square x hx)).ne'

private theorem cube_box {A : ℕ → ℝ} {x : Fin 2 → ℝ}
    (hx : ∀ i, |x i| ≤ Real.pi) : realMomentum x ∈ momentumBox (7 / 2) (coarseRate A) := by
  refine ⟨fun i => ?_, fun i => by simpa using coarseRate_pos A⟩
  simpa using (hx i).trans_lt (by linarith [Real.pi_lt_d2] : Real.pi < 7 / 2)

private theorem real_eq_through_zero {f g : (Fin 2 → ℂ) → ℂ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ Real.pi) → x ≠ 0 →
      f (realMomentum x) = g (realMomentum x)) :
    ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ Real.pi) →
      f (realMomentum x) = g (realMomentum x) := by
  intro x hx
  by_cases h0 : x = 0
  · subst x
    let r (t : ℝ) : Fin 2 → ℝ := ![t, 0]
    have hr0 : realMomentum (r 0) = 0 := by funext i; fin_cases i <;> rfl
    have hr : Continuous (fun t => realMomentum (r t)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun t : ℝ => (t : ℂ))
        fun_prop
      · change Continuous (fun _ : ℝ => ((0 : ℝ) : ℂ))
        fun_prop
    have hrt : Tendsto (fun t => realMomentum (r t)) (𝓝[>] 0) (𝓝 0) := by
      rw [← hr0]
      exact hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he : (fun t => f (realMomentum (r t))) =ᶠ[𝓝[>] 0]
        (fun t => g (realMomentum (r t))) := by
      have hπ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi :=
        (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hπ] with t ht hlt
      have ht0 : 0 < t := ht
      apply h
      · intro i
        fin_cases i
        · change |t| ≤ Real.pi
          rw [abs_of_pos ht0]
          exact hlt.le
        · change |(0 : ℝ)| ≤ Real.pi
          simp [Real.pi_pos.le]
      · intro hh
        exact ht0.ne' (congrFun hh 0)
    have hfg := tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hrt) (hg.tendsto.comp hrt) he
    have hz : realMomentum 0 = 0 := by funext i; simp
    rwa [hz]
  · exact h x hx h0

private theorem coefficient_match {f g : (Fin 2 → ℂ) → ℂ}
    (h : ∀ x : Fin 2 → ℝ, (∀ i, |x i| ≤ Real.pi) →
      f (realMomentum x) = g (realMomentum x)) :
    Bg.planeCoeff (fun x => f (realMomentum x)) = Bg.planeCoeff (fun x => g (realMomentum x)) := by
  funext k
  unfold Bg.planeCoeff
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  dsimp only
  rw [h _]
  intro i
  have hl : (-1 / 2 : ℝ) ≤ p i := hp.1 i
  have hi : |p i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hl], hp.2 i⟩
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  linarith only [mul_le_mul_of_nonneg_left hi Real.two_pi_pos.le]

end SigmaModel.FreeStep

namespace SigmaModel

open FreeStep

theorem FreeStep.proof : FreeStep.Stmt := by
  intro A
  let b := coarseRate A
  have hb : 0 < b := coarseRate_pos A
  obtain ⟨W, hW, hDecay⟩ := Bg.StripCoefficientDecay.proof b (b / 2) (half_pos hb).le
    (by linarith)
  let F' : FormClass :=
    ⟨b / 2, 1 / (2 * clearedBound A), W * 1632 + realBound A, half_pos hb,
      by have := clearedBound_pos A; positivity⟩
  refine ⟨F', ?_⟩
  intro F
  obtain ⟨N₁, hN₁⟩ := principal_approximation F
  obtain ⟨N₂, hN₂⟩ := nonprincipal_alias_bound F
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / F.rate)
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro g hg hℓ κ C hκ hC
  have h1 := (le_max_left N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hℓ)
  have h2 := (le_max_right N₁ N₂).trans ((le_max_left (max N₁ N₂) N₃).trans hℓ)
  have hside : 1 / F.rate ≤ (g.side : ℝ) :=
    hN₃.le.trans (by exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans hℓ)
  obtain ⟨D, hD, h0⟩ := digits_containing_zero g.matᵀ
    (by rw [Matrix.det_transpose]; exact grid_det_ne hg.lawful)
  have hL := hN₂ g hg.lawful h2 κ hκ D hD h0
  have hP := hN₁ g hg.lawful h1 κ hκ
  obtain ⟨hQ, hDiff, hBound⟩ := quotient_on_box hg hκ hside hD hL (fun p hp => (hP p hp).2)
  have hper := quotient_periodic_overlap (A := A) hg.lawful hD h0 fun p hp => (hP p hp).1
  obtain ⟨f, hf, he⟩ := strip_of_box (by linarith [Real.pi_lt_d2] : Real.pi < 7 / 2)
    hDiff hBound hper
  have hKg := nextForm_turn hg hκ hC
  obtain ⟨a, U, ha, hU⟩ := nextForm_initial_decay hg hC
  have hBase := waveSymbol_of_sums ha hU
  have hReal (x : Fin 2 → ℝ) :
      waveSymbol (g.nextForm C) (realMomentum x) = (formSymbol (g.nextForm C) x : ℂ) :=
    waveSymbol_real (even_of_turn hKg) (summable_abs_of_decay ha.le hU) x
  have hEq := real_eq_through_zero (f := f) (g := waveSymbol (g.nextForm C))
    (hf.2.1.continuousOn.continuousAt ((isOpen_strip b).mem_nhds
      (fun i => by simpa using hb)))
    (hBase.1.2.1.continuousOn.continuousAt ((isOpen_strip (a / 2)).mem_nhds
      (fun i => by simpa using half_pos ha)))
    (fun x hx hx0 => (he (cube_box hx)).trans
      ((quotient_real hg hκ hC hD h0 x (cube_latticeSymbol_ne_zero hx hx0)).trans (hReal x).symm))
  have hcf := (coefficient_match hEq).trans hBase.2.2
  have hDecay' := (hDecay 1632 (by norm_num) f hf).2
  have hweighted : Summable (fun x => Real.exp (b / 2 * latticeSize x) * |g.nextForm C x|) ∧
      ∑' x, Real.exp (b / 2 * latticeSize x) * |g.nextForm C x| ≤ W * 1632 := by
    simpa only [latticeSize, hcf, Complex.norm_real, Real.norm_eq_abs] using hDecay'
  have hRpos := restBound_pos A
  have hB : 0 ≤ realBound A := by unfold realBound; positivity
  constructor
  · intro S
    change ∑ x ∈ S, Real.exp (b / 2 * euclNorm x) * |g.nextForm C x| ≤ W * 1632 + realBound A
    refine (Finset.sum_le_sum fun x (_ : x ∈ S) => ?_).trans
      ((hweighted.1.sum_le_tsum S (fun _ _ => by positivity)).trans (by
        linarith only [hweighted.2, hB]))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize x) (half_pos hb).le))
      (abs_nonneg _)
  · exact hKg
  · intro x hx
    obtain ⟨u, hu, hlo, hup, _⟩ := quotient_real_bounds hg hκ hD hL
      (cleared_norm_bound hg hD hL fun p hp => (hP p hp).2) hQ (fun p hp => (hP p hp).1) x hx
    have hx' : (u : ℂ) = (formSymbol (g.nextForm C) x : ℂ) :=
      hu.symm.trans ((he (cube_box hx)).symm.trans ((hEq x hx).trans (hReal x)))
    have hnon : 0 ≤ latticeSymbol x :=
      Finset.sum_nonneg fun i _ => by linarith only [Real.cos_le_one (x i)]
    rw [← Complex.ofReal_injective hx']
    exact ⟨hlo, hup.trans (mul_le_mul_of_nonneg_right (by dsimp [F']; linarith only [hW]) hnon)⟩
  · intro x hx
    obtain ⟨u, hu, _, _, hRem⟩ := quotient_real_bounds hg hκ hD hL
      (cleared_norm_bound hg hD hL fun p hp => (hP p hp).2) hQ (fun p hp => (hP p hp).1) x hx
    have hx' : (u : ℂ) = (formSymbol (g.nextForm C) x : ℂ) :=
      hu.symm.trans ((he (cube_box hx)).symm.trans ((hEq x hx).trans (hReal x)))
    rw [← Complex.ofReal_injective hx']
    exact hRem.trans (mul_le_mul_of_nonneg_right (by dsimp [F']; linarith only [hW]) (sq_nonneg _))

end SigmaModel
