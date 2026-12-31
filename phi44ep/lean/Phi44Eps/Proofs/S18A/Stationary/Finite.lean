module

public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Limits of recursions on a finite-dimensional space

Paper `paper/phi44eps.tex`, lines 7796–7812, in finitely many coordinates. Maps with a common Lipschitz bound that converge at every point, and laws whose Laplace transforms converge, give convergent
integrals (`exists_tendsto_integral`). By induction the correlations `∫ Ψ₀ Ψ_j` of a recursion `Ψ_{m+1}(x) = ∫ Ψ_m(P x + c y) λ(dy)` converge (`exists_tendsto_corr`). The filter is arbitrary.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

variable {Z : Type} [Fintype Z] {ι : Type} {l : Filter ι}

private theorem norm_le_sum (x : Z → ℝ) : ‖x‖ ≤ ∑ z, |x z| :=
  (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).2 fun z => single_le_sum (f := fun z => |x z|) (fun _ _ => abs_nonneg _) (mem_univ z)

private theorem one_add_norm_pow_le (x : Z → ℝ) (n : ℕ) : (1 + ‖x‖) ^ n ≤ Real.exp (n * ∑ z, |x z|) := by
  rw [Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  linarith only [norm_le_sum x, Real.add_one_le_exp (∑ z, |x z|)]

private theorem expBounded_of_pow {F : (Z → ℝ) → ℝ} {C : ℝ} (n : ℕ) (hC : 0 ≤ C) (h : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ n) : ExpBounded F := by
  refine ⟨max C n, fun x => (h x).trans ?_⟩
  refine mul_le_mul (le_max_left _ _) ((one_add_norm_pow_le x n).trans (Real.exp_le_exp.2 ?_)) (by positivity) (hC.trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg fun _ _ => abs_nonneg _)

/-- `H` is Lipschitz with a constant that grows at most linearly. -/
def Tame (L : ℝ) (H : (Z → ℝ) → ℝ) : Prop := ∀ x y, |H x - H y| ≤ L * (1 + ‖x‖ + ‖y‖) * ‖x - y‖

private theorem Tame.continuous {L : ℝ} {H : (Z → ℝ) → ℝ} (h : Tame L H) : Continuous H := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun y : Z → ℝ => L * (1 + ‖y‖ + ‖x‖) * ‖y - x‖) (𝓝 x) (𝓝 (L * (1 + ‖x‖ + ‖x‖) * ‖x - x‖)) := by
    refine Continuous.tendsto ?_ x
    fun_prop
  rw [sub_self, norm_zero, mul_zero] at h1
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x) h1

private theorem Tame.abs_le {L A : ℝ} {H : (Z → ℝ) → ℝ} (h : Tame L H) (hL : 0 ≤ L) (h0 : |H 0| ≤ A) (x : Z → ℝ) : |H x| ≤ (L + A) * (1 + ‖x‖) ^ 2 := by
  have h1 := h x 0
  rw [norm_zero, add_zero, sub_zero] at h1
  have h2 : |H x| ≤ |H x - H 0| + |H 0| := by simpa using abs_add_le (H x - H 0) (H 0)
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  have hn := norm_nonneg x
  nlinarith only [h1, h2, h0, hA, hL, hn, mul_nonneg hL hn, mul_nonneg hA hn, mul_nonneg hA (mul_nonneg hn hn)]

/-- The laws `μ i` have exponential moments and convergent Laplace transforms. -/
@[expose] def LaplaceConverges (l : Filter ι) (μ : ι → Measure (Z → ℝ)) : Prop :=
  (∀ᶠ i in l, HasExpMoments (μ i)) ∧ ∀ t : Z → ℝ, ∃ a : ℝ, Tendsto (fun i => ∫ x, Real.exp (∑ z, t z * x z) ∂μ i) l (𝓝 a)

/-- Two tame functions that are close on a finite net of a ball are close with a cubic weight. -/
private theorem exists_net {L A η : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ s : Finset (Z → ℝ), ∀ H H' : (Z → ℝ) → ℝ, Tame L H → Tame L H' → |H 0| ≤ A → |H' 0| ≤ A → (∀ x ∈ s, |H x - H' x| ≤ η) → ∀ x, |H x - H' x| ≤ 2 * η * (1 + ‖x‖) ^ 3 := by
  obtain ⟨T, hT⟩ : ∃ T, T = (L + A) / η := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (η / (2 * (L + 1) * (2 + 2 * T))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : Z → ℝ) T).finite_cover_balls hδ0 |>.imp fun t h => h
  obtain ⟨hf, hs⟩ := hs
  refine ⟨hf.toFinset, fun H H' h h' h0 h0' hc x => ?_⟩
  have hx := norm_nonneg x
  have hp : 1 ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (by linarith only [hx])
  rcases le_total ‖x‖ T with hxT | hxT
  · have h1 := hs (mem_closedBall_zero_iff.2 hxT)
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    rw [dist_eq_norm] at hxy
    have hy' : ‖y‖ ≤ T + 1 := by
      have h2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at h2
      linarith only [h2, hxy, hxT, hδ.trans_le (min_le_left _ _)]
    have key (G : (Z → ℝ) → ℝ) (hG : Tame L G) : |G x - G y| ≤ η / 2 := by
      refine (hG x y).trans ?_
      have h3 : ‖x - y‖ ≤ η / (2 * (L + 1) * (2 + 2 * T)) := hxy.le.trans (hδ.trans_le (min_le_right _ _))
      calc L * (1 + ‖x‖ + ‖y‖) * ‖x - y‖ ≤ (L + 1) * (2 + 2 * T) * (η / (2 * (L + 1) * (2 + 2 * T))) := by
            refine mul_le_mul (mul_le_mul (by linarith only) (by linarith only [hxT, hy']) (by positivity) (by positivity)) h3 (norm_nonneg _) (by positivity)
        _ = η / 2 := by
            field_simp
    have h4 := hc y (hf.mem_toFinset.2 hy)
    have h5 : |H x - H' x| ≤ 2 * η := by
      have e : H x - H' x = (H x - H y) + (H y - H' y) - (H' x - H' y) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith only [abs_add_le (H x - H y) (H y - H' y), key H h, key H' h', h4]
    refine h5.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hx])))
  · have h1 := h.abs_le hL h0 x
    have h2 := h'.abs_le hL h0' x
    have h3 : L + A ≤ η * (1 + ‖x‖) := by
      rw [hT, div_le_iff₀ hη] at hxT
      nlinarith only [hxT, hη]
    calc |H x - H' x| ≤ |H x| + |H' x| := abs_sub _ _
      _ ≤ 2 * ((L + A) * (1 + ‖x‖) ^ 2) := by linarith only [h1, h2]
      _ ≤ 2 * (η * (1 + ‖x‖) * (1 + ‖x‖) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity)) zero_le_two
      _ = _ := by ring

/-- **Integrals converge** if the laws have convergent Laplace transforms and the integrands are uniformly tame and converge at every point. -/
theorem exists_tendsto_integral [l.NeBot] {μ : ι → Measure (Z → ℝ)} (hμ : LaplaceConverges l μ) {H : ι → (Z → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hH : ∀ᶠ i in l, Tame L (H i))
    (hc : ∀ x, ∃ a, Tendsto (fun i => H i x) l (𝓝 a)) : ∃ a, Tendsto (fun i => ∫ x, H i x ∂μ i) l (𝓝 a) := by
  obtain ⟨ν, hν, hlim, -⟩ := convergenceFromLaplace Z ι l μ hμ.1 hμ.2
  choose H' hH' using hc
  have hT : Tame L H' := fun x y => le_of_tendsto ((hH' x).sub (hH' y)).abs (hH.mono fun i hi => hi x y)
  obtain ⟨A, hA⟩ : ∃ A, A = |H' 0| + 1 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have h0 : ∀ᶠ i in l, |H i 0| ≤ A := (hH' 0).abs.eventually_le_const (hA ▸ lt_add_one _)
  have h0' : |H' 0| ≤ A := by rw [hA]; linarith only
  have hint {i : ι} {G : (Z → ℝ) → ℝ} (hi : HasExpMoments (μ i)) (hG : Tame L G) (hG0 : |G 0| ≤ A) : Integrable G (μ i) := by
    obtain ⟨C, hC⟩ := expBounded_of_pow 2 (add_nonneg hL hA0) (hG.abs_le hL hG0)
    exact ((hi.2 univ C).const_mul C).mono' hG.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hcube : Continuous fun x : Z → ℝ => (1 + ‖x‖) ^ 3 := by fun_prop
  obtain ⟨-, hi3, h3⟩ := hlim _ hcube (expBounded_of_pow (C := 1) 3 zero_le_one fun x => by rw [one_mul, abs_of_nonneg (by positivity)])
  obtain ⟨-, -, h2⟩ := hlim H' hT.continuous (expBounded_of_pow 2 (add_nonneg hL hA0) (hT.abs_le hL h0'))
  refine ⟨∫ x, H' x ∂ν, ?_⟩
  have hd : Tendsto (fun i => ∫ x, H i x ∂μ i - ∫ x, H' x ∂μ i) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B := ∫ x : Z → ℝ, (1 + ‖x‖) ^ 3 ∂ν + 1 with hB
    have hB0 : 0 < B := by
      have : 0 ≤ ∫ x : Z → ℝ, (1 + ‖x‖) ^ 3 ∂ν := integral_nonneg fun x => by positivity
      linarith only [this, hB]
    obtain ⟨s, hs⟩ := exists_net (Z := Z) hL hA0 (show 0 < ε / (4 * B) by positivity)
    have hnet : ∀ᶠ i in l, ∀ x ∈ s, |H i x - H' x| ≤ ε / (4 * B) := by
      refine (Filter.eventually_all_finset s).2 fun x _ => ?_
      have h4 := ((hH' x).sub_const (H' x)).abs
      rw [sub_self, abs_zero] at h4
      exact h4.eventually_le_const (by positivity)
    filter_upwards [hnet, hH, h0, hμ.1, hi3, h3.eventually_le_const (lt_add_one _)] with i i1 i2 i3 i4 i5 i6
    rw [dist_zero_right, Real.norm_eq_abs, ← integral_sub (hint i4 i2 i3) (hint i4 hT h0')]
    refine (abs_integral_le_integral_abs).trans_lt ?_
    calc ∫ x, |H i x - H' x| ∂μ i ≤ ∫ x, 2 * (ε / (4 * B)) * (1 + ‖x‖) ^ 3 ∂μ i :=
          integral_mono ((hint i4 i2 i3).sub (hint i4 hT h0')).abs (i5.const_mul _) (hs _ _ i2 hT i3 h0' i1)
      _ = 2 * (ε / (4 * B)) * ∫ x, (1 + ‖x‖) ^ 3 ∂μ i := integral_const_mul _ _
      _ ≤ 2 * (ε / (4 * B)) * B := mul_le_mul_of_nonneg_left i6 (by positivity)
      _ = ε / 2 := by
          field_simp
          norm_num
      _ < ε := half_lt_self hε
  simpa using hd.add h2

/-- A Lipschitz function is integrable. -/
private theorem integrable_lipschitz {μ : Measure (Z → ℝ)} (hμ : HasExpMoments μ) {L : ℝ} (hL : 0 ≤ L) {H : (Z → ℝ) → ℝ} (hH : ∀ x y, |H x - H y| ≤ L * ‖x - y‖) : Integrable H μ := by
  have h1 : Tame L H := fun x y => (hH x y).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL (by linarith only [norm_nonneg x, norm_nonneg y])) (norm_nonneg _))
  obtain ⟨C, hC⟩ := expBounded_of_pow 2 (add_nonneg hL (abs_nonneg (H 0))) (h1.abs_le hL le_rfl)
  exact ((hμ.2 univ C).const_mul C).mono' h1.continuous.aestronglyMeasurable (ae_of_all _ hC)

/-- **The correlations of a recursion converge.** The maps `P i` and the functions `Ψ i 0` have a common Lipschitz constant and converge at every point, the laws `μ i` of the initial point and `γ i` of the noise have convergent
Laplace transforms. -/
theorem exists_tendsto_corr [l.NeBot] {μ γ : ι → Measure (Z → ℝ)} (hμ : LaplaceConverges l μ) (hγ : LaplaceConverges l γ) {P : ι → (Z → ℝ) → Z → ℝ} {Ψ : ι → ℕ → (Z → ℝ) → ℝ} {c L : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hL : 0 ≤ L) (hP : ∀ᶠ i in l, ∀ x y, ‖P i x - P i y‖ ≤ L * ‖x - y‖) (hP' : ∀ x, ∃ a, Tendsto (fun i => P i x) l (𝓝 a)) (hΨ : ∀ᶠ i in l, ∀ x y, |Ψ i 0 x - Ψ i 0 y| ≤ L * ‖x - y‖)
    (hΨ' : ∀ x, ∃ a, Tendsto (fun i => Ψ i 0 x) l (𝓝 a)) (hrec : ∀ᶠ i in l, ∀ m x, Ψ i (m + 1) x = ∫ y, Ψ i m (P i x + c • y) ∂γ i) (j : ℕ) :
    ∃ a, Tendsto (fun i => ∫ x, Ψ i 0 x * Ψ i j x ∂μ i) l (𝓝 a) := by
  have key : ∀ m, (∀ᶠ i in l, ∀ x y, |Ψ i m x - Ψ i m y| ≤ L * L ^ m * ‖x - y‖) ∧ ∀ x, ∃ a, Tendsto (fun i => Ψ i m x) l (𝓝 a) := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hΨ, hΨ'⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      have hK : 0 ≤ L * L ^ m := by positivity
      have shift {i : ι} (hi : ∀ x y, |Ψ i m x - Ψ i m y| ≤ L * L ^ m * ‖x - y‖) (a x y : Z → ℝ) : |Ψ i m (a + c • x) - Ψ i m (a + c • y)| ≤ L * L ^ m * ‖x - y‖ := by
        refine (hi _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hc0]
        exact mul_le_of_le_one_left (norm_nonneg _) hc1
      constructor
      · filter_upwards [h1, hP, hrec, hγ.1] with i i1 i2 i3 i4 x y
        have hp := i4.1
        rw [i3 m x, i3 m y, ← integral_sub (integrable_lipschitz i4 hK (shift i1 _)) (integrable_lipschitz i4 hK (shift i1 _))]
        have h3 (z : Z → ℝ) : ‖Ψ i m (P i x + c • z) - Ψ i m (P i y + c • z)‖ ≤ L * L ^ m * (L * ‖x - y‖) := by
          refine (i1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
          rw [add_sub_add_right_eq_sub]
          exact i2 x y
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ h3)).trans_eq ?_
        rw [probReal_univ, mul_one, pow_succ]
        ring
      · intro x
        obtain ⟨p, hp⟩ := hP' x
        obtain ⟨a, ha⟩ := exists_tendsto_integral (H := fun i y => Ψ i m (P i x + c • y)) hγ hK
          (h1.mono fun i hi y z => (shift hi _ y z).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK (by linarith only [norm_nonneg y, norm_nonneg z])) (norm_nonneg _))) fun y => by
            obtain ⟨b, hb⟩ := h2 (p + c • y)
            refine ⟨b, ?_⟩
            have h3 : Tendsto (fun i => Ψ i m (P i x + c • y) - Ψ i m (p + c • y)) l (𝓝 0) := by
              have h4 : Tendsto (fun i => L * L ^ m * ‖P i x - p‖) l (𝓝 0) := by
                simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hp).const_mul (L * L ^ m))
              refine squeeze_zero_norm' (h1.mono fun i hi => ?_) h4
              have h5 := hi (P i x + c • y) (p + c • y)
              rwa [add_sub_add_right_eq_sub] at h5
            simpa using h3.add hb
        exact ⟨a, ha.congr' (hrec.mono fun i hi => (hi m x).symm)⟩
  obtain ⟨h1, h2⟩ := key j
  have hK : 0 ≤ L * L ^ j := by positivity
  choose a ha using hΨ' 0
  choose b hb using h2 0
  obtain ⟨A, hA⟩ : ∃ A, A = max (|a| + 1) (|b| + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have a0 : ∀ᶠ i in l, |Ψ i 0 0| ≤ A := ha.abs.eventually_le_const (by rw [hA]; exact (lt_add_one _).trans_le (le_max_left _ _))
  have b0 : ∀ᶠ i in l, |Ψ i j 0| ≤ A := hb.abs.eventually_le_const (by rw [hA]; exact (lt_add_one _).trans_le (le_max_right _ _))
  refine exists_tendsto_integral (H := fun i x => Ψ i 0 x * Ψ i j x) (L := 2 * ((L + A) * (L * L ^ j + A))) hμ (by positivity) ?_ fun x => ?_
  · filter_upwards [hΨ, h1, a0, b0] with i i1 i2 i3 i4 x y
    have e : Ψ i 0 x * Ψ i j x - Ψ i 0 y * Ψ i j y = Ψ i 0 x * (Ψ i j x - Ψ i j y) + (Ψ i 0 x - Ψ i 0 y) * Ψ i j y := by ring
    have size {G : (Z → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hG : ∀ x y, |G x - G y| ≤ K * ‖x - y‖) (hG0 : |G 0| ≤ A) (u v w : Z → ℝ) (hu : u = v ∨ u = w) : |G u| ≤ (K + A) * (1 + ‖v‖ + ‖w‖) := by
      have h3 := hG u 0
      rw [sub_zero] at h3
      have h4 : |G u| ≤ |G u - G 0| + |G 0| := by simpa using abs_add_le (G u - G 0) (G 0)
      have h5 : ‖u‖ ≤ ‖v‖ + ‖w‖ := by
        rcases hu with rfl | rfl
        · linarith only [norm_nonneg w]
        · linarith only [norm_nonneg v]
      nlinarith only [h3, h4, h5, hG0, hA0, hK, norm_nonneg v, norm_nonneg w, mul_le_mul_of_nonneg_left h5 hK, mul_nonneg hA0 (norm_nonneg v), mul_nonneg hA0 (norm_nonneg w)]
    have s1 := size hL i1 i3 x x y (.inl rfl)
    have s2 := size hK i2 i4 y x y (.inr rfl)
    have hN : 0 ≤ 1 + ‖x‖ + ‖y‖ := by positivity
    have m1 := mul_le_mul s1 (i2 x y) (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (i1 x y) s2 (abs_nonneg _) (by positivity)
    have hr : 0 ≤ (1 + ‖x‖ + ‖y‖) * ‖x - y‖ := by positivity
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith only [m1, m2, mul_nonneg (mul_nonneg (add_nonneg hL hA0) hA0) hr, mul_nonneg (mul_nonneg hA0 (add_nonneg hK hA0)) hr]
  · obtain ⟨a', ha'⟩ := hΨ' x
    obtain ⟨b', hb'⟩ := h2 x
    exact ⟨_, ha'.mul hb'⟩

end Phi44Eps.Proofs.FrozenLimit
