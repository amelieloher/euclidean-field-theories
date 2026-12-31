module

public import SigmaModel.Statements.JoinCont.MeanAssembly

/-! # C2 walk, P2:L4162–4171
Construct the continuous walk from the finite greedy sequence, then read the release or collar.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace SigmaModel

open JoinContMean

/-- One step of the walk is a homotopy. -/
private theorem stepHom {C : ℝ} (hC : 0 < C)
    {R : ℝ} {v : JoinContField} {c : Sph 3} {χ : E2 → ℝ} {a : Fin 3} {S : Set E2} {H : ℝ}
    (hs : ContDiffOn ℝ 2 (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2)
        (Set.univ ×ˢ joinContRegion R) ∧
      (∀ τ, JoinContRegular R (joinContStep v c χ a τ)) ∧ joinContStep v c χ a 0 = v ∧
      (∀ τ x, χ x = 0 → joinContStep v c χ a τ x = v x) ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ joinContRegion R,
        ‖joinContStep v c χ a s x - joinContStep v c χ a t x‖ ≤ C * |s - t|)
    {ε : ℝ} (hε : |ε| ≤ 1) (hS : ∀ x ∉ S, χ x = 0)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, joinContEnergy (joinContStep v c χ a (t * ε)) (joinContDisk R) ≤ H) :
    JoinContHomotopy R S H v (joinContStep v c χ a ε) (fun t => joinContStep v c χ a (t * ε)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have ho : IsOpen (Set.univ ×ˢ joinContRegion R : Set (ℝ × E2)) :=
    isOpen_univ.prod Metric.isOpen_ball
  have cm : ContinuousOn (fun tx : ℝ × E2 => (tx.1 * ε, tx.2)) (Icc 0 1 ×ˢ joinContRegion R) := by
    fun_prop
  refine ⟨by simp [h3], by simp, fun t ht => ⟨h2 _, fun x hx => h4 _ x (hS x hx), hE t ht⟩, ?_, ?_,
    C * |ε|, by positivity, fun s hs t ht x hx => ?_⟩
  · exact h1.continuousOn.comp cm (fun x hx => ⟨trivial, hx.2⟩)
  · have hd := h1.continuousOn_fderiv_of_isOpen ho (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have := (hd.comp cm (fun x hx => ⟨trivial, hx.2⟩)).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E2))
    refine this.congr fun tx htx => ?_
    have hp : ((tx.1 * ε, tx.2) : ℝ × E2) ∈ (Set.univ ×ˢ joinContRegion R : Set (ℝ × E2)) :=
      ⟨trivial, htx.2⟩
    have hdiff : HasFDerivAt (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2)
        (fderiv ℝ (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2) (tx.1 * ε, tx.2))
        (tx.1 * ε, tx.2) :=
      ((h1.differentiableOn (by norm_num) _ hp).differentiableAt (ho.mem_nhds hp)).hasFDerivAt
    have hi : HasFDerivAt (fun y : E2 => ((tx.1 * ε, y) : ℝ × E2)) (ContinuousLinearMap.inr ℝ ℝ E2)
        tx.2 := hasFDerivAt_prodMk_right _ _
    exact (hdiff.comp tx.2 hi).fderiv
  · have hb : ∀ t ∈ Icc (0 : ℝ) 1, t * ε ∈ Icc (-1 : ℝ) 1 := fun t ht => by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ht.1]; nlinarith [abs_nonneg ε, ht.1, ht.2]
    refine (h5 _ (hb s hs) _ (hb t ht) x hx).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul]; ring

private theorem pot_mono {R α ν A ρ s B c χ} {v q : JoinContField} (hα : 0 < α)
    (hA : 0 < A) (hs : 0 < s) (hB : 1 ≤ B) {η T : ℝ} (hw : ∀ x, 0 ≤ joinTimeWeight (χ x) T) :
    (joinContEnergy q (joinContDisk R) - joinContEnergy v (joinContDisk R) + ν) / α ≤
      joinContPotential R α ν A ρ s B η c χ v q T := by
  unfold joinContPotential
  have a1 : 0 ≤ ∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) T * Real.sqrt (joinDefect c (q x) + η) :=
    integral_nonneg fun x => by have := hw x; positivity
  have a2 : 0 ≤ joinTraceDefect q c ρ η :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have a3 : 0 ≤ joinTraceEnergy q ρ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have a4 := joinCont_energy_nonneg q (joinContBand ρ s)
  have a5 : 0 ≤ A * Real.exp (-T) * joinTraceDefect q c ρ η := by positivity
  have a6 : 0 ≤ (joinTraceEnergy q ρ / (16 * B) + joinContEnergy q (joinContBand ρ s) /
    (64 * s * B)) / 16 := by positivity
  linarith

private theorem trace_ints {R ρ η : ℝ} (hρ : Real.exp ρ < R + 2) {v : JoinContField}
    (hv : JoinContRegular R v) (c : Sph 3) :
    Continuous (fun θ => Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + η)) ∧
    Continuous (fun θ => Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + η)) := by
  have hc := angular_cont hρ hv
  have hr : ∀ θ, joinPolar ρ θ ∈ joinContRegion R := fun θ => by
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
  exact ⟨by fun_prop, (defect_contOn hv c η).comp_continuous (polar_cont ρ).continuous hr⟩

/-- the regularization of the starting potential -/
private theorem pot_reg {R α ν A ρ s B c χ t η} {v : JoinContField} (hα : 0 < α) (hA : 0 < A)
    (ht : 0 ≤ t) (hη : 0 ≤ η) (hρ : Real.exp ρ < R + 2) (hv : JoinContRegular R v)
    (hχ : ContDiff ℝ 2 χ) :
    joinContPotential R α ν A ρ s B η c χ v v t ≤ joinContPotential R α ν A ρ s B 0 c χ v v t +
      Real.sqrt η * ((4 * Real.sqrt 2 / α) * t * (∫ x in joinContDisk R, ‖fderiv ℝ χ x‖ ^ 2) +
        4 * Real.pi * A) := by
  have sq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x + η) ≤ Real.sqrt x + Real.sqrt η := fun x hx => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hη, Real.sqrt_nonneg x, Real.sqrt_nonneg η,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg η)]
  have hsub : joinContDisk R ⊆ joinContRegion R := Metric.closedBall_subset_ball (by linarith)
  have hd : Continuous fun x => ‖fderiv ℝ χ x‖ ^ 2 :=
    (hχ.continuous_fderiv (by norm_num)).norm.pow 2
  have iX : IntegrableOn (fun x => ‖fderiv ℝ χ x‖ ^ 2) (joinContDisk R) :=
    hd.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h1 : (∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) t * Real.sqrt (joinDefect c (v x) + η)) ≤
      (∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) t * Real.sqrt (joinDefect c (v x) + 0)) +
      ((4 * Real.sqrt 2 / α) * t * Real.sqrt η) * ∫ x in joinContDisk R, ‖fderiv ℝ χ x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on (dens_int ht hv c hχ) ((dens_int (η := 0)
      (k := 4 * Real.sqrt 2 / α) ht hv c hχ).add (iX.const_mul _))
      Metric.isClosed_closedBall.measurableSet fun x hx => ?_)
      (le_of_eq (integral_add (dens_int ht hv c hχ) (iX.const_mul _)))
    have w := weight_bd (χ x) ht
    have d := (defect_nn (c := c) (hv.2 x (hsub hx))).1
    have k0 : 0 ≤ 4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 := by positivity
    have w1 := w.1
    show _ ≤ (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) t * Real.sqrt (joinDefect c (v x) + 0) +
      ((4 * Real.sqrt 2 / α) * t * Real.sqrt η) * ‖fderiv ℝ χ x‖ ^ 2
    rw [add_zero]
    calc _ ≤ 4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t *
          (Real.sqrt (joinDefect c (v x)) + Real.sqrt η) := by gcongr; exact sq _ d
      _ = 4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t *
          Real.sqrt (joinDefect c (v x)) +
          4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt η * joinTimeWeight (χ x) t := by ring
      _ ≤ 4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) t *
          Real.sqrt (joinDefect c (v x)) +
          4 * Real.sqrt 2 / α * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt η * t := by
        gcongr; exact w.2
      _ = _ := by ring
  have hr : ∀ θ, joinPolar ρ θ ∈ joinContRegion R := fun θ => by
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
  have h2 : joinTraceDefect v c ρ η ≤ joinTraceDefect v c ρ 0 + 4 * Real.pi * Real.sqrt η := by
    obtain ⟨c1, c2⟩ := trace_ints (η := η) hρ hv c
    obtain ⟨c3, c4⟩ := trace_ints (η := 0) hρ hv c
    unfold joinTraceDefect
    have : (4 * Real.pi * Real.sqrt η) = ∫ _ in (0 : ℝ)..(2 * Real.pi), 2 * Real.sqrt η := by
      simp; ring
    rw [this]
    refine le_trans (intervalIntegral.integral_mono_on (by positivity)
      ((c1.add c2).intervalIntegrable _ _)
      (((c3.add c4).add (continuous_const (y := 2 * Real.sqrt η))).intervalIntegrable _ _)
      fun θ _ => ?_) (le_of_eq (intervalIntegral.integral_add
        ((c3.add c4).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)))
    show _ ≤ Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + 0) +
      Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + 0) + 2 * Real.sqrt η
    have := sq (‖joinAngularDeriv v ρ θ‖ ^ 2) (by positivity)
    have := sq _ (defect_nn (c := c) (hv.2 _ (hr θ))).1
    simp only [add_zero]; linarith
  have h3 : A * Real.exp (-t) * joinTraceDefect v c ρ η ≤
      A * Real.exp (-t) * joinTraceDefect v c ρ 0 + A * (4 * Real.pi * Real.sqrt η) := by
    have e : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ A * Real.exp (-t) * (joinTraceDefect v c ρ 0 + 4 * Real.pi * Real.sqrt η) := by gcongr
      _ = A * Real.exp (-t) * joinTraceDefect v c ρ 0 +
          A * (4 * Real.pi * Real.sqrt η) * Real.exp (-t) := by ring
      _ ≤ _ := by
        have : 0 ≤ A * (4 * Real.pi * Real.sqrt η) := by positivity
        nlinarith
  unfold joinContPotential
  linarith

private theorem walkCollar {R α ν A ρ s B η : ℝ} {c : Sph 3} {χ : E2 → ℝ}
    {v u : JoinContField} (hα : 0 < α) (hA : 0 < A) (hs0 : 0 < s) (hB : 1 ≤ B)
    (_hη : 0 ≤ η) (hR2 : Real.exp ρ < R + 2) (hu : JoinContRegular R u)
    (hlower : joinContEnergy v (joinContDisk R) - ν < joinContEnergy u (joinContDisk R))
    (henergy : joinContEnergy u (joinContDisk R) ≤
      joinContEnergy v (joinContDisk R) + 7 * α / 8 - ν)
    (hν : 0 < ν)
    (hΘ : joinContPotential R α ν A ρ s B η c χ v u 0 < 7 / 8) :
    joinContEnergy u (joinContDisk R) ≤ joinContEnergy v (joinContDisk R) + 7 * α / 8 ∧
      joinTraceDefect u c ρ 0 ≤ 1 / A ∧ joinTraceEnergy u ρ ≤ 256 * B ∧
      joinContEnergy u (joinContBand ρ s) ≤ 1024 * s * B := by
  unfold joinContPotential at hΘ
  have a0 : 0 ≤ (joinContEnergy u (joinContDisk R) - joinContEnergy v (joinContDisk R) + ν) / α :=
    div_nonneg (by linarith [hlower]) hα.le
  have a1 : 0 ≤ ∫ x in joinContDisk R, (4 * Real.sqrt 2 / α) * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) 0 * Real.sqrt (joinDefect c (u x) + η) :=
    integral_nonneg fun x => by have := (weight_bd (χ x) (le_refl (0 : ℝ))).1; positivity
  have a2 : 0 ≤ joinTraceDefect u c ρ η :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have a3 : 0 ≤ joinTraceEnergy u ρ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have a4 := joinCont_energy_nonneg u (joinContBand ρ s)
  have b2 : 0 ≤ A * joinTraceDefect u c ρ η := by positivity
  have b3 : 0 ≤ joinTraceEnergy u ρ / (16 * B) := by positivity
  have b4 : 0 ≤ joinContEnergy u (joinContBand ρ s) / (64 * s * B) := by positivity
  simp only [neg_zero, Real.exp_zero, mul_one] at hΘ
  refine ⟨by linarith [henergy, hν], ?_, ?_, ?_⟩
  · have hle : joinTraceDefect u c ρ 0 ≤ joinTraceDefect u c ρ η := by
      obtain ⟨c1, c2⟩ := trace_ints (η := η) hR2 hu c
      obtain ⟨c3, c4⟩ := trace_ints (η := 0) hR2 hu c
      refine intervalIntegral.integral_mono_on (by positivity) ((c3.add c4).intervalIntegrable _ _)
        ((c1.add c2).intervalIntegrable _ _) fun θ _ => ?_
      gcongr
    rw [le_div_iff₀ hA]; nlinarith
  · have : joinTraceEnergy u ρ / (16 * B) ≤ 16 := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  · have : joinContEnergy u (joinContBand ρ s) / (64 * s * B) ≤ 16 := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith

theorem joinContPotentialWalk_of_parts (hg : JoinGreedyWalk.Stmt) (hs : JoinContStepRegular.Stmt)
    (hE : JoinContEnergyMean.Stmt) (hP : JoinContPotentialTaylor.Stmt) :
    JoinContPotentialWalk.Stmt := by
  intro R a b r α ν A ρ s B t ha har hrb hbR hα hν hA hs0 hB ht hρb v c χ hv hχc hχ1 hstart
  obtain ⟨Cs, hCs, hs⟩ := hs
  obtain ⟨C₁, hC₁, hE⟩ := hE
  obtain ⟨hχi, hχcomp, hχsub, hχ01, -⟩ := hχc
  have hχ : ContDiff ℝ 2 χ := contDiff_infty.1 hχi 2
  have hannR : joinContAnnulus a b ⊆ Metric.ball 0 R := fun x hx => by
    simp only [Metric.mem_ball, dist_zero_right]; linarith [hx.2]
  obtain ⟨K, hK, hP⟩ := hP R α ν A ρ s B t hα hν hA hs0 hB ht (by linarith) v c χ hv hχi hχ01
    (hχsub.trans hannR) hχ1
  set X := ∫ x in joinContDisk R, ‖fderiv ℝ χ x‖ ^ 2 with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => by positivity
  have hR2 : Real.exp ρ < R + 2 := by
    have : Real.exp ρ < Real.exp (ρ + 4 * s) := Real.exp_lt_exp.2 (by linarith)
    linarith
  set Ev := joinContEnergy v (joinContDisk R) with hEv
  have hEv0 : 0 ≤ Ev := joinCont_energy_nonneg _ _
  -- Choose the regularizer before the step size.
  set D := (4 * Real.sqrt 2 / α) * t * X + 4 * Real.pi * A + t * K + 1 with hD
  have hD1 : 1 ≤ D := by
    have := Real.pi_pos
    have : 0 ≤ (4 * Real.sqrt 2 / α) * t * X := by positivity
    have : 0 ≤ 4 * Real.pi * A := by positivity
    have : 0 ≤ t * K := by positivity
    linarith
  set η := (1 / (32 * D)) ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hsη : Real.sqrt η = 1 / (32 * D) := Real.sqrt_sq (by positivity)
  have hDη : Real.sqrt η * D = 1 / 32 := by rw [hsη]; field_simp
  have hη1 : η ≤ 1 := by
    rw [hη]; refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  obtain ⟨C, hC, hP⟩ := hP η hη0 hη1
  have hsη0 := Real.sqrt_nonneg η
  -- Choose a subdivision small enough for both the drift and the path cap.
  set ε₀ := min (1 / C) (min (1 / (192 * t * C)) (α / (8 * C₁ * (Ev + α + X)))) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (6 * t / ε₀ ^ 2 + 1)
  have hN0 : (0 : ℝ) < N := by
    have : 0 < 6 * t / ε₀ ^ 2 := by positivity
    linarith
  set ε := Real.sqrt (6 * t / N) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hεsq : ε ^ 2 = 6 * t / N := Real.sq_sqrt (by positivity)
  have hεε : ε ≤ ε₀ := by
    have h : 6 * t / ε₀ ^ 2 ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [hε, Real.sqrt_le_left hε₀0.le, div_le_iff₀ hN0]
    linarith
  have e1 : ε ≤ 1 / C := hεε.trans (min_le_left _ _)
  have e2 : ε ≤ 1 / (192 * t * C) := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ α / (8 * C₁ * (Ev + α + X)) :=
    hεε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e4 : ε ≤ 1 := e1.trans (by rw [div_le_one (by linarith)]; exact hC)
  have hNh : (N : ℝ) * (ε ^ 2 / 6) = t := by rw [hεsq]; field_simp
  set d := ε ^ 2 / 6 * K * Real.sqrt η + C * ε ^ 3 with hd
  have hd0 : 0 ≤ d := by positivity
  let M := {q : JoinContField // JoinContRegular R q}
  let mv : Fin 6 → Fin 3 × ℝ := ![(0, ε), (0, -ε), (1, ε), (1, -ε), (2, ε), (2, -ε)]
  let S : Fin 6 → M → M := fun i q =>
    ⟨joinContStep q.1 c χ (mv i).1 (mv i).2, (hs R q.1 q.2 c χ hχ hχ01 _).2.1 _⟩
  let Θ : ℕ → M → ℝ := fun j q => joinContPotential R α ν A ρ s B η c χ v q.1 (t - j * (ε ^ 2 / 6))
  have hw : ∀ j : ℕ, j ≤ N → 0 ≤ t - j * (ε ^ 2 / 6) := by
    intro j hj
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ ε ^ 2 / 6 by positivity)
    linarith
  have hNd : (N : ℝ) * d ≤ 1 / 32 + 1 / 32 := by
    have x1 : (N : ℝ) * d = t * K * Real.sqrt η + 6 * t * C * ε := by
      calc (N : ℝ) * d = (N * (ε ^ 2 / 6)) * (K * Real.sqrt η) +
          (N * (ε ^ 2 / 6)) * (6 * C * ε) := by
            rw [hd]; ring
        _ = _ := by rw [hNh]; ring
    have x2 : t * K * Real.sqrt η ≤ 1 / 32 := by
      rw [← hDη, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hsη0
      have : 0 ≤ (4 * Real.sqrt 2 / α) * t * X := by positivity
      have : 0 ≤ 4 * Real.pi * A := by have := Real.pi_pos; positivity
      linarith
    have x3 : 6 * t * C * ε ≤ 1 / 32 := by
      rw [le_div_iff₀ (by positivity)] at e2; linarith
    linarith
  have hΘ0 : Θ 0 ⟨v, hv⟩ ≤ 3 / 4 + 1 / 32 := by
    have h := pot_reg (ν := ν) (s := s) (B := B) (c := c) hα hA ht.le hη0.le hR2 hv hχ
    have : Real.sqrt η * ((4 * Real.sqrt 2 / α) * t * X + 4 * Real.pi * A) ≤ 1 / 32 := by
      rw [← hDη]
      refine mul_le_mul_of_nonneg_left ?_ hsη0
      have : 0 ≤ t * K := by positivity
      linarith
    show joinContPotential R α ν A ρ s B η c χ v v (t - (0:ℕ) * (ε ^ 2 / 6)) ≤ _
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    linarith
  obtain ⟨q, q0, hqs, hqb⟩ := hg M N Θ S ⟨v, hv⟩ d (7 / 8) hd0 (by linarith) (by
    intro j hj q hq
    have hj' := hw (j + 1) hj
    push_cast at hj'
    have h := hP q.1 q.2 (t - j * (ε ^ 2 / 6)) ⟨hw j hj.le, by
      have : 0 ≤ (j : ℝ) * (ε ^ 2 / 6) := by positivity
      linarith⟩ (le_trans hq (by norm_num)) ε ⟨hε0.le, e1⟩ (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (add_assoc _ _ _)))
    have : t - ((j + 1 : ℕ) : ℝ) * (ε ^ 2 / 6) = t - j * (ε ^ 2 / 6) - ε ^ 2 / 6 := by
      push_cast; ring
    simp only [Θ, S, mv, this, joinMean, Fin.sum_univ_six, Fin.sum_univ_three]
    simp
    ring)
  have hEj : ∀ j ≤ N, joinContEnergy (q j).1 (joinContDisk R) ≤ Ev + 7 * α / 8 - ν := by
    intro j hj
    have h := (pot_mono (v := v) (q := (q j).1) (ν := ν) (c := c) (ρ := ρ) (η := η)
      (χ := χ) (R := R) hα hA hs0 hB (fun x => (weight_bd (χ x) (hw j hj)).1)).trans_lt (hqb j hj).2
    rw [div_lt_iff₀ hα] at h; linarith
  have hχ0 : ∀ x ∉ joinContAnnulus a b, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hχsub h)
  have hpath : ∀ j ≤ N, ∃ p, JoinContHomotopy R (joinContAnnulus a b) (Ev + α) v (q j).1 p := by
    intro j
    induction j with
    | zero => intro _; rw [q0]; exact ⟨_, joinContHomotopyConst hv (by linarith)⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨i, hi⟩ := hqs j (by omega)
      have hmv : |(mv i).2| ≤ ε := by
        fin_cases i <;> simp [mv, abs_of_pos hε0]
      have hst := hs R (q j).1 (q j).2 c χ hχ hχ01 (mv i).1
      suffices hh : ∃ p', JoinContHomotopy R (joinContAnnulus a b) (Ev + α) (q j).1
          (q (j + 1)).1 p' by
        obtain ⟨p', hp'⟩ := hh
        exact joinContHomotopyTrans _ _ _ _ _ _ _ _ hp hp'
      rw [hi]
      refine ⟨_, stepHom hCs hst (hmv.trans e4) hχ0 fun u hu => ?_⟩
      have hab : |u * (mv i).2| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hu.1]
        calc u * |(mv i).2| ≤ 1 * ε := by gcongr; exact hu.2
          _ = ε := one_mul _
      have h := (hE R (q j).1 (q j).2 c χ hχ hχ01 (joinContDisk R)
        Metric.isClosed_closedBall.measurableSet Subset.rfl).2 (mv i).1 (u * (mv i).2)
        (abs_le.1 (hab.trans e4))
      have h' := (abs_le.1 h).2
      have hEj' := hEj j (by omega)
      have hEq0 := joinCont_energy_nonneg (q j).1 (joinContDisk R)
      have k1 : C₁ * |u * (mv i).2| * (joinContEnergy (q j).1 (joinContDisk R) + X) ≤
          C₁ * ε * (Ev + α + X) := by gcongr; linarith
      have k2 : C₁ * ε * (Ev + α + X) ≤ α / 8 := by
        rw [le_div_iff₀ (by positivity)] at e3; linarith
      linarith
  by_cases hrel : ∃ j ≤ N, joinContEnergy (q j).1 (joinContDisk R) ≤ Ev - ν
  · obtain ⟨j, hj, hr⟩ := hrel
    obtain ⟨p, hp⟩ := hpath j hj
    exact ⟨_, p, hp, Or.inl hr⟩
  · push Not at hrel
    have hEN := hrel N le_rfl
    obtain ⟨p, hp⟩ := hpath N le_rfl
    refine ⟨_, p, hp, Or.inr ?_⟩
    have hq := (q N).2
    set u := (q N).1 with hu
    have hΘ : joinContPotential R α ν A ρ s B η c χ v u 0 < 7 / 8 := by
      have := (hqb N le_rfl).2
      simpa only [Θ, hNh, sub_self] using this
    exact walkCollar hα hA hs0 hB hη0.le hR2 hq hEN (hEj N le_rfl) hν hΘ

end SigmaModel
