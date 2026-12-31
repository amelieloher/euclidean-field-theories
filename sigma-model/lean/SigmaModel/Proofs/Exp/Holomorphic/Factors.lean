module

public import SigmaModel.Proofs.Exp.Integrands.Factors
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import Mathlib.Analysis.Complex.Exponential

/-! The input-dependent factors in HolomorphicOutput (L1467–L1469, L6974–L6982, L7030). -/

public section

namespace SigmaModel.HolomorphicOutputAux

open Classical

/-- A parameter disk at fixed geometry and amplitudes. -/
structure InputDisk (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] where
  data : StepData
  T : Periods G
  T' : Periods G'
  F : ℂ → TermFamily ℂ n G
  k : ℂ → WeightFamily ℂ n G
  U : Set ℂ
  r : ℕ
  K : ℝ
  δ : ℝ
  κ : ℝ

namespace InputDisk

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The step with input parameter z. -/
abbrev step (D : InputDisk n G G') (z : ℂ) : StepOn ℂ n G G' :=
  ⟨D.data, D.T, D.T', D.F z, D.k z⟩

/-- Holomorphy and regularity assumptions on the disk. -/
structure IsRegular (D : InputDisk n G G') : Prop where
  openSet : IsOpen D.U
  regular : ∀ z ∈ D.U, (D.step z).IsRegular D.r D.K D.δ D.κ true
  smooth : ∀ o P E q, DifferentiableOn ℂ (fun z => D.F z o P E q) D.U
  cover : ∀ P J q, DifferentiableOn ℂ (fun z => D.k z P J q) D.U

variable (D : InputDisk n G G') (h : D.IsRegular)
include h

private theorem smooth_value {z : ℂ} (hz : z ∈ D.U) (hu : 0 < D.data.u)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : D.T.Short D.data.u E q) :
    ‖D.F z o P E q‖ ≤ D.δ := by
  obtain ⟨N, hN, hsum⟩ := (h.regular z hz).smooth.bound
  have hv := LogSmooth.jet_value (hN o P E) hu q
    (fun e he => (hq e he).trans_lt (by linarith))
  have hs := hsum o {(P, E)}
  simp only [Finset.sum_singleton] at hs
  exact hv.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans hv)
    (Real.one_le_exp (by positivity))).trans hs)

private theorem cover_value {z : ℂ} (hz : z ∈ D.U) (P : Finset G)
    (J : Finset (EdgeOf G)) (q : Config G n) :
    ‖D.k z P J q‖ ≤ D.κ := by
  by_cases hv : D.k z P J q = 0
  · simpa [hv] using (h.regular z hz).small'.1
  obtain ⟨N, hN, hsum⟩ := (h.regular z hz).cover.bound
  have hP : P.Nonempty := by
    obtain ⟨e, he⟩ := ((h.regular z hz).cover.active P J q hv).1
    have hs := ((h.regular z hz).cover.active P J q hv).2.1
    exact ⟨e.1, hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))⟩
  obtain ⟨x, hx⟩ := hP
  have hs := hsum x {(P,J)} (by simpa)
  simp only [Finset.sum_singleton] at hs
  exact (hN P J q).trans ((le_mul_of_one_le_left ((norm_nonneg _).trans (hN P J q))
    (Real.one_le_exp (by positivity))).trans hs)

variable (s : StepState n G G')

private theorem smoothExp_holomorphic (o : G') (P : Finset G') :
    DifferentiableOn ℂ (fun z => (D.step z).smoothExp s o P) D.U := by
  classical
  let X := D.step 0
  change DifferentiableOn ℂ (fun z => -∑ x ∈ X.sites {o},
    ∑ Q ∈ (X.sites P).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = P),
      ∑ E ∈ (X.edges P).powerset, (X.graphMask s E : ℂ) * D.F z x Q E s.q) D.U
  apply DifferentiableOn.neg
  refine DifferentiableOn.fun_sum fun x _ => DifferentiableOn.fun_sum fun Q _ =>
    DifferentiableOn.fun_sum fun E _ => ?_
  exact DifferentiableOn.mul (differentiableOn_const _) (h.smooth x Q E s.q)

omit h in
private theorem power_holomorphic {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D.U)
    (r : Fin 3) : DifferentiableOn ℂ (fun z => StepOn.powerPart r (f z)) D.U := by
  unfold StepOn.powerPart
  split_ifs
  · exact hf
  · exact (hf.pow 2).div_const 2
  · simp_rw [← Complex.exp_eq_exp_ℂ]
    exact (((Complex.differentiable_exp.differentiableOn.comp hf (Set.mapsTo_univ _ _)).sub
      (differentiableOn_const _)).sub hf).sub ((hf.pow 2).div_const 2)

/-- Every label factor is holomorphic with the physical spins and geometry held fixed. -/
theorem factor_holomorphic (l : StepLabel G G') :
    DifferentiableOn ℂ (fun z => (D.step z).factor s l) D.U := by
  let X := D.step 0
  cases l with
  | old P J =>
    change DifferentiableOn ℂ (fun z =>
      (X.att s (X.place (.old P J)) : ℂ) * D.k z P J s.q) D.U
    exact DifferentiableOn.mul (differentiableOn_const _) (h.cover P J s.q)
  | term kind o P r =>
    cases kind with
    | smooth =>
      change DifferentiableOn ℂ (fun z =>
        (X.att s (X.place (.term .smooth o P r)) : ℂ) *
          StepOn.powerPart r ((D.step z).smoothExp s o P)) D.U
      exact DifferentiableOn.mul (differentiableOn_const _)
        (power_holomorphic D (smoothExp_holomorphic D h s o P) r)
    | loc => exact differentiableOn_const (X.factor s (.term .loc o P r))
    | mat j => exact differentiableOn_const (X.factor s (.term (.mat j) o P r))
    | res => exact differentiableOn_const (X.factor s (.term .res o P r))
    | tail => exact differentiableOn_const (X.factor s (.term .tail o P r))
    | poly j => exact differentiableOn_const (X.factor s (.term (.poly j) o P r))
  | fineMark e b => exact differentiableOn_const (X.factor s (.fineMark e b))
  | blockMark Y => exact differentiableOn_const (X.factor s (.blockMark Y))
  | outMark f => exact differentiableOn_const (X.factor s (.outMark f))
  | prof a => exact differentiableOn_const (X.factor s (.prof a))
  | chart o => exact differentiableOn_const (X.factor s (.chart o))

/-- The smooth exponent has a parameter-independent bound for its finite sum. -/
private theorem smoothExp_bound (hu : 0 < D.data.u) (o : G') (P : Finset G') :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ D.U, ∀ q : Config G n,
      ‖(D.step z).smoothExp {s with q := q} o P‖ ≤ c := by
  classical
  let X := D.step 0
  let Qs := (X.sites P).powerset.filter fun Q => blocksOf X.g X.T X.T' Q = P
  let Es := (X.edges P).powerset
  refine ⟨(X.sites {o}).card * Qs.card * Es.card * |D.δ|, by positivity, ?_⟩
  intro z hz q
  unfold StepOn.smoothExp
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ X.sites {o}, ∑ Q ∈ Qs, ∑ E ∈ Es, |D.δ| := by
      refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun Q _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun E _ => ?_))
      by_cases hq : D.T.Short D.data.u E q
      · rw [norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (IntegrandBounded.graphMask_range (D.step z) s.B s.m s.V E q).1]
        exact (mul_le_mul
          (IntegrandBounded.graphMask_range (D.step z) s.B s.m s.V E q).2
          ((smooth_value D h hz hu x Q E q hq).trans (le_abs_self _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [IntegrandBounded.graphMask_zero (D.step z) s.B s.m s.V hu hq]
        simp
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

omit h in
private theorem power_bound (r : Fin 3) {c : ℝ} {v : ℂ} (hc : 0 ≤ c)
    (hv : ‖v‖ ≤ c) :
    ‖StepOn.powerPart r v‖ ≤ Real.exp c + 1 + c + c ^ 2 / 2 := by
  have hp : ‖v ^ 2 / 2‖ ≤ c ^ 2 / 2 := by
    rw [norm_div, norm_pow]
    norm_num
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv _) (by norm_num)
  have he : ‖NormedSpace.exp v‖ ≤ Real.exp c := by
    rw [← Complex.exp_eq_exp_ℂ]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hv)
  unfold StepOn.powerPart
  split_ifs
  · linarith [Real.exp_pos c, sq_nonneg c]
  · linarith [Real.exp_pos c]
  · calc
      _ ≤ ‖NormedSpace.exp v - 1 - v‖ + ‖v ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ (‖NormedSpace.exp v - 1‖ + ‖v‖) + ‖v ^ 2 / 2‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ ((‖NormedSpace.exp v‖ + ‖(1 : ℂ)‖) + ‖v‖) + ‖v ^ 2 / 2‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ _ := by simp only [norm_one]; linarith

omit h in
/-- A parameter-independent factor inherits its bound from a single input. -/
private theorem constant_factor_bound (z₀ : ℂ) (l : StepLabel G G')
    (he : ∀ z q, (D.step z).factor {s with q := q} l =
      (D.step z₀).factor {s with q := q} l)
    (hfixed : ∃ c, ∀ q, ‖(D.step z₀).factor {s with q := q} l‖ ≤ c) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ D.U, ∀ q, ‖(D.step z).factor {s with q := q} l‖ ≤ c := by
  obtain ⟨c, hc⟩ := hfixed
  refine ⟨max c 0, le_max_right _ _, fun z _ q => ?_⟩
  rw [he z q]
  exact (hc q).trans (le_max_left _ _)

/-- A uniform value bound for the old signed factor. -/
private theorem old_factor_bound (P : Finset G) (J : Finset (EdgeOf G)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ D.U, ∀ q,
      ‖(D.step z).factor {s with q := q} (.old P J)‖ ≤ c := by
  refine ⟨|D.κ|, abs_nonneg _, fun z hz q => ?_⟩
  rw [StepOn.factor, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (IntegrandBounded.att_range (D.step z) s.B s.m s.V
      ((D.step z).place (.old P J)) q).1]
  exact (mul_le_mul (IntegrandBounded.att_range (D.step z) s.B s.m s.V
    ((D.step z).place (.old P J)) q).2
    ((cover_value D h hz P J q).trans (le_abs_self _)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

/-- A uniform bound on the smooth exponent factor at every parameter. -/
private theorem smooth_factor_bound (hu : 0 < D.data.u) (o : G') (P : Finset G') (r : Fin 3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ D.U, ∀ q,
      ‖(D.step z).factor {s with q := q} (.term .smooth o P r)‖ ≤ c := by
  obtain ⟨c, hc, hb⟩ := smoothExp_bound D h s hu o P
  refine ⟨Real.exp c + 1 + c + c ^ 2 / 2, by positivity, fun z hz q => ?_⟩
  rw [StepOn.factor, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (IntegrandBounded.att_range (D.step z) s.B s.m s.V
      ((D.step z).place (.term .smooth o P r)) q).1]
  exact (mul_le_mul (IntegrandBounded.att_range (D.step z) s.B s.m s.V
    ((D.step z).place (.term .smooth o P r)) q).2
    (power_bound r hc (hb z hz q)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform bounds on the varying factors and the unchanged factors together. -/
theorem factor_bound (hu : 0 < D.data.u) (z₀ : ℂ) (l : StepLabel G G')
    (hfixed : ∃ c, ∀ q, ‖(D.step z₀).factor {s with q := q} l‖ ≤ c) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ D.U, ∀ q, ‖(D.step z).factor {s with q := q} l‖ ≤ c := by
  cases l with
  | old P J => exact old_factor_bound D h s P J
  | term kind o P r =>
    cases kind
    case smooth => exact smooth_factor_bound D h s hu o P r
    all_goals
      apply constant_factor_bound D s z₀ _ _ hfixed
      intro z q
      rfl
  | fineMark | blockMark | outMark | prof | chart =>
    apply constant_factor_bound D s z₀ _ _ hfixed
    intro z q
    rfl

end InputDisk
end SigmaModel.HolomorphicOutputAux
