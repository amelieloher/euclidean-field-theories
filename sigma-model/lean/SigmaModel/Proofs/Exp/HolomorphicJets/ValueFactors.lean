module

public import SigmaModel.Proofs.Exp.Integrands.Incoming
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import Mathlib.Analysis.Complex.Exponential

/-! Fixed-configuration factors on the complex input disk (L1467–L1469, L6974–L6982). -/

public section

namespace SigmaModel.HolomorphicJets

open Classical

/-- The input families and geometry held fixed along the complex parameter. -/
structure DiskParams (n : ℕ) (G G' : Type) [AddCommGroup G] [AddCommGroup G'] where
  data : StepData
  T : Periods G
  T' : Periods G'
  F : ℂ → TermFamily ℂ n G
  k : ℂ → WeightFamily ℂ n G

namespace DiskParams

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (D : DiskParams n G G')

abbrev step (z : ℂ) : StepOn ℂ n G G' := ⟨D.data,D.T,D.T',D.F z,D.k z⟩

/-- The input bounds and value holomorphy used under the fixed sampling law. -/
structure Admitted (U : Set ℂ) (r : ℕ) (K δ κ : ℝ) : Prop where
  openSet : IsOpen U
  regular : ∀ z ∈ U, (D.step z).IsRegular r K δ κ true
  smooth : ∀ o P E q, DifferentiableOn ℂ (fun z => D.F z o P E q) U
  cover : ∀ P J q, DifferentiableOn ℂ (fun z => D.k z P J q) U

variable {U : Set ℂ} {r : ℕ} {K δ κ : ℝ} (h : D.Admitted U r K δ κ)
include h

private theorem smooth_norm {z : ℂ} (hz : z ∈ U) (hu : 0 < D.data.u)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : D.T.Short D.data.u E q) : ‖D.F z o P E q‖ ≤ δ := by
  obtain ⟨a,ha,hs⟩ := (h.regular z hz).smooth.bound
  have hv := LogSmooth.jet_value (ha o P E) hu q
    (fun e he => (hq e he).trans_lt (by linarith))
  have h1 := hs o {(P,E)}
  simp only [Finset.sum_singleton] at h1
  exact hv.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans hv)
    (Real.one_le_exp (by positivity))).trans h1)

private theorem cover_norm {z : ℂ} (hz : z ∈ U) (P : Finset G)
    (J : Finset (EdgeOf G)) (q : Config G n) : ‖D.k z P J q‖ ≤ κ := by
  by_cases hzero : D.k z P J q = 0
  · simpa [hzero] using (h.regular z hz).small'.1
  obtain ⟨a,ha,hs⟩ := (h.regular z hz).cover.bound
  obtain ⟨he,hP,_,_⟩ := (h.regular z hz).cover.active P J q hzero
  obtain ⟨e,he⟩ := he
  have hx : e.1 ∈ P := hP (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
  have h1 := hs e.1 {(P,J)} (by simpa)
  simp only [Finset.sum_singleton] at h1
  exact (ha P J q).trans ((le_mul_of_one_le_left ((norm_nonneg _).trans (ha P J q))
    (Real.one_le_exp (by positivity))).trans h1)

theorem factor_holo (s : StepState n G G') (l : StepLabel G G') :
    DifferentiableOn ℂ (fun z => (D.step z).factor s l) U := by
  cases l with
  | old P J =>
    change DifferentiableOn ℂ (fun z => ((D.step 0).att s
      ((D.step 0).place (.old P J)) : ℂ) * D.k z P J s.q) U
    exact (differentiableOn_const _).mul (h.cover P J s.q)
  | term c o P p =>
    cases c
    case smooth =>
      have he : DifferentiableOn ℂ (fun z => (D.step z).smoothExp s o P) U := by
        let X := D.step 0
        change DifferentiableOn ℂ (fun z => -∑ x ∈ X.sites {o},
          ∑ Q ∈ (X.sites P).powerset.filter (fun Q => blocksOf X.g X.T X.T' Q = P),
            ∑ E ∈ (X.edges P).powerset, (X.graphMask s E : ℂ) * D.F z x Q E s.q) U
        exact (DifferentiableOn.fun_sum fun x _ => DifferentiableOn.fun_sum fun Q _ =>
          DifferentiableOn.fun_sum fun E _ =>
            (differentiableOn_const _).mul (h.smooth x Q E s.q)).neg
      change DifferentiableOn ℂ (fun z => ((D.step 0).att s
        ((D.step 0).place (.term .smooth o P p)) : ℂ) *
        StepOn.powerPart p ((D.step z).smoothExp s o P)) U
      apply (differentiableOn_const _).mul
      unfold StepOn.powerPart
      split_ifs
      · exact he
      · exact (he.pow 2).div_const 2
      · simp only [← Complex.exp_eq_exp_ℂ]
        exact (((Complex.differentiable_exp.differentiableOn.comp he
          (Set.mapsTo_univ _ _)).sub (differentiableOn_const _)).sub he).sub
            ((he.pow 2).div_const 2)
    case loc => exact differentiableOn_const ((D.step 0).factor s (.term .loc o P p))
    case mat j => exact differentiableOn_const ((D.step 0).factor s (.term (.mat j) o P p))
    case res => exact differentiableOn_const ((D.step 0).factor s (.term .res o P p))
    case tail => exact differentiableOn_const ((D.step 0).factor s (.term .tail o P p))
    case poly j => exact differentiableOn_const ((D.step 0).factor s (.term (.poly j) o P p))
  | fineMark e b => exact differentiableOn_const 1
  | blockMark Y => exact differentiableOn_const 1
  | outMark e => exact differentiableOn_const 1
  | prof a => exact differentiableOn_const ((D.step 0).factor s (.prof a))
  | chart o => exact differentiableOn_const ((D.step 0).factor s (.chart o))

private theorem smooth_exponent_bound (hu : 0 < D.data.u) (s : StepState n G G')
    (o : G') (P : Finset G') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ U, ∀ q : Config G n,
      ‖(D.step z).smoothExp {s with q := q} o P‖ ≤ B := by
  let X := D.step 0
  let Qs := (X.sites P).powerset.filter fun Q => blocksOf X.g X.T X.T' Q = P
  let Es := (X.edges P).powerset
  refine ⟨(X.sites {o}).card * Qs.card * Es.card * |δ|, by positivity, ?_⟩
  intro z hz q
  change ‖-∑ x ∈ X.sites {o}, ∑ Q ∈ Qs, ∑ E ∈ Es,
    (X.graphMask {s with q := q} E : ℂ) * D.F z x Q E q‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ∑ x ∈ X.sites {o}, ∑ Q ∈ Qs, ∑ E ∈ Es, |δ| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun E _ => ?_)))
      by_cases hq : D.T.Short D.data.u E q
      · have hm := IntegrandBounded.graphMask_range X s.B s.m s.V E q
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact (mul_le_mul hm.2 ((smooth_norm D h hz hu x Q E q hq).trans (le_abs_self _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [IntegrandBounded.graphMask_zero X s.B s.m s.V hu hq]
        simp
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

theorem factor_bound (hu : 0 < D.data.u) (z₀ : ℂ) (s : StepState n G G')
    (l : StepLabel G G')
    (hfixed : ∃ c, ∀ q, ‖(D.step z₀).factor {s with q := q} l‖ ≤ c) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ U, ∀ q, ‖(D.step z).factor {s with q := q} l‖ ≤ c := by
  have hconstant (he : ∀ z q, (D.step z).factor {s with q := q} l =
      (D.step z₀).factor {s with q := q} l) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ U, ∀ q, ‖(D.step z).factor {s with q := q} l‖ ≤ c := by
    obtain ⟨c,hc⟩ := hfixed
    refine ⟨max c 0, le_max_right _ _, fun z _ q => ?_⟩
    rw [he z q]
    exact (hc q).trans (le_max_left _ _)
  cases l with
  | old P J =>
    refine ⟨|κ|, abs_nonneg _, fun z hz q => ?_⟩
    rw [StepOn.factor, norm_mul, RCLike.norm_ofReal]
    have hm := IntegrandBounded.att_range (D.step z) s.B s.m s.V
      ((D.step z).place (.old P J)) q
    rw [abs_of_nonneg hm.1]
    exact (mul_le_mul hm.2 ((cover_norm D h hz P J q).trans (le_abs_self _))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  | term c o P p =>
    cases c
    case smooth =>
      obtain ⟨B,hB,hb⟩ := smooth_exponent_bound D h hu s o P
      obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
        (f := StepOn.powerPart p) (by unfold StepOn.powerPart; split_ifs <;> fun_prop)
      refine ⟨max C 0, le_max_right _ _, fun z hz q => ?_⟩
      rw [StepOn.factor, norm_mul, RCLike.norm_ofReal]
      have hm := IntegrandBounded.att_range (D.step z) s.B s.m s.V
        ((D.step z).place (.term .smooth o P p)) q
      rw [abs_of_nonneg hm.1]
      have hv := hC _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hb z hz q)
      exact (mul_le_mul hm.2 (hv.trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    all_goals apply hconstant; intro z q; rfl
  | fineMark | blockMark | outMark | prof | chart =>
    apply hconstant
    intro z q
    rfl

end DiskParams
end SigmaModel.HolomorphicJets
