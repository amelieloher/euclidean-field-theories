module

public import SigmaModel.Proofs.Pred.Poincare.TorusEnergy
public import SigmaModel.Proofs.Pred.Divergence.Proof
import SigmaModel.Proofs.Drift.MapRegularity.Localization

/-! CutStripQuadratic, P2:L2386–2404. The plane estimate uses the divergence representation. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Poincare

private theorem stripWeight_le {R : ℕ} {L : ℕ} {α E : ℝ} (hα : 0 ≤ α) (hE : 0 ≤ E)
    (x : Site R R) : stripWeight L α E x ≤ 1 + E := by
  unfold stripWeight
  have h₁ : Real.exp (-α * cutDistance x / L) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity)) (by positivity))
  have h₂ : Real.exp (-α * cutDistance x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hα) (by positivity))
  linarith [mul_le_mul_of_nonneg_left h₂ hE]

private theorem strip_mono {R L : ℕ} {α α' E : ℝ} (ha : α' ≤ α) (hE : 0 ≤ E)
    (x : Site R R) : stripWeight L α E x ≤ stripWeight L α' E x := by
  unfold stripWeight
  have hd : 0 ≤ (cutDistance x : ℝ) := by positivity
  have h : -α * cutDistance x ≤ -α' * cutDistance x :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  exact add_le_add (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hE)

private theorem edge_mass {a : ℝ} (ha : 0 < a) (s : Finset Edge) (x : Lattice) :
    (∑ e ∈ s, Real.exp (-a * stepNorm (x - e.1))) ≤
      2 * DriftHighPrediction.latticeExpSum a := by
  classical
  let t := s.image Prod.fst
  have hsub : s ⊆ t ×ˢ (Finset.univ : Finset (Fin 2)) := fun e he =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
  have hsm := DriftMapRegularity.summable_exp_lattice ha
  have hs : Summable (fun y : Lattice => Real.exp (-a * euclNorm (x-y))) :=
    hsm.comp_injective (fun _ _ he => by simpa using he)
  have hsum : (∑' y : Lattice, Real.exp (-a * euclNorm (x-y))) =
      DriftHighPrediction.latticeExpSum a := by
    exact (Equiv.subLeft x).tsum_eq (fun y => Real.exp (-a * euclNorm y))
  calc
    _ ≤ ∑ e ∈ t ×ˢ (Finset.univ : Finset (Fin 2)),
        Real.exp (-a * stepNorm (x - e.1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
    _ = 2 * ∑ y ∈ t, Real.exp (-a * stepNorm (x-y)) := by
      simp [Finset.sum_product, Finset.mul_sum]
    _ ≤ 2 * ∑ y ∈ t, Real.exp (-a * euclNorm (x-y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (ObsLoads.euclNorm_le_stepNorm _) (neg_nonpos.mpr ha.le))
    _ ≤ 2 * DriftHighPrediction.latticeExpSum a := by
      rw [← hsum]
      gcongr
      exact hs.sum_le_tsum _ fun _ _ => Real.exp_nonneg _

private theorem grad_supported (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    ∃ s : Finset Edge, ∀ e ∉ s, grad f e = 0 := by
  classical
  let t := hf.toFinset ×ˢ (Finset.univ : Finset (Fin 2))
  refine ⟨t ∪ t.image (fun e => (e.1 - unitStep e.2, e.2)), ?_⟩
  intro e he
  have h₀ : f e.1 = 0 := by
    by_contra hn
    exact he (Finset.mem_union_left _ (Finset.mem_product.mpr
      ⟨hf.mem_toFinset.mpr hn, Finset.mem_univ _⟩))
  have h₁ : f (e.1 + unitStep e.2) = 0 := by
    by_contra hn
    apply he
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr
      ⟨(e.1 + unitStep e.2, e.2), Finset.mem_product.mpr
        ⟨hf.mem_toFinset.mpr hn, Finset.mem_univ _⟩, by simp⟩
  simp [grad, h₀, h₁]

private theorem edge_form_bound {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (B : Edge → Edge → ℝ) (hs : ∀ e f, B e f = B f e)
    (he : ∀ e f, |B e f| ≤ M * Real.exp (-a * stepNorm (e.1-f.1)))
    (f : Lattice → ℝ) (hf : (Function.support f).Finite) :
    |∑' e, grad f e * (∑' e', B e e' * grad f e')| ≤
      (2 * DriftHighPrediction.latticeExpSum a) * M * planeDirichlet f := by
  obtain ⟨s, hzero⟩ := grad_supported f hf
  have hrow (e : Edge) : ∑ e' ∈ s, |B e e'| ≤ M * (2 * DriftHighPrediction.latticeExpSum a) := by
    calc
      _ ≤ ∑ e' ∈ s, M * Real.exp (-a * stepNorm (e.1-e'.1)) :=
        Finset.sum_le_sum fun e' _ => he e e'
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (edge_mass ha s e.1) hM
  have h₁ : (∑' e, grad f e * (∑' e', B e e' * grad f e')) =
      ∑ e ∈ s, ∑ e' ∈ s, grad f e * B e e' * grad f e' := by
    rw [tsum_eq_sum (s := s) (fun e h => by simp [hzero e h])]
    apply Finset.sum_congr rfl
    intro e _
    rw [tsum_eq_sum (s := s) (fun e' h => by simp [hzero e' h]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e' _
    ring
  have h₂ : planeDirichlet f = ∑ e ∈ s, grad f e ^ 2 :=
    tsum_eq_sum (fun e h => by simp [hzero e h])
  have hpair (e e' : Edge) :
      |grad f e * B e e' * grad f e'| ≤
        |B e e'| * (grad f e ^ 2 + grad f e' ^ 2) / 2 := by
    rw [abs_mul, abs_mul]
    have h := sq_nonneg (|grad f e| - |grad f e'|)
    have h' : |grad f e| * |grad f e'| ≤ (grad f e ^ 2 + grad f e' ^ 2) / 2 := by
      nlinarith [sq_abs (grad f e), sq_abs (grad f e')]
    calc
      _ = |B e e'| * (|grad f e| * |grad f e'|) := by ring
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)
  have hswap : (∑ e ∈ s, ∑ e' ∈ s, |B e e'| * grad f e' ^ 2) =
      ∑ e ∈ s, ∑ e' ∈ s, |B e e'| * grad f e ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun e' _ => by rw [hs e' e]
  rw [h₁, h₂]
  calc
    _ ≤ ∑ e ∈ s, ∑ e' ∈ s, |grad f e * B e e' * grad f e'| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ e ∈ s, ∑ e' ∈ s, |B e e'| * (grad f e ^ 2 + grad f e' ^ 2) / 2 :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hpair e e'
    _ = ∑ e ∈ s, (∑ e' ∈ s, |B e e'|) * grad f e ^ 2 := by
      simp_rw [← Finset.sum_div, mul_add, Finset.sum_add_distrib]
      rw [hswap]
      simp_rw [← Finset.sum_mul]
      ring
    _ ≤ ∑ e ∈ s, (M * (2 * DriftHighPrediction.latticeExpSum a)) * grad f e ^ 2 :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hrow e) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem CutStripQuadratic.proof : CutStripQuadratic.Stmt := by
  intro rate hr
  obtain ⟨C₀, hC₀, htor⟩ := torus_form_bound hr
  obtain ⟨C₁, hC₁, hplane⟩ := CutDivergence.proof rate hr
  let C₂ := 2 * DriftHighPrediction.latticeExpSum (rate / 4) * C₁
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    have := DriftHighPrediction.latticeExpSum_pos (show 0 < rate / 4 by positivity)
    positivity
  refine ⟨C₀ + C₂, by positivity, ?_⟩
  intro α A E hα hA hE g hg D hsym hzero hstrip
  let M := A * (1 + E) / g.L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have he (x y : g.X) : |D x y| ≤ M * Real.exp (-rate * siteDist x y) := by
    have h := hstrip x y
    rw [Matrix.zero_apply, sub_zero] at h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    dsimp [M]
    rw [show A * (1 + E) / (g.L : ℝ) = A / g.L * (1 + E) by ring]
    exact mul_le_mul_of_nonneg_left (stripWeight_le hα.le hE x) (by positivity)
  constructor
  · intro f
    have hd : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ C₀ * M * dirichlet f := htor g.fine M hM D hsym hzero he f
      _ ≤ (C₀+C₂) * M * dirichlet f := by gcongr; linarith
      _ = _ := by dsimp [M]; ring
  · intro f hf
    let α' := min α (rate / 16)
    have hα' : 0 < α' := lt_min hα (by positivity)
    have hsmall : α' < rate / 8 := (min_le_right _ _).trans_lt (by linarith)
    have hstrip' : StripBound g.L α' A E rate D 0 := fun x y =>
      (hstrip x y).trans (by
        gcongr
        exact strip_mono (min_le_left _ _) hE x)
    obtain ⟨B, hform, hbound, hBs, _, _⟩ :=
      hplane α' A E hα' hsmall hA hE g hg D hsym hzero hstrip'
    rw [planeQuadratic, hform f f hf hf]
    have hb (e e' : Edge) : |B e e'| ≤
        (C₁*M) * Real.exp (-(rate / 4) * stepNorm (e.1-e'.1)) := by
      calc
        _ ≤ C₁ * A * (1 + E) / g.L * Real.exp (-rate * stepNorm (e.1-e'.1) / 4) :=
          hbound e e'
        _ = _ := by
          dsimp [M]
          rw [show -rate * (stepNorm (e.1-e'.1) : ℝ) / 4 =
            -(rate / 4) * stepNorm (e.1-e'.1) by ring]
          ring
    have hd : 0 ≤ planeDirichlet f := tsum_nonneg fun _ => sq_nonneg _
    calc
      _ ≤ (2 * DriftHighPrediction.latticeExpSum (rate / 4)) * (C₁*M) *
          planeDirichlet f := edge_form_bound (by positivity) (by positivity) B hBs hb f hf
      _ = C₂ * M * planeDirichlet f := by dsimp [C₂]; ring
      _ ≤ (C₀+C₂) * M * planeDirichlet f := by gcongr; linarith
      _ = _ := by dsimp [M]; ring

end SigmaModel



