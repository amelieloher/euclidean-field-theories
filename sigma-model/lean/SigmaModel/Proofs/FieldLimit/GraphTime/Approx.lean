module

public import SigmaModel.Statements.FieldLimit.Mesh
public import SigmaModel.Proofs.FieldLimit.GraphTime.Bernstein
public import SigmaModel.Proofs.FieldLimit.GraphTime.Polynomial

/-! # FieldGraphTimeApprox (l.field.coupling, L8186–L8191)

Approximation of a continuous graph-valued path by polynomials in time,
with uniform approximation of the derivative of its first coordinate. -/

public section

open Set Filter Polynomial
open scoped unitInterval

namespace SigmaModel.FieldGraphTimeApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scale_mem {T : ℝ} (hT : 0 < T) (x : I) :
    T * (x : ℝ) ∈ Icc 0 T := by
  exact ⟨mul_nonneg hT.le x.prop.1, mul_le_of_le_one_right hT.le x.prop.2⟩

private theorem secant_perturb {a b : E × E} {p q : E × E} {δ c : ℝ}
    (hc : 0 ≤ c) (ha : ‖a - p‖ ≤ δ) (hb : ‖b - q‖ ≤ δ) :
    ‖c • (a.1 - b.1) - c • (p.1 - q.1)‖ ≤ c * (δ + δ) := by
  have he : c • (a.1 - b.1) - c • (p.1 - q.1) =
      c • ((a - p).1 - (b - q).1) := by
    rw [← smul_sub]
    congr 1
    change a.1 - b.1 - (p.1 - q.1) = (a.1 - p.1) - (b.1 - q.1)
    abel
  rw [he, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_fst_le _).trans ha) ((norm_fst_le _).trans hb))) hc

private theorem approximate_samples (S : Submodule ℝ (E × E)) {T η : ℝ}
    (hT : 0 < T) (hη : 0 < η) (f : ℝ → E × E) (v : ℝ → E)
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hS : ∀ t ∈ Icc 0 T, f t ∈ closure (S : Set (E × E)))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (f s).1) (v t) (Icc 0 T) t) :
    ∃ (n : ℕ) (a : Fin (n + 2) → E × E), (∀ i, a i ∈ S) ∧
      ∀ x : I, ‖(∑ i : Fin (n + 2), bernstein (n + 1) i x • a i) -
        f (T * x)‖ ≤ η ∧
        ‖(∑ i : Fin (n + 1), bernstein n i x •
          (((n + 1 : ℝ) / T) • ((a i.succ).1 - (a i.castSucc).1))) - v (T * x)‖ ≤ η := by
  classical
  let fC : C(I, E × E) := ⟨fun x => f (T * x),
    hf.comp_continuous (by fun_prop) (scale_mem hT)⟩
  let vC : C(I, E) := ⟨fun x => v (T * x),
    hv.comp_continuous (by fun_prop) (scale_mem hT)⟩
  have hthird : 0 < η / 3 := by positivity
  have hfn := (tendsto_add_atTop_nat 1).eventually (eventually_bernstein_le fC hthird)
  have hvn := eventually_bernstein_le vC hthird
  have hdn := eventually_bernstein_secants_le hT (fun s => (f s).1) v hv hd hthird
  obtain ⟨n, hnF, hnV, hnD⟩ := (hfn.and (hvn.and hdn)).exists
  let c : ℝ := (n + 1 : ℝ) / T
  have hc : 0 < c := by dsimp [c]; positivity
  let δ : ℝ := η / (6 * (1 + c))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ η / 3 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hδ₂ : c * (δ + δ) ≤ η / 3 := by
    have he : δ * (6 * (1 + c)) = η := by
      dsimp [δ]
      field_simp
    nlinarith
  let s : Fin (n + 2) → E × E := fun i => f (T * bernstein.z i)
  have hex (i : Fin (n + 2)) :
      ∃ a ∈ S, ‖a - s i‖ ≤ δ := by
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp
      (hS _ (scale_mem hT (bernstein.z i))) δ hδ
    exact ⟨a, ha, by simpa [dist_eq_norm, norm_sub_rev, s] using hd.le⟩
  choose a ha hclose using hex
  refine ⟨n, a, ha, fun x => ⟨?_, ?_⟩⟩
  · have happrox := hnF x
    have hpert := bernstein_sum_sub_le x a s δ hclose
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, bernstein (n + 1) (i : Fin (n + 2)) x • s i)
      _).trans ((add_le_add hpert happrox).trans (by linarith))
  · let d : Fin (n + 1) → E := fun i => c • ((a i.succ).1 - (a i.castSucc).1)
    let e : Fin (n + 1) → E := fun i => c • ((s i.succ).1 - (s i.castSucc).1)
    let w : Fin (n + 1) → E := fun i => vC (bernstein.z i)
    have hdiff (i : Fin (n + 1)) : ‖d i - w i‖ ≤ 2 * (η / 3) := by
      have h1 : ‖d i - e i‖ ≤ η / 3 :=
        (secant_perturb hc.le (hclose i.succ) (hclose i.castSucc)).trans hδ₂
      have h2 : ‖e i - w i‖ ≤ η / 3 := hnD i
      exact (norm_sub_le_norm_sub_add_norm_sub _ (e i) _).trans
        ((add_le_add h1 h2).trans (by linarith))
    have hpert := bernstein_sum_sub_le x d w (2 * (η / 3)) hdiff
    have happrox := hnV x
    change ‖(∑ i : Fin (n + 1), bernstein n i x • d i) - vC x‖ ≤ η
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (∑ i : Fin (n + 1), bernstein n i x • w i) _).trans
      ((add_le_add hpert happrox).trans (by linarith))

private theorem graphTimeApprox (S : Submodule ℝ (E × E)) (T η : ℝ)
    (hT : 0 < T) (hη : 0 < η) (f : ℝ → E × E) (v : ℝ → E)
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hS : ∀ t ∈ Icc 0 T, f t ∈ closure (S : Set (E × E)))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (f s).1) (v t) (Icc 0 T) t) :
    ∃ (k : ℕ) (a : Fin k → E × E), (∀ i, a i ∈ S) ∧
      let g := fun t : ℝ => ∑ i : Fin k, t ^ i.val • a i
      ∀ t ∈ Icc 0 T, ‖g t - f t‖ ≤ η ∧ ‖deriv (fun s => (g s).1) t - v t‖ ≤ η := by
  obtain ⟨n, a, ha, happrox⟩ := approximate_samples S hT hη f v hf hv hS hd
  let p : Fin (n + 2) → ℝ[X] := fun i =>
    (bernsteinPolynomial ℝ (n + 1) i).comp (C T⁻¹ * X)
  have hp (i : Fin (n + 2)) (t : ℝ) :
      (p i).eval t = (bernsteinPolynomial ℝ (n + 1) i).eval (t / T) := by
    dsimp only [p]
    rw [eval_comp, eval_mul, eval_C, eval_X, div_eq_mul_inv, mul_comm t T⁻¹]
  obtain ⟨k, b, hb, heq⟩ := polynomial_combination S p a ha
  refine ⟨k, b, hb, ?_⟩
  dsimp only
  intro t ht
  let x : I := ⟨t / T, div_nonneg ht.1 hT.le,
    (div_le_iff₀ hT).2 (by simpa using ht.2)⟩
  have hx : T * (x : ℝ) = t := by
    dsimp [x]
    field_simp
  have hB (m j : ℕ) : (bernsteinPolynomial ℝ m j).eval (t / T) = bernstein m j x := rfl
  obtain ⟨hval, hder⟩ := happrox x
  rw [hx] at hval hder
  constructor
  · rw [← heq t]
    simpa only [hp, hB] using hval
  · have hfun : (fun s : ℝ => (∑ j : Fin k, s ^ j.val • b j).1) =
        (fun s : ℝ => ∑ i : Fin (n + 2),
          (bernsteinPolynomial ℝ (n + 1) i).eval (s / T) • (a i).1) := by
      funext s
      rw [← heq s, Prod.fst_sum]
      simp only [hp]
      rfl
    have hD := (hasDerivAt_bernstein_sum n (fun i => (a i).1) (t / T)).scomp t
      ((hasDerivAt_id t).div_const T)
    change HasDerivAt (fun s : ℝ => ∑ i : Fin (n + 2),
      (bernsteinPolynomial ℝ (n + 1) i).eval (s / T) • (a i).1) _ t at hD
    rw [hfun, hD.deriv]
    rw [smul_smul, div_mul_eq_mul_div, one_mul, Finset.smul_sum]
    simpa only [hB, smul_comm ((n + 1 : ℝ) / T)] using hder

end SigmaModel.FieldGraphTimeApprox

namespace SigmaModel

/-- Polynomial graph-time approximation for the resolvent tests. -/
theorem FieldGraphTimeApprox.proof : FieldGraphTimeApprox.Stmt := by
  intro E _ _ _ S T η hT hη f v hf hv hS hd
  exact FieldGraphTimeApprox.graphTimeApprox S T η hT hη f v hf hv hS hd

end SigmaModel
