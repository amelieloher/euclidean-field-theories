module

public import SigmaModel.Statements.Moves.Trace
public import SigmaModel.Proofs.Geom.Flow.Constant
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Trace expansion of the quadratic spin energy, P2:L1543–1552, L1559. -/

public section

namespace SigmaModel.QuadraticTrace

open Compact

variable {n : ℕ}

theorem projected_norm (η t : ℝ) (z q : Sph n) :
    ‖projectedFlow η t z q‖ = 1 := by
  obtain ⟨F, hF, _, h⟩ := ProjectedConstantFlow.proof n
  have he : F ((η,t), ((z : Amb n), (q : Amb n))) = projectedFlow η t z q :=
    hF η t z q
  rw [← he]
  exact (h η t z q).2.1

theorem projected_smooth (η : ℝ) (z q : Sph n) :
    ContDiff ℝ 2 (fun t => projectedFlow η t z q) := by
  obtain ⟨F, hF, hs, h⟩ := ProjectedConstantFlow.proof n
  let P (t : ℝ) := ((η,t), ((z : Amb n), (q : Amb n)))
  have hP : ContDiff ℝ 2 P := by dsimp [P]; fun_prop
  have hne (t : ℝ) : P t ∈ {p | Real.cosh (p.1.1 * p.1.2) +
      inner ℝ p.2.1 p.2.2 * Real.sinh (p.1.1 * p.1.2) ≠ 0} := by
    exact ne_of_gt ((Real.exp_pos _).trans_le (h η t z q).1)
  have hh := (hs.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp_contDiff hP hne
  -- The extension has the prescribed literal formula.
  have he : F ∘ P = fun t => projectedFlow η t z q := funext fun t => hF η t z q
  rw [he] at hh
  exact hh

private noncomputable def basisSpin (i : Fin n) : Sph n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

private noncomputable def pairCurve (a b : ℝ) (z u v : Sph n) (t : ℝ) : ℝ :=
  1 - inner ℝ (projectedFlow a t z u) (projectedFlow b t z v)

private theorem pair_smooth (a b : ℝ) (z u v : Sph n) :
    ContDiff ℝ 2 (pairCurve a b z u v) := by
  unfold pairCurve
  exact contDiff_const.sub ((projected_smooth a z u).inner ℝ (projected_smooth b z v))

private theorem pair_normalized (a b : ℝ) (z u v : Sph n) :
    (fun t => normalizedExtension
      (fun q : Config (Fin 2) n => 1 - inner ℝ (q 0 : Amb n) (q 1 : Amb n))
      (fun j => projectedFlow (![a,b] j) t z (![u,v] j))) = pairCurve a b z u v := by
  funext t
  have hn (j : Fin 2) : projectedFlow (![a,b] j) t z (![u,v] j) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [projected_norm]; norm_num)
  rw [normalizedExtension, dite_eq_left hn]
  simp [unitSpin, hat, projected_norm, pairCurve]

private theorem pair_trace (hpair : CompactPairTrace.Stmt) (hn : 3 ≤ n)
    (a b : ℝ) (u v : Sph n) :
    let s := 1 - inner ℝ (u : Amb n) (v : Amb n)
    ∑ i : Fin n, deriv (deriv (pairCurve a b (basisSpin i) u v)) 0 =
      (n-1 : ℝ) * (1-s) * (a-b)^2 - 2*a*b*s*(n-3+s) := by
  have h := (hpair n hn ![u,v] ![a,b]).1
  simp only [flowTrace] at h
  simp_rw [pair_normalized] at h
  simpa [basisSpin] using h

private theorem quadratic_curve {X : Type*} [Fintype X] {K : Matrix X X ℝ}
    (hzero : ∀ x, ∑ y, K x y = 0)
    (η : X → ℝ) (q : Config X n) (z : Sph n) :
    (fun t => normalizedExtension (spinQuadratic K)
      (fun x => projectedFlow (η x) t z (q x))) =
      fun t => ∑ x, ∑ y, (-K x y / 2) * pairCurve (η x) (η y) z (q x) (q y) t := by
  funext t
  have hn (x : X) : projectedFlow (η x) t z (q x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [projected_norm]; norm_num)
  rw [normalizedExtension, dite_eq_left hn]
  simp only [spinQuadratic, unitSpin, hat, projected_norm, inv_one, one_smul, pairCurve]
  have h (x y : X) : (-K x y / 2) *
      (1 - inner ℝ (projectedFlow (η x) t z (q x)) (projectedFlow (η y) t z (q y))) =
      -K x y / 2 + K x y *
        inner ℝ (projectedFlow (η x) t z (q x)) (projectedFlow (η y) t z (q y)) / 2 := by
    ring
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div]
  simp_rw [h, Finset.sum_add_distrib]
  have hz : (∑ y, -K x y / 2) = 0 := by
    rw [← Finset.sum_div]
    rw [Finset.sum_neg_distrib, hzero]
    norm_num
  rw [hz, zero_add]

private theorem deriv2_sum {X : Type*} [Fintype X] (F : X → ℝ → ℝ)
    (hs : ∀ x, ContDiff ℝ 2 (F x)) :
    deriv (deriv (fun t => ∑ x, F x t)) 0 = ∑ x, deriv (deriv (F x)) 0 := by
  have h : deriv (fun t => ∑ x, F x t) = fun t => ∑ x, deriv (F x) t := by
    funext t
    exact deriv_fun_sum fun x _ => ((hs x).differentiable (by norm_num)).differentiableAt
  rw [h, deriv_fun_sum fun x _ => (hs x).differentiable_deriv_two.differentiableAt]

private theorem deriv2_const_mul (k : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun t => k * f t)) 0 = k * deriv (deriv f) 0 := by
  have h : deriv (fun t => k * f t) = fun t => k * deriv f t := by
    funext t
    exact deriv_const_mul k (hf.differentiable (by norm_num) t)
  rw [h, deriv_const_mul k (hf.differentiable_deriv_two 0)]

theorem quadratic_trace_expansion (hpair : CompactPairTrace.Stmt) (hn : 3 ≤ n)
    {X : Type*} [Fintype X] {K : Matrix X X ℝ} (hzero : ∀ x, ∑ y, K x y = 0)
    (η : X → ℝ) (q : Config X n) :
    flowTrace η (spinQuadratic K) q =
      ∑ x, ∑ y, (-K x y / 2) *
        ((n-1 : ℝ) * inner ℝ (q x : Amb n) (q y : Amb n) * (η x - η y)^2 -
          2 * η x * η y * (1 - inner ℝ (q x : Amb n) (q y : Amb n)) *
            (n-3 + (1 - inner ℝ (q x : Amb n) (q y : Amb n)))) := by
  let F (i : Fin n) (x y : X) := pairCurve (η x) (η y) (basisSpin i) (q x) (q y)
  have hs (i : Fin n) (x y : X) : ContDiff ℝ 2 (F i x y) := pair_smooth ..
  have h (i : Fin n) : deriv (deriv (fun t => normalizedExtension (spinQuadratic K)
      (fun x => projectedFlow (η x) t (basisSpin i) (q x)))) 0 =
      ∑ x, ∑ y, (-K x y / 2) * deriv (deriv (F i x y)) 0 := by
    rw [quadratic_curve hzero]
    change deriv (deriv (fun t => ∑ x, ∑ y, (-K x y / 2) * F i x y t)) 0 = _
    rw [deriv2_sum _ (fun x => ContDiff.sum fun y _ => contDiff_const.mul (hs i x y))]
    apply Finset.sum_congr rfl
    intro x _
    rw [deriv2_sum _ (fun y => contDiff_const.mul (hs i x y))]
    apply Finset.sum_congr rfl
    intro y _
    exact deriv2_const_mul _ _ (hs i x y)
  unfold flowTrace
  change (∑ i : Fin n, deriv (deriv (fun t => normalizedExtension (spinQuadratic K)
    (fun x => projectedFlow (η x) t (basisSpin i) (q x)))) 0) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  simpa [F] using pair_trace hpair hn (η x) (η y) (q x) (q y)

end SigmaModel.QuadraticTrace
