module

public import YMFlow.M2.Proofs.OnEvent.PjT
public import YMFlow.Lib.Resolvent.Resolvent10

/-!
# OnEvent: the quadratic term (09:322-334)

The derivatives of `½⟨B, K'B⟩` on the torus at the field of `Y` against those on `ℤ⁴` at the lifted field.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.M2 MvPolynomial

variable {N : ℕ} {Lc : ℕ+}

theorem sum_cube1 {o : Pt ℤ} {R : ℕ} (hL : 2 * R + 1 < (Lc : ℕ)) {H : Link (Torus Lc) → ℝ}
    (hH : ∀ c, ¬ LinkOfCubeT (proj Lc o) R c → H c = 0) : ∑ c, H c = ∑ f ∈ cubeL o R, H (projLink Lc f) := by
  classical
  symm
  refine Finset.sum_of_injOn (projLink Lc) ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun c _ hc => hH c ?_)
    fun _ _ => rfl
  · intro a ha b hb h
    exact link_eq_of_near (by omega) (mem_cubeL.1 ha).1 (mem_cubeL.1 hb).1 h
  · intro hn
    obtain ⟨e, he, hp⟩ := exists_lift hL hn
    exact hc ⟨e, Finset.mem_coe.2 he, hp⟩

theorem eval_kapT (K' : Link (Torus Lc) → Link (Torus Lc) → ℝ) (b : Cs Lc N) (B : Field (Torus Lc) (Lie N)) :
    eval (coordC B) (kapT K' b) = ∑ f, K' b.1 f * inner ℝ (lieBasis N b.2) (B f) := by
  simp only [kapT, map_sum, map_mul, eval_C, eval_X, coordC]

theorem pderiv_kapT (K' : Link (Torus Lc) → Link (Torus Lc) → ℝ) (a b : Cs Lc N) :
    pderiv a (kapT K' b) = C (K' b.1 a.1 * if a.2 = b.2 then 1 else 0) := by
  classical
  simp only [kapT, map_sum, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a.2 = b.2
    · have : (a.1, b.2) = a := Prod.ext rfl h.symm
      rw [this, if_pos h]; simp
    · rw [if_neg h, mul_zero, map_zero, Pi.single_eq_of_ne (fun hc => h (by rw [← hc])), mul_zero]
  · intro f _ hf
    rw [Pi.single_eq_of_ne (fun hc => hf (by rw [← hc])), mul_zero]
  · simp

/-- **The derivatives of the quadratic term.** -/
theorem quad_sub_le {o : Pt ℤ} {R : ℕ} (hL : 2 * R + 1 < (Lc : ℕ)) {KT : Link (Torus Lc) → Link (Torus Lc) → ℝ}
    {KZ : Kern} (hs : KZ.IsSymm) {E P : ℝ} (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hK : ∀ e ∈ cubeL o R, ∀ f ∈ cubeL o R, |KT (projLink Lc e) (projLink Lc f) - KZ e f| ≤ E)
    {B : Field (Torus Lc) (Lie N)} (hB : ∀ g, ¬ LinkOfCubeT (proj Lc o) R g → B g = 0) (hBP : ∀ f, ‖B f‖ ≤ P)
    {j : ℕ} (hj : j < 3) {es : Fin (j + 1) → Link ℤ} (he : ∀ i, es i ∈ cubeL o R) (as : Fin (j + 1) → LieIdx N) :
    |eval (coordC B) (kdv KT (wL (fun i => projLink Lc (es i)) as)) -
        (1 / 2) * quadDeriv KZ (cubeLift o R B) (j + 1) es (fun i => lieBasis N (as i))| ≤
      (1 + (cubeL o R).card * P) * E := by
  classical
  have hs' : ∀ e f, KZ f e = KZ e f := fun e f => (hs e f).symm
  have hcP : 0 ≤ ((cubeL o R).card : ℝ) * P := by positivity
  interval_cases j
  · have e1 : wL (fun i => projLink Lc (es i)) as = [(projLink Lc (es 0), as 0)] := by simp [wL, List.ofFn_succ]
    rw [e1, kdv, eval_kapT]
    have e2 : quadDeriv KZ (cubeLift o R B) (0 + 1) es (fun i => lieBasis N (as i)) =
        ∑' f, (KZ (es 0) f + KZ f (es 0)) * inner ℝ (lieBasis N (as 0)) (cubeLift o R B f) := rfl
    rw [e2, tsum_eq_sum (s := cubeL o R) fun f hf => by rw [cubeLift_notMem B hf, inner_zero_right, mul_zero],
      sum_cube1 hL fun c hc => by rw [hB c hc, inner_zero_right, mul_zero], Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (E * P) fun f hf => ?_).trans ?_)
    · rw [cubeLift_mem B hf, hs' (es 0) f]
      have e3 : KT (projLink Lc (es 0)) (projLink Lc f) * inner ℝ (lieBasis N (as 0)) (B (projLink Lc f)) -
          1 / 2 * ((KZ (es 0) f + KZ (es 0) f) * inner ℝ (lieBasis N (as 0)) (B (projLink Lc f))) =
          (KT (projLink Lc (es 0)) (projLink Lc f) - KZ (es 0) f) *
            inner ℝ (lieBasis N (as 0)) (B (projLink Lc f)) := by ring
      rw [e3, abs_mul]
      refine mul_le_mul (hK _ (he 0) _ hf) ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) hE
      rw [(lieBasis N).norm_eq_one, one_mul]
      exact hBP _
    · rw [nsmul_eq_mul]
      nlinarith
  · have e1 : wL (fun i => projLink Lc (es i)) as =
        [(projLink Lc (es 0), as 0), (projLink Lc (es 1), as 1)] := by simp [wL, List.ofFn_succ]
    have e2 : quadDeriv KZ (cubeLift o R B) (1 + 1) es (fun i => lieBasis N (as i)) =
        (KZ (es 0) (es 1) + KZ (es 1) (es 0)) * inner ℝ (lieBasis N (as 0)) (lieBasis N (as 1)) := rfl
    rw [e1, show kdv KT [(projLink Lc (es 0), as 0), (projLink Lc (es 1), as 1)] = pderiv (projLink Lc (es 0), as 0)
      (kapT KT (projLink Lc (es 1), as 1)) from rfl, pderiv_kapT, eval_C, e2, (lieBasis N).inner_eq_ite, hs' (es 1) (es 0)]
    have e3 : ∀ t : ℝ, KT (projLink Lc (es 1)) (projLink Lc (es 0)) * t -
        1 / 2 * ((KZ (es 1) (es 0) + KZ (es 1) (es 0)) * t) =
        (KT (projLink Lc (es 1)) (projLink Lc (es 0)) - KZ (es 1) (es 0)) * t := fun t => by ring
    simp only [e3, abs_mul]
    refine (mul_le_mul (hK _ (he 1) _ (he 0)) (show |(if as 0 = as 1 then (1 : ℝ) else 0)| ≤ 1 by
      split_ifs <;> simp) (abs_nonneg _) hE).trans ?_
    nlinarith
  · have e1 : wL (fun i => projLink Lc (es i)) as = [(projLink Lc (es 0), as 0), (projLink Lc (es 1), as 1),
        (projLink Lc (es 2), as 2)] := by simp [wL, List.ofFn_succ]
    have e2 : quadDeriv KZ (cubeLift o R B) (2 + 1) es (fun i => lieBasis N (as i)) = 0 := rfl
    rw [e1, show kdv KT [(projLink Lc (es 0), as 0), (projLink Lc (es 1), as 1), (projLink Lc (es 2), as 2)] =
      pderiv (projLink Lc (es 0), as 0) (pderiv (projLink Lc (es 1), as 1) (kapT KT (projLink Lc (es 2), as 2))) from rfl,
      pderiv_kapT, pderiv_C, e2]
    simp only [map_zero, mul_zero, sub_zero, abs_zero]
    positivity

/-- The kernel `K'` of the torus at the links of the cube. -/
theorem prime_near {p : BlockParams} {Kq : Kern} {c C : ℝ} (hc : 0 < c)
    (hT : (Kq.prime p).TransInv) (hW : YMFlow.Lib.OneStep.WRow (Kq.prime p) c C) {Lf : ℕ+}
    (hp : primeT p Lc Lf Kq = perKern Lc Lc (Kq.prime p)) {o : Pt ℤ} {R : ℕ} (hL : 4 * R + 1 < (Lc : ℕ)) :
    ∀ e ∈ cubeL o R, ∀ f ∈ cubeL o R,
      |primeT p Lc Lf Kq (projLink Lc e) (projLink Lc f) - Kq.prime p e f| ≤ Real.exp (-(c * (Lc : ℕ) / 2)) * C := by
  intro e he f hf
  rw [hp]
  refine YMFlow.Lib.Resolvent.perKern_approx hT hc.le hW Lc e f ?_
  have h1 : ldist e f ≤ 2 * R := by
    unfold ldist pdist
    refine Finset.sup_le fun α _ => ?_
    have a1 := abs_le.1 ((mem_cubeL.1 he).1 α)
    have a2 := abs_le.1 ((mem_cubeL.1 hf).1 α)
    show Int.natAbs ((e.1 - f.1) α) ≤ 2 * R
    rw [Pi.sub_apply]
    omega
  omega

end YMFlow.M2.Proofs.OnEvent
