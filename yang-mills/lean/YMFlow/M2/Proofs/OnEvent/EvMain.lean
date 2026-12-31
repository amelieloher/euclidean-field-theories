module

public import YMFlow.M2.Proofs.OnEvent.EvMoment

/-!
# OnEvent: the derivatives of `H_{m+1}` at one coarse field of the event (09:336-356)

The data of `PtData.main` from l.polynomials: the normalised coefficients of the local polynomials have formal averages
and covariances with the bounds of that lemma, and the error of the expansion is the function of its first part.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly YMFlow.Lib.Series

variable {N : ℕ} {Lc Lf : ℕ+} {b : ℕ}

theorem localEval_smul (a : ℝ) (f : MvPolynomial (LocalVar b Lc Lf N) ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : localEval (a • f) A B = a * localEval f A B := by
  simp only [localEval, MvPolynomial.smul_eval]

section Cov

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {g h : Field (Torus Lf) (Lie N) → ℝ}

theorem gaussCovT_smul (a : ℝ) : gaussCovT Γ (fun Z => a * g Z) h = a * gaussCovT Γ g h := by
  simp only [gaussCovT, gaussExpT, mul_assoc, integral_const_mul, mul_sub]

theorem gaussCovDomain_smul (a : ℝ) (hd : GaussCovDomain Γ g h) : GaussCovDomain Γ (fun Z => a * g Z) h := by
  refine ⟨hd.1, hd.2.1.const_mul a, hd.2.2.1, ?_⟩
  have := hd.2.2.2.const_mul a
  simpa only [mul_assoc] using this

end Cov

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem avg_smul (S : EventSetting F m hm1 c₁ χ₀ D) (a : ℝ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (V : F.Coarse m) :
    S.avg (localEval (a • f)) V = a * S.avg (localEval f) V := by
  simp only [EventSetting.avg, localEval_smul, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

/-- The error of the expansion of l.polynomials. -/
def PhiS (S : EventSetting F m hm1 c₁ χ₀ D) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ)
    (Y : ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (R : Field (Torus (F.side m)) (Lie N) → ℝ) (n : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (V : F.Coarse m) : ℝ :=
  S.avg (localEval f) V - ∑ j ∈ Finset.range (n + 1), S.s ^ j * formalAvgT Γ J Y (localEval f) j (S.Bfld V) +
    gaussCovT Γ (fun Z => localEval f (applyJT J (S.Bfld V) + Z) (S.Bfld V)) (fun Z => R (applyJT J (S.Bfld V) + Z))

variable {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- **The derivatives of `H_{m+1}` at one coarse field.** -/
theorem ev_main (hD : DerivNorm.Stmt N) (H : HaarChart N) (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj)
    (hM : (stepMatT K.params (F.side (m + 1)) (F.side m) (W 0).kernel).PosDef) {n : ℕ}
    {y : ℕ → MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ} (hy : IsY K W H y)
    (S : EventSetting F m hm1 c₁ χ₀ D) (hχ : CutoffSpec χ₀) {Y : Link (Torus (F.side (m + 1))) → Prop} {V : F.Coarse m}
    {L : List (Cs (F.side (m + 1)) N)} (hL : L ≠ []) (hL3 : L.length ≤ 3)
    {R : Field (Torus (F.side m)) (Lie N) → ℝ} {P Q P₀ δ E M : ℝ} (hP : 1 ≤ P) (hQ : 0 < Q) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hM1 : 1 ≤ M) (hQP : Q * P₀ ≤ P) (hδ1 : ((n : ℝ) + 1) * (Q * δ) ≤ 1)
    (hBD : BD 3 fun x => R (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + fieldOfCoord x))
    (hmom : ∀ L', L'.Sublist L → |momS S Y V L' - S.avg (localEval (polL K (F.side m) S.s n L')) V| ≤
        E + M * (1 - S.avg (fun _ _ => (1 : ℝ)) V) ∧ |S.avg (localEval (polL K (F.side m) S.s n L')) V| ≤ P)
    (havg : ∀ L', L'.Sublist L → ∀ k ≤ n, ∀ j ≤ n, |formalAvgT (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel)
      (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (torusYj K W H)
      (localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))) j (S.Bfld V)| ≤ P₀)
    (hcov : ∀ L', L'.Sublist L → ∀ k ≤ n,
      GaussCovDomain (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel)
        (fun Z => localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))
          (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => R (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + Z)) ∧
      |gaussCovT (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel)
        (fun Z => localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))
          (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + Z) (S.Bfld V))
        (fun Z => R (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + Z))| ≤ δ)
    {φ : ℝ} (hφ : ∀ L', L'.Sublist L → Q * |PhiS S (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel)
      (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (torusYj K W H) R n
      (Q⁻¹ • polL K (F.side m) S.s n L') V| ≤ φ) :
    |kapL L (momS S Y V) - (Tform (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W 0).kernel hM) y S.s n L (S.Bfld V) +
        ∫ x, ddL (covMatT (N := N) (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel))
          (tauT (TbT K.params (F.side (m + 1)) (F.side m)))
          (fun x => R (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel) (S.Bfld V) + fieldOfCoord x)) L x
            ∂(multivariateGaussian 0 (covMatT (N := N) (gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel))))| ≤
      100 * (((n : ℝ) + 1) ^ 2 * P + 1) ^ 2 * (E + M ^ 3 * (1 - S.avg (fun _ _ => (1 : ℝ)) V) +
        (φ + S.s ^ (n + 1) * (((n : ℝ) + 1) ^ 2 * P)) +
        (((n : ℝ) + 1) * (Q * δ)) ^ 2 + S.s * (((n : ℝ) + 1) ^ 2 * P) * (((n : ℝ) + 1) * (Q * δ)) +
          S.s * (((n : ℝ) + 1) * (Q * δ))) +
      S.s ^ (n + 1) * (7 * (((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * P) ^ 3)) := by
  set Γ := gammaT K.params (F.side (m + 1)) (F.side m) (W 0).kernel
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W 0).kernel
  set T := TbT K.params (F.side (m + 1)) (F.side m)
  set RR := stepRel_torus K.params (F.side (m + 1)) (F.side m) (W 0).kernel hM
  set B := S.Bfld V
  have hb := F.side_succ hm1
  have hs := YMFlow.Lib.Graphs.s_pos S
  have hΓ : CovPSDT N Γ := YMFlow.Lib.Resolvent.covPSDT_gammaT (N := N) K.params _ _ (W 0).kernel hM
  have ht : TreeZ N Γ J (inTreeT K.b) := ⟨hΓ, fun e he f => YMFlow.Lib.Torus.jmapT_tree K _ he f,
    YMFlow.Lib.Torus.ae_tree_zero K.b Γ hΓ fun e he => YMFlow.Lib.Torus.gammaT_tree K _ he e⟩
  obtain ⟨_, _, h2⟩ := exists_local (K := K) (Cj := Cj) (q := q) hD H hc (ν := 1) zero_le_one n
  have hloc : ∀ (L' : List (Cs (F.side (m + 1)) N)), L'.length ≤ 3 → ∀ k A B', (∀ e, inTreeT K.b e → A e = 0) →
      localEval (PowerSeries.coeff k (dop (Lhat K (F.side m)) L')) A B' =
        fP (PowerSeries.coeff k (dop (Lam T y) L')) A B' := fun L' hL' k A B' hA =>
    (h2 (F.side m) (F.side (m + 1)) hb L' (L'.map fun b => b.1.1).toFinset hL' (fun b hb' =>
      List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb', rfl⟩))).2 W y hy A B' hA k
  -- the functions of the data, zero for the lists which are not used
  set g : List (Cs (F.side (m + 1)) N) → ℕ → Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ :=
    fun L' k A B' => if L'.length ≤ 3 then localEval (PowerSeries.coeff k (dop (Lhat K (F.side m)) L')) A B' else
      fP (PowerSeries.coeff k (dop (Lam T y) L')) A B' with hg
  have hlen : ∀ {L' : List (Cs (F.side (m + 1)) N)}, L'.Sublist L → L'.length ≤ 3 := fun h => h.length_le.trans hL3
  have hgf : ∀ L', L'.Sublist L → ∀ k, g L' k = fun A B' =>
      Q * localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L')) A B' := fun L' hL' k => by
    funext A B'
    simp only [hg, if_pos (hlen hL'), localEval_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  have hg' : ∀ L' k A B', (∀ e, inTreeT K.b e → A e = 0) →
      g L' k A B' = fP (PowerSeries.coeff k (dop (Lam T y) L')) A B' := fun L' k A B' hA => by
    simp only [hg]
    split_ifs with h
    · exact hloc L' h k A B' hA
    · rfl
  have hlin : ∀ (a : ℝ) (f f' : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
      (p : MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ), (∀ A B', (∀ e, inTreeT K.b e → A e = 0) → f A B' = fP p A B') →
      (∀ A B', (∀ e, inTreeT K.b e → A e = 0) → f' A B' = a * f A B') → ∀ j,
      formalAvgT Γ J (torusYj K W H) f' j B = a * formalAvgT Γ J (torusYj K W H) f j B := by
    intro a f f' p hf hf' j
    rw [← eval_avgL ht RR y hy p hf B j, ← eval_avgL ht RR y hy (a • p) (fun A B' hA => by
      rw [hf' A B' hA, hf A B' hA]; simp only [fP, MvPolynomial.smul_eval]) B j, map_smul, MvPolynomial.smul_eval]
  have hD' : PtData (inTreeT K.b) RR y (torusYj K W H) g (fun Z => R (applyJT J B + Z)) n L B P (Q * δ) := by
    refine ⟨ht, hy, hg', hP, fun L' hL' k hk j hj => ?_, fun L' hL' k hk => ?_, fun L' hL' k hk => ?_⟩
    · have h3 := hlin Q⁻¹ (g L' k) (localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))) _ (hg' L' k)
        (fun A B' _ => by rw [hgf L' hL' k]; beta_reduce; rw [← mul_assoc, inv_mul_cancel₀ hQ.ne', one_mul]) j
      have h4 : formalAvgT Γ J (torusYj K W H) (g L' k) j B = Q * formalAvgT Γ J (torusYj K W H)
          (localEval (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K (F.side m)) L'))) j B := by
        rw [h3, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
      rw [h4, abs_mul, abs_of_pos hQ]
      exact (mul_le_mul_of_nonneg_left (havg L' hL' k hk j hj) hQ.le).trans hQP
    · rw [hgf L' hL' k]; exact gaussCovDomain_smul Q (hcov L' hL' k hk).1
    · rw [hgf L' hL' k, gaussCovT_smul, abs_mul, abs_of_pos hQ]
      exact mul_le_mul_of_nonneg_left (hcov L' hL' k hk).2 hQ.le
  have hx := avg_one_mem hχ S V
  refine hD'.main hL hL3 hs.le (s_le_one S) rfl hBD hδ1 (av := fun L' => S.avg (localEval (polL K (F.side m) S.s n L')) V)
    hE hE1 hM1 (by linarith) (by linarith) (fun L' hL' => (hmom L' hL').1) (fun L' hL' => (hmom L' hL').2) fun L' hL' => ?_
  refine le_trans (le_of_eq ?_) (hφ L' hL')
  have e1 : ∀ A B', localEval (polL K (F.side m) S.s n L') A B' = ∑ k ∈ range (n + 1), S.s ^ k * g L' k A B' := by
    intro A B'
    rw [polL, localEval_gsum]
    exact Finset.sum_congr rfl fun k _ => by simp only [hg, if_pos (hlen hL')]
  have e2 : ∀ j, formalAvgT Γ J (torusYj K W H) (localEval (Q⁻¹ • polL K (F.side m) S.s n L')) j B =
      Q⁻¹ * ∑ k ∈ range (n + 1), S.s ^ k * formalAvgT Γ J (torusYj K W H) (g L' k) j B := by
    intro j
    set p : MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ :=
      ∑ k ∈ range (n + 1), S.s ^ k • PowerSeries.coeff k (dop (Lam T y) L')
    have hp : ∀ A B', (∀ e, inTreeT K.b e → A e = 0) → localEval (polL K (F.side m) S.s n L') A B' = fP p A B' := by
      intro A B' hA
      rw [e1]
      simp only [fP, p, map_sum, MvPolynomial.smul_eval]
      exact Finset.sum_congr rfl fun k _ => by rw [hg' L' k A B' hA, fP]
    rw [hlin Q⁻¹ (localEval (polL K (F.side m) S.s n L')) _ p hp (fun A B' _ => localEval_smul _ _ A B'),
      ← eval_avgL ht RR y hy p hp B j, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, MvPolynomial.smul_eval, eval_avgL ht RR y hy _ (hg' L' k) B j]
  rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, PhiS, avg_smul]
  congr 1
  have hBe : S.Bfld V = B := rfl
  simp only [hBe, e2, localEval_smul, gaussCovT_smul, e1]
  have e3 : ∑ j ∈ range (n + 1), S.s ^ j * (Q⁻¹ * ∑ k ∈ range (n + 1), S.s ^ k * formalAvgT Γ J (torusYj K W H) (g L' k) j B) =
      Q⁻¹ * ∑ j ∈ range (n + 1), S.s ^ j * ∑ k ∈ range (n + 1), S.s ^ k * formalAvgT Γ J (torusYj K W H) (g L' k) j B := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  have e4 : ∀ a x z : ℝ, a - x + z = Q * (Q⁻¹ * a - Q⁻¹ * x + Q⁻¹ * z) := fun a x z => by
    have hQ' := hQ.ne'
    field_simp
  exact e4 _ _ _

end YMFlow.M2.Proofs.OnEvent
