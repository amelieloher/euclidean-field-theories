module

public import YMFlow.M2.Proofs.OnEvent.PolyT
public import YMFlow.M2.Proofs.OnEvent.LocalPol
public import YMFlow.M2.Statements.Heat
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# OnEvent: the polynomials `P_j` on the torus and on `ℤ⁴` (09:322-334)

The coefficients of `-log E(e)` are the polynomials of the heat recursion up to a constant (x.heatgauss), and their
derivatives at the field of `Y` are those of `P_j` on `ℤ⁴` at the lifted field up to the error of l.graphs (iv).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.M2 MvPolynomial YMFlow.Lib.Poly YMFlow.Lib.Gaussian

variable {N : ℕ} {Lc : ℕ+}

theorem evalFin_eq_polyK {d : ℕ} (F : CKern (Link (Torus Lc)) N d) (B : Field (Torus Lc) (Lie N)) :
    F.evalFin (Finsupp.equivFunOnFinite.symm B) = eval (coordC B) (polyK F) := by
  classical
  rw [eval_polyK, ← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Link (Torus Lc)) fun _ => LieIdx N).symm.sum_comp,
    Fintype.sum_prod_type, CKern.evalFin]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun c hc => ?_) fun c _ => rfl
  obtain ⟨i, hi⟩ : ∃ i, B (c i) = 0 := by
    by_contra h
    push Not at h
    refine (Finset.mem_sdiff.1 hc).2 (Fintype.mem_piFinset.2 fun i => ?_)
    simpa using h i
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  show inner ℝ (lieBasis N (α i)) (B (c i)) = 0
  rw [hi, inner_zero_right]

/-- Every family of coordinates is the one of a field. -/
theorem coordC_surj (x : Cs Lc N → ℝ) : ∃ B : Field (Torus Lc) (Lie N), coordC B = x := by
  classical
  refine ⟨fun f => ∑ α, x (f, α) • lieBasis N α, funext fun a => ?_⟩
  simp only [coordC, inner_sum, inner_smul_right, (lieBasis N).inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A polynomial with the values of a sum of kernels. -/
theorem eq_polyK_of_eval {p : MvPolynomial (Cs Lc N) ℝ} {S : Finset ℕ} {F : (d : ℕ) → CKern (Link (Torus Lc)) N d}
    {a : ℝ} (h : ∀ B : Field (Torus Lc) (Lie N), eval (coordC B) p =
      a + ∑ d ∈ S, (d.factorial : ℝ)⁻¹ * (F d).evalFin (Finsupp.equivFunOnFinite.symm B)) :
    p = C a + ∑ d ∈ S, C ((d.factorial : ℝ)⁻¹) * polyK (F d) := by
  refine MvPolynomial.funext fun x => ?_
  obtain ⟨B, rfl⟩ := coordC_surj x
  rw [h, map_add, eval_C, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by rw [map_mul, eval_C, evalFin_eq_polyK]

/-- The derivatives of such a polynomial. -/
theorem eval_itC_of_eval {p : MvPolynomial (Cs Lc N) ℝ} {S : Finset ℕ} {F : (d : ℕ) → CKern (Link (Torus Lc)) N d}
    {a : ℝ} (h : ∀ B : Field (Torus Lc) (Lie N), eval (coordC B) p =
      a + ∑ d ∈ S, (d.factorial : ℝ)⁻¹ * (F d).evalFin (Finsupp.equivFunOnFinite.symm B))
    {l : ℕ} (hl : l ≠ 0) (B : Field (Torus Lc) (Lie N)) (es : Fin l → Link (Torus Lc)) (as : Fin l → LieIdx N) :
    eval (coordC B) (itC (wL es as) p) = ∑ d ∈ S,
      if h : l ≤ d then ((d - l).factorial : ℝ)⁻¹ * ∑ cs, rest (F d) B es as h cs else 0 := by
  rw [eq_polyK_of_eval h, itC_add, itC_C _ (by simpa using hl), zero_add, itC_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => eval_itC_polyK (F d) B es as

theorem abs_symC_sub_le {Co Co' : Type} {d : ℕ} {F : CKern Co N d} {F' : CKern Co' N d} {s : Fin d → Co × LieIdx N}
    {s' : Fin d → Co' × LieIdx N} {δ : ℝ} (h : ∀ σ : Equiv.Perm (Fin d), |F (s ∘ σ) - F' (s' ∘ σ)| ≤ δ) :
    |F.symC s - F'.symC s'| ≤ δ := by
  have hd : (0 : ℝ) < d.factorial := by positivity
  rw [CKern.symC, CKern.symC, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hd),
    inv_mul_le_iff₀ hd]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun σ _ => h σ).trans ?_)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem abs_prod_inner_le {Co : Type} {k : ℕ} {B : Co → Lie N} {P : ℝ} (hB : ∀ f, ‖B f‖ ≤ P) (cs : Fin k → Co)
    (γ : Fin k → LieIdx N) : |∏ r, inner ℝ (lieBasis N (γ r)) (B (cs r))| ≤ P ^ k := by
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun r _ =>
    (abs_real_inner_le_norm _ _).trans ?_).trans (le_of_eq (Finset.prod_const P) |>.trans (by simp))
  rw [(lieBasis N).norm_eq_one, one_mul]
  exact hB _

/-- **The comparison of the derivatives in one degree.** -/
theorem abs_deriv_sub_le {o : Pt ℤ} {R : ℕ} (hL : 2 * R + 1 < (Lc : ℕ)) {d l : ℕ} (FT : CKern (Link (Torus Lc)) N d)
    (FZ : CKern (Link ℤ) N d) {δ P : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (hF : ∀ s : Fin d → Link ℤ × LieIdx N, (∀ i, (s i).1 ∈ cubeL o R) →
      |FT (fun i => (projLink Lc (s i).1, (s i).2)) - FZ s| ≤ δ)
    {B : Field (Torus Lc) (Lie N)} (hB : ∀ g, ¬ LinkOfCubeT (proj Lc o) R g → B g = 0) (hBP : ∀ f, ‖B f‖ ≤ P)
    {es : Fin l → Link ℤ} (he : ∀ i, es i ∈ cubeL o R) (as : Fin l → LieIdx N) :
    |(if h : l ≤ d then ((d - l).factorial : ℝ)⁻¹ * ∑ cs, rest FT B (fun i => projLink Lc (es i)) as h cs else 0) -
        FZ.polyDeriv (cubeLift o R B) es (fun i => lieBasis N (as i))| ≤
      ((cubeL o R).card * Fintype.card (LieIdx N) * P) ^ (d - l) * δ := by
  classical
  rw [CKern.polyDeriv]
  by_cases h : l ≤ d
  swap
  · rw [dif_neg h, if_neg h, sub_zero, abs_zero]; positivity
  rw [dif_pos h, if_pos h, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hT : ∀ c : Fin (d - l) → Link (Torus Lc), (∃ i, ¬ LinkOfCubeT (proj Lc o) R (c i)) →
      rest FT B (fun i => projLink Lc (es i)) as h c = 0 := by
    intro c hc
    obtain ⟨i, hi⟩ := hc
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hB _ hi, inner_zero_right]), mul_zero]
  have hZ : ∀ c : Fin (d - l) → Link ℤ, (∃ i, c i ∉ cubeL o R) → rest FZ (cubeLift o R B) es as h c = 0 := by
    intro c hc
    obtain ⟨i, hi⟩ := hc
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cubeLift_notMem B hi, inner_zero_right]), mul_zero]
  have hZ' : ∑' cs, polyDerivTerm FZ (cubeLift o R B) es (fun i => lieBasis N (as i)) cs =
      ∑ cs ∈ Fintype.piFinset fun _ : Fin (d - l) => cubeL o R, rest FZ (cubeLift o R B) es as h cs := by
    rw [← tsum_cube hZ]
    exact tsum_congr fun cs => polyDerivTerm_eq FZ _ es as h cs
  rw [sum_cube hL hT, hZ', ← Finset.sum_sub_distrib]
  have hk : ((d - l).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (d - l).factorial_pos)
  refine (mul_le_of_le_one_left (abs_nonneg _) hk).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have h1 : ∀ cs ∈ Fintype.piFinset fun _ : Fin (d - l) => cubeL o R,
      |rest FT B (fun i => projLink Lc (es i)) as h (fun i => projLink Lc (cs i)) -
        rest FZ (cubeLift o R B) es as h cs| ≤ (Fintype.card (LieIdx N) : ℝ) ^ (d - l) * (δ * P ^ (d - l)) := by
    intro cs hcs
    have hc := Fintype.mem_piFinset.1 hcs
    rw [rest, rest, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ * P ^ (d - l)) fun γ _ => ?_).trans
      (le_of_eq (by simp [Finset.card_univ])))
    have e1 : ∏ r, inner ℝ (lieBasis N (γ r)) (cubeLift o R B (cs r)) =
        ∏ r, inner ℝ (lieBasis N (γ r)) (B (projLink Lc (cs r))) :=
      Finset.prod_congr rfl fun r _ => by rw [cubeLift_mem B (hc r)]
    rw [e1, ← sub_mul, abs_mul]
    refine mul_le_mul (abs_symC_sub_le fun σ => ?_) (abs_prod_inner_le hBP (fun r => projLink Lc (cs r)) γ)
      (abs_nonneg _) hδ
    have e2 : ((glue (wL (fun i => projLink Lc (es i)) as) (by simp; omega) fun r => (projLink Lc (cs r), γ r)) ∘ σ) =
        fun i => (projLink Lc (((glue (d := d) (wL es as) (by simp; omega) fun r => (cs r, γ r)) ∘ σ) i).1,
          (((glue (d := d) (wL es as) (by simp; omega) fun r => (cs r, γ r)) ∘ σ) i).2) := by
      funext i
      simp only [Function.comp_apply, glue, List.length_ofFn]
      split_ifs <;> simp
    rw [e2]
    refine hF _ fun i => ?_
    simp only [Function.comp_apply, glue, List.length_ofFn]
    split_ifs
    · simpa using he _
    · exact hc _
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [mul_pow, mul_pow]
  ring

variable {Lf : ℕ+} {ε c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem gaussExpT_congr_tree {b : ℕ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (h0 : ∀ e, inTreeT b e → Γ e e = 0) {f g : Field (Torus Lf) (Lie N) → ℝ}
    (h : ∀ Z, (∀ e, inTreeT b e → Z e = 0) → f Z = g Z) : gaussExpT (N := N) Γ f = gaussExpT (N := N) Γ g :=
  MeasureTheory.integral_congr_ae ((YMFlow.Lib.Torus.ae_tree_zero b Γ hΓ h0).mono fun _ hx => h _ hx)

/-- The coefficients of `-log E(e)` are the cumulant sums of the paper. -/
theorem eval_Pser_torus {K : Construction N ε} {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N}
    (hM : (stepMatT K.params Lc Lf (W 0).kernel).PosDef) {T : Link (Torus Lc) → Link (Torus Lf) → ℝ}
    {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}
    (R : StepRel (gammaT K.params Lc Lf (W 0).kernel) (jmapT K.params Lc Lf (W 0).kernel) T K')
    {y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ} (hy : IsY K W H y) (B : Field (Torus Lc) (Lie N)) (j : ℕ) :
    eval (coordC B) (PowerSeries.coeff j (fdT R y).Pser) = torusCumSum K W H Lf j B := by
  have hΓ := YMFlow.Lib.Resolvent.covPSDT_gammaT (N := N) K.params Lc Lf (W 0).kernel hM
  have hJ : ∀ e, inTreeT K.b e → applyJT (jmapT K.params Lc Lf (W 0).kernel) B e = 0 := fun e he =>
    Finset.sum_eq_zero fun f _ => by rw [YMFlow.Lib.Torus.jmapT_tree K _ he, zero_smul]
  have hk : ∀ (k : ℕ), 1 ≤ k → ∀ Z : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → Z e = 0) →
      fP (y k) (applyJT (jmapT K.params Lc Lf (W 0).kernel) B + Z) B =
        torusYj K W H k (torusJB K (W 0) Lf B + Z) B := by
    intro k hk Z hZ
    refine hy k hk _ B ?_
    intro e he
    rw [Pi.add_apply, hJ e he, hZ e he, add_zero]
  rw [eval_Pser hΓ R y B j, torusCumSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  unfold sumCompositions
  refine Finset.sum_congr rfl fun js _ => ?_
  by_cases hj : (∀ i, 1 ≤ (js i : ℕ)) ∧ ∑ i, (js i : ℕ) = j
  swap
  · rw [if_neg hj, if_neg hj]
  rw [if_pos hj, if_pos hj]
  unfold jointCum
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun S _ => ?_
  refine gaussExpT_congr_tree (b := K.b) hΓ (fun e he => YMFlow.Lib.Torus.gammaT_tree K _ he e) ?_
  intro Z hZ
  refine Finset.prod_congr rfl ?_
  intro i _
  exact hk _ (hj.1 i) Z hZ

theorem tupleDiam_cube_le {o : Pt ℤ} {R l : ℕ} {es : Fin l → Link ℤ} (h : ∀ i, es i ∈ cubeL o R) :
    tupleDiam es ≤ 2 * R := by
  refine Finset.sup_le fun st _ => ?_
  unfold ldist pdist
  refine Finset.sup_le fun α _ => ?_
  have a1 := abs_le.1 ((mem_cubeL.1 (h st.1)).1 α)
  have a2 := abs_le.1 ((mem_cubeL.1 (h st.2)).1 α)
  show Int.natAbs (((es st.1).1 - (es st.2).1) α) ≤ 2 * R
  rw [Pi.sub_apply]
  omega

/-- **The derivatives of `P_j`**, torus against `ℤ⁴`. -/
theorem pj_sub_le {K : Construction N ε} {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {E : ℝ}
    (hPT : ∀ (j : ℕ) (B : Field (Torus Lc) (Lie N)), PT K H q (W 0).kernel (actionForms W) Lc Lf j
      (Finsupp.equivFunOnFinite.symm B) = torusPj K W H Lf j B)
    (hG : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
      ∀ s : Fin l → Link ℤ × LieIdx N, 2 * tupleDiam (fun i => (s i).1) ≤ (Lc : ℕ) →
        |GprimeT K H q (W 0).kernel (actionForms W) Lc Lf h l (fun i => (projLink Lc (s i).1, (s i).2)) -
          Form.coordZ (GprimeZ K H q (W 0).kernel (actionForms W) h l) s| ≤ E)
    (hM : (stepMatT K.params Lc Lf (W 0).kernel).PosDef) {T : Link (Torus Lc) → Link (Torus Lf) → ℝ}
    {K' : Link (Torus Lc) → Link (Torus Lc) → ℝ}
    (RR : StepRel (gammaT K.params Lc Lf (W 0).kernel) (jmapT K.params Lc Lf (W 0).kernel) T K')
    {y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ} (hy : IsY K W H y) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    {o : Pt ℤ} {R : ℕ} (hL : 4 * R + 1 < (Lc : ℕ)) (hE : 0 ≤ E)
    {B : Field (Torus Lc) (Lie N)} (hB : ∀ g, ¬ LinkOfCubeT (proj Lc o) R g → B g = 0) {P : ℝ} (hP : 0 ≤ P)
    (hBP : ∀ f, ‖B f‖ ≤ P) {l : ℕ} (hl : l ≠ 0) {es : Fin l → Link ℤ} (he : ∀ i, es i ∈ cubeL o R)
    (as : Fin l → LieIdx N) :
    |eval (coordC B) (itC (wL (fun i => projLink Lc (es i)) as) (PowerSeries.coeff j (fdT RR y).Pser)) -
        PjDerivZ K H q (W 0).kernel (actionForms W) j (cubeLift o R B) es (fun i => lieBasis N (as i))| ≤
      (n + 2) * ((1 + (cubeL o R).card * Fintype.card (LieIdx N) * P) ^ (n + 2) * E) := by
  classical
  set S := (Finset.Icc 1 (j + 2)).filter fun d => (j + 2 - d) % 2 = 0
  have h1 : ∀ B' : Field (Torus Lc) (Lie N), eval (coordC B') (PowerSeries.coeff j (fdT RR y).Pser) =
      torusCumSum K W H Lf j (0 : Field (Torus Lc) (Lie N)) + ∑ d ∈ S, (d.factorial : ℝ)⁻¹ *
        (heatOut (gammaTor K (W 0).kernel Lc Lf) (jTor K (W 0).kernel Lc Lf) (seedT K H q (actionForms W) Lc Lf)
          j d).evalFin (Finsupp.equivFunOnFinite.symm B') := by
    intro B'
    have h2 := hPT j B'
    rw [PT, if_neg (by omega), torusPj, if_neg (by omega), heatP] at h2
    rw [eval_Pser_torus hM RR hy B' j, h2]
    ring
  rw [eval_itC_of_eval h1 hl, PjDerivZ, ← Finset.sum_sub_distrib]
  have hQ : 0 ≤ ((cubeL o R).card : ℝ) * Fintype.card (LieIdx N) * P := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul S _
    ((1 + (cubeL o R).card * Fintype.card (LieIdx N) * P) ^ (n + 2) * E) fun d hd => ?_).trans ?_)
  · obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
    have hd3 := Finset.mem_Icc.1 hd1
    refine (abs_deriv_sub_le (by omega) _ _ hP hE (fun s hs => ?_) hB hBP he as).trans
      (mul_le_mul_of_nonneg_right ?_ hE)
    · have hw : d + 2 * ((j + 2 - d) / 2) - 2 = j := by omega
      have h3 := hG ((j + 2 - d) / 2) d hd3.1 (by omega) (by omega) s
        ((Nat.mul_le_mul_left 2 (tupleDiam_cube_le hs)).trans (by omega))
      rw [GprimeZ, YMFlow.Lib.Misc.coordZ_toForm, GprimeT, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), hw] at h3
      exact h3
    · refine (pow_le_pow_left₀ hQ (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : S.card ≤ j + 2 := (Finset.card_filter_le _ _).trans (by simp)
    calc (S.card : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast h4
      _ ≤ n + 2 := by push_cast; exact_mod_cast (by omega : j + 2 ≤ n + 2)

end YMFlow.M2.Proofs.OnEvent
