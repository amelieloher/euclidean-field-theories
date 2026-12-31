module

public import YMFlow.M2.Proofs.FormalZ.WFin4
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Ward.Ward01

/-!
# x.formalz, helper: `FormalZ.PartWick`

Both sides of the identity of `WFin4` converge when the finite set of fine links exhausts them: the left side by
dominated convergence with the majorant of the formal average (finite anchored norm against the polynomial growth of
`B`), the right side by the guard `GaussPolyAbsConv`; the terms with a link of the tree vanish (`J = 0`, `Γ = 0` there).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Matrix Topology
open Function MeasureTheory ProbabilityTheory Filter

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- A term with a link where the mean and the variance vanish is zero. -/
theorem gaussTerm_tree (Γ : Kern) (μ : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ)
    (hS : (covMatGen (N := N) (scalarCov Γ) es).PosSemidef) (i : Fin l) (hμ : μ (es i) = 0)
    (hΓ : Γ (es i) (es i) = 0) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    gaussTerm Γ μ es F = 0 := by
  obtain ⟨A, hA⟩ := Lib.Gaussian.exists_factor hS
  have hr := Lib.Gaussian.realize 0 A _ hA
  have hrow : ∀ a q, A (i, a) q = 0 := by
    intro a q
    have h1 : ∑ q, A (i, a) q * A (i, a) q = 0 := by
      have := congrFun (congrFun hA (i, a)) (i, a)
      simpa [Matrix.mul_apply, covMatGen, scalarCov, hΓ] using this
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_self_nonneg _).1 h1 q
      (Finset.mem_univ q))
  change ∫ x, _ ∂(multivariateGaussian 0 (covMatGen (scalarCov Γ) es)) = 0
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin l × LieIdx N) => 0 + matCLM A z :=
    (continuous_const.add (matCLM A).continuous).measurable
  rw [← hr, integral_map hm.aemeasurable
    (continuous_gaussIntegrand (fun i => μ (es i)) (lieBasis N) F).aestronglyMeasurable]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  refine F.map_coord_zero i ?_
  simp [hμ, matCLM_apply, Matrix.mulVec, dotProduct, hrow]

/-- The norm `‖·‖°_ν` of the kernels of an M1 polynomial is finite with the M1 norm. -/
theorem toZ_wnorm_ne_top {d : ℕ} (P : Poly N d) {ν : ℝ} (hP : P.wnorm ν ≠ ⊤) : ZPoly.wnorm ν P.toZ ≠ ⊤ := by
  unfold ZPoly.wnorm
  rw [tsum_eq_sum (s := Finset.range (d + 1))]
  · refine ENNReal.sum_ne_top.2 fun l hl => ?_
    have h1 : ∑' es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) *
        (‖P.coef l es‖₊ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top hP
      (Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
        ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)) (fun _ _ => zero_le) hl)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := (Fintype.card (Fin l → LieIdx N) : ℝ≥0∞))
      (ENNReal.natCast_ne_top _) h1) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun es => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ((Lib.Majorant.toForm_le_sum _ es).trans ?_) _
    refine (Finset.sum_le_card_nsmul _ _ (‖P.coef l es‖₊ : ℝ≥0∞) fun α _ => ?_).trans (le_of_eq (by simp))
    have h := (P.coef l es).le_opNorm (fun i => lieBasis N (α i))
    simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
    change ‖P.coef l es fun i => lieBasis N (α i)‖ₑ ≤ ‖P.coef l es‖ₑ
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  · intro l hl
    rw [Finset.mem_range, not_lt] at hl
    refine ENNReal.tsum_eq_zero.2 fun es => ?_
    have h := Lib.Majorant.toForm_le_sum (P.toZ l) es
    simp only [Lib.OneStep.toZ_degLE P l (by omega), Pi.zero_apply, enorm_zero, Finset.sum_const_zero] at h ⊢
    rw [le_antisymm h zero_le, mul_zero]

/-- The monomials of a field of polynomial growth against the weight. -/
theorem monomial_le {b : ℕ} (hb : b ≠ 0) {B : Field ℤ (Lie N)} {CB : ℝ} {q : ℕ} (hCB : 0 ≤ CB)
    (hB : ∀ e, ‖B e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) {ν : ℝ} (hν : 0 < ν) (D : ℕ) :
    ∃ A : ℝ, ∀ s : Fin D → Link ℤ × LieIdx N, ‖∏ i, inner ℝ (lieBasis N (s i).2) (B (s i).1)‖ₑ ≤
      ENNReal.ofReal A * Lib.Majorant.wt (posZ b ∘ Sum.inr) ν 0 s := by
  refine ⟨(1 + CB) ^ D * ((q * D).factorial / ν ^ (q * D) * Real.exp ν), fun s => ?_⟩
  unfold Lib.Majorant.wt
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  set r : ℕ := max 0 (Lib.Majorant.rad (posZ b ∘ Sum.inr) s) with hr
  have h1 : ∀ i, ‖(inner ℝ (lieBasis N (s i).2) (B (s i).1) : ℝ)‖ ≤ 1 + CB * (1 + (r : ℝ)) ^ q := by
    intro i
    have hp : pdist (s i).1.1 0 ≤ r :=
      ((Lib.Majorant.pdist_coarseZ_ge hb (s i).1.1).trans (Lib.Majorant.le_rad (posZ b ∘ Sum.inr) s i)).trans (le_max_right _ _)
    have h2 : ‖(inner ℝ (lieBasis N (s i).2) (B (s i).1) : ℝ)‖ ≤ ‖B (s i).1‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [OrthonormalBasis.norm_eq_one, one_mul]
    have h3 : CB * (1 + (pdist (s i).1.1 0 : ℝ)) ^ q ≤ CB * (1 + (r : ℝ)) ^ q := by gcongr
    linarith [hB (s i).1]
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => h1 i).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact poly_rad_le hCB hν q D (Nat.cast_nonneg _)

/-- The value at a field of polynomial growth is continuous under domination in an anchored norm. -/
theorem tendsto_eval {b : ℕ} (hb : b ≠ 0) {B : Field ℤ (Lie N)} (hB : GrowsPoly B) {ν : ℝ} (hν : 0 < ν)
    (G : ℕ → ZPoly N) (G' : ZPoly N) {d : ℕ} (hG : ∀ m, (G m).DegLE d) (hG' : G'.DegLE d)
    (E : (d : ℕ) → Lib.Majorant.EK (Link ℤ) N d) (hE : Lib.Majorant.FN (posZ b ∘ Sum.inr) ν E ≠ ⊤) (hGE : ∀ m D s, ‖G m D s‖ₑ ≤ E D s)
    (hlim : ∀ D s, Tendsto (fun m => G m D s) atTop (𝓝 (G' D s))) :
    Tendsto (fun m => ZPoly.eval (G m) B) atTop (𝓝 (ZPoly.eval G' B)) := by
  obtain ⟨CB, q, hCBq⟩ := hB
  have hCB : ∀ e, ‖B e‖ ≤ max CB 0 * (1 + (pdist e.1 0 : ℝ)) ^ q := fun e =>
    (hCBq e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Lib.OneStep.eval_eq_sum G' hG' B]
  simp only [fun m => Lib.OneStep.eval_eq_sum (G m) (hG m) B]
  refine tendsto_finsetSum _ fun D _ => ?_
  obtain ⟨A, hA⟩ := monomial_le (N := N) hb (le_max_right CB 0) hCB hν D
  refine tendsto_tsum_of_maj _ _ (fun s => E D s * (ENNReal.ofReal A * Lib.Majorant.wt (posZ b ∘ Sum.inr) ν 0 s)) ?_
    (fun s => (hlim D s).mul_const _) (fun m s => Lib.Majorant.enorm_mul_le_of (hGE m D s) (hA s))
  have h1 : ∑' s, E D s * (ENNReal.ofReal A * Lib.Majorant.wt (posZ b ∘ Sum.inr) ν 0 s) =
      ENNReal.ofReal A * Lib.Majorant.AN (posZ b ∘ Sum.inr) ν 0 (E D) := by
    unfold Lib.Majorant.AN
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun s => by ring
  rw [h1]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.ne_top_of_tsum_ne_top hE D)

open Classical in
/-- The truncated sums of the terms converge to the sum over all links. -/
theorem tendsto_terms {b d : ℕ} (Γ : Kern) (htree : ∀ e e', inTree b e ∨ inTree b e' → Γ e e' = 0)
    (μ : Field ℤ (Lie N)) (hμ : ∀ e, inTree b e → μ e = 0) (P : Poly N d)
    (habs : GaussPolyAbsConv P μ (scalarCov Γ)) (S : ℕ → Finset (FineZ b)) (hS : Tendsto S atTop atTop) :
    Tendsto (fun m => ∑ D ∈ Finset.range (d + 1), ∑' es : Fin D → Link ℤ,
      if InS (S m) es then gaussTerm Γ μ es (P.coef D es) else 0) atTop (𝓝 (gaussPolyExp P μ Γ)) := by
  unfold gaussPolyExp
  refine tendsto_finsetSum _ fun D hD => ?_
  obtain ⟨hA1, hA2⟩ := habs D hD
  have hT : ∀ es : Fin D → Link ℤ, ‖gaussTerm Γ μ es (P.coef D es)‖ₑ ≤ ENNReal.ofReal
      (∫ x, |P.coef D es (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)|
        ∂(multivariateGaussian 0 (covMatGen (scalarCov Γ) es))) := by
    intro es
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
  refine tendsto_tsum_of_maj _ _ _ hA2.tsum_ofReal_ne_top (fun es => ?_) (fun m es => ?_)
  · by_cases hfine : ∀ i, ¬ inTree b (es i)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hS.eventually_ge_atTop (Finset.univ.image fun i => (⟨es i, hfine i⟩ : FineZ b))] with m hm
      exact (if_pos fun i => ⟨⟨es i, hfine i⟩, hm (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩).symm
    · push Not at hfine
      obtain ⟨i, hi⟩ := hfine
      have h0 : gaussTerm Γ μ es (P.coef D es) = 0 :=
        gaussTerm_tree Γ μ es (hA1 es).1 i (hμ _ hi) (htree _ _ (Or.inl hi)) _
      simp [h0]
  · split_ifs
    · exact hT es
    · simp

theorem tendsto_trunc {Fi Co : Type} (S : ℕ → Finset Fi) (hS : Tendsto S atTop atTop) (F : MFam Fi Co N)
    (hF : ∀ d (s : Fin d → MSlot Fi Co N), (∃ i, ¬ (s i).1.isLeft = true) → F d s = 0) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) : Tendsto (fun m => trunc (S m) F d s) atTop (𝓝 (F d s)) := by
  classical
  by_cases h : ∀ i, (s i).1.isLeft = true
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS.eventually_ge_atTop (Finset.univ.image fun i => (s i).1.getLeft (h i))] with m hm
    refine (if_pos fun i => ?_).symm
    exact ⟨⟨(s i).1.getLeft (h i), hm (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, by simp⟩
  · push Not at h
    have h0 := hF d s (by simpa using h)
    have h1 : ∀ m, trunc (S m) F d s = 0 := fun m => by simp [trunc, h0]
    simp only [h1, h0]
    exact tendsto_const_nhds

theorem partWick {ε : ℝ} (K : Construction N ε) (hKm : KmAll.Stmt N ε K)
    (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) : FormalZ.PartWick K := by
  intro c₁ Cj n W H m' d P ν hν hP B hB
  have hb : K.b ≠ 0 := K.b_pos.ne'
  obtain ⟨c, C, hc, hC, hall⟩ := wick_facts K hKm hFl
  obtain ⟨hΓ, hJ, hcoer⟩ := hall m'
  set Kq := Kseq K.params m'
  have hgam : covMulti K.params m' 1 = Kq.gamma K.params := covMulti_one _ _
  have hjm : Jmulti K.params m' 1 = Kq.jmap K.params := Jmulti_one _ _
  obtain ⟨CB, q, hCBq⟩ := id hB
  have hCB : ∀ e, ‖B e‖ ≤ max CB 0 * (1 + (pdist e.1 0 : ℝ)) ^ q := fun e =>
    (hCBq e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨Cμ, hCμ, hjb⟩ := jb_bound (b := K.params.b) hb hc hC hJ (le_max_right CB 0) hCB
  set μ := (Kq.jmap K.params).act B with hμdef
  have hG : ∀ {ι : Type} [Fintype ι] (φ : ι → Link ℤ),
      (Matrix.of fun i j => Kq.gamma K.params (φ i) (φ j)).PosSemidef := fun φ =>
    gram_psd _ hc.le (Lib.Misc.gamma_symm K.params Kq) (gamma_tree K.params Kq) hcoer φ
  have habs : GaussPolyAbsConv P μ (scalarCov (Kq.gamma K.params)) := by
    refine absConv _ (fun l es => ?_) hC (fun e => ?_) μ hCμ (fun e => (norm_act_le (hjb e).1).trans (hjb e).2)
      P hν hP
    · exact covK_psd (N := N) (Kq.gamma K.params) es (hG es)
    · refine (le_abs_self _).trans ((hΓ e e).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)))
      have : 0 ≤ c * (ldist e e : ℝ) := by positivity
      linarith
  rw [hgam, hjm]
  refine ⟨habs, ?_⟩
  unfold Jexp
  rw [hgam, hjm]
  -- the exhaustion
  obtain ⟨S, hS⟩ := exists_seq_tendsto (atTop : Filter (Finset (FineZ K.b)))
  set F := P.toZ.toFine K.b
  have hFd : F.DegLE d := toFine_MdegLE K.b (Lib.OneStep.toZ_degLE P)
  have hd := dom_K K Kq hc hC hΓ hJ
  set Φ : Lib.Majorant.EF (FineZ K.b) (Link ℤ) N := fun d s => ‖F d s‖ₑ
  have hΦ : Φ.DegLE d := Lib.Majorant.toFine_degLE K.b (Lib.OneStep.toZ_degLE P)
  have hPZ := toZ_wnorm_ne_top P hP
  have hF0 : Lib.Majorant.FN (posZ K.b) 0 Φ ≠ ⊤ := Lib.Majorant.input_FN K.b hν.le _ (Lib.OneStep.toZ_degLE P) hPZ
  -- the left side
  set ν' := min ν (c / 2)
  have hν' : 0 < ν' := lt_min hν (half_pos hc)
  have hM : (1 : ℝ≥0∞) + Lib.Majorant.mGc c C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, Lib.Majorant.mGc_ne_top c C⟩
  obtain ⟨Cst, hCst, hmain⟩ := FN_eavg_le (N := N) (posZ K.b) hν'.le (g := ENNReal.ofReal C) (YB := 0)
    ENNReal.ofReal_ne_top (Lib.Majorant.mGc_ne_top c C) le_self_add hM le_self_add hM ENNReal.zero_ne_top 0 d
  set E := eavg (Lib.Majorant.Gm K.b c C) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C) (fun _ => 0) 0 Φ with hEdef
  have hE : Lib.Majorant.FN (posZ K.b ∘ Sum.inr) ν' E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCst ?_) (hmain _ _ _ _ _ (Lib.Majorant.Gm_le hc.le hC)
      (Lib.Majorant.rowG hc hC (min_le_right _ _)) (Lib.Majorant.rowS hb hc hC (min_le_right _ _)) (Lib.Majorant.rowSJ hb hc hC (min_le_right _ _))
      (fun i hi => absurd hi (by omega)) hΦ)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)) (ne_top_of_le_ne_top hPZ
        (Lib.Majorant.wnorm_mono (min_le_left _ _) _))) (Lib.Majorant.FN_toFine_le K.b _ d (Lib.OneStep.toZ_degLE P))
  have hGE : ∀ Q : MFam (FineZ K.b) (Link ℤ) N, (∀ d s, ‖Q d s‖ₑ ≤ Φ d s) →
      ∀ D s, ‖MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) Q D s‖ₑ ≤ E D s := by
    intro Q hQ
    have h := avg_le (gammaZ K Kq) _ hd.hG (jZ K Kq) _ hd.hS _ hd.hSJ (fun _ => 0) (fun _ => 0)
      (fun i D s => by simp) 0 Q Φ hQ
    simpa only [formalAvgZ_zero] using h
  have htr : ∀ D s, Tendsto (fun m => trunc (S m) F D s) atTop (𝓝 (F D s)) :=
    tendsto_trunc S hS F fun D s ⟨i, hi⟩ => dif_neg fun h => hi (h i)
  have hgdeg : ∀ Q : MFam (FineZ K.b) (Link ℤ) N, Q.DegLE d →
      ZPoly.DegLE (MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) Q) d := fun Q hQ D hD =>
    Lib.Ward.gaussAvg_zero_of _ _ Q (fun D => d < D) (fun D h => by omega) hQ D hD
  have hL := tendsto_eval hb hB hν' (fun m => MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) (trunc (S m) F))
    (MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) F) (fun m => hgdeg _ (trunc_degLE _ hFd)) (hgdeg _ hFd) E hE
    (fun m => hGE _ (trunc_le (S m) F)) (fun D s =>
      tendsto_substJ (fun _ => jZ K Kq) (jZ K Kq) (fun _ _ => tendsto_const_nhds) (Lib.Majorant.SJm K.b c C)
        (fun _ => hd.hSJ) hd.hsJ hd.hsJ' (fun m => MFam.heat (gammaZ K Kq) 1 (trunc (S m) F) D)
        (MFam.heat (gammaZ K Kq) 1 F D) (Lib.Majorant.eheat (Lib.Majorant.Gm K.b c C) Φ D)
        (fun m => Lib.Majorant.heat_le _ _ hd.hG (by simp) _ Φ (trunc_le (S m) F) D)
        (Lib.Majorant.TS_eheat_ne_top (posZ K.b) _ hd.hg hd.hg' hΦ hF0 D)
        (fun s => tendsto_heat (posZ K.b) (fun _ => gammaZ K Kq) (gammaZ K Kq) _ (fun _ => hd.hG) hd.hG hd.hg
          hd.hg' (fun _ _ => tendsto_const_nhds) _ F Φ (fun m => trunc_le (S m) F) (fun _ _ => le_rfl) hΦ hF0
          htr 1 D s) s)
  have hR := tendsto_terms (b := K.params.b) (Kq.gamma K.params) (gamma_tree K.params Kq) μ
    (fun e he => by simp [hμdef, Kern.act, jmap_tree K.params Kq e _ he]) P habs S hS
  have e0 : avgLevel K H n W m' P.toZ 0 = MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) F := formalAvgZ_zero _ _ _ _
  rw [e0]
  refine tendsto_nhds_unique hL (hR.congr fun m => ?_)
  exact (trunc_eval K Kq (S m) P B (fun e => (hjb e).1) hG fun D hD es => ((habs D hD).1 es).2).symm

end YMFlow.M2.Proofs.FormalZ
