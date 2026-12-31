module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeCut
public import Phi44.Proofs.Foundations.GPPS.Limit.BondTests
public import Phi44.Statements.Foundations.P1.Gibbs

/-! # The GPPS comparison for a free state with weakened local bonds -/

open Filter MeasureTheory
open scoped ENNReal Topology Classical

namespace Phi44.Proofs.GPPSLimit

/-- The factor for weakening a finite set of ordinary lattice bonds. -/
@[expose] public noncomputable def weakeningLog (E : Finset (Site × Fin 4))
    (w : Site × Fin 4 → ℝ) (φ : Field) : ℝ :=
  -(∑ e ∈ E, w e * φ e.1 * φ (e.1 + unitVec e.2))

private noncomputable def weakenedBonds (E : Finset (Site × Fin 4))
    (w : Site × Fin 4 → ℝ) (x : Site) (k : Fin 4) : ℝ :=
  if (x, k) ∈ E then 1 - w (x, k) else 1

private theorem bond_log_eq_weakeningLog (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ)
    (U : Finset Site) (hU : ∀ e ∈ E, e.1 ∈ U) (φ : Field) :
    bondLogTilt U (fun _ _ => 1) (weakenedBonds E w) φ = weakeningLog E w φ := by
  classical
  unfold bondLogTilt weakeningLog
  let f (e : Site × Fin 4) := (weakenedBonds E w e.1 e.2 - 1) * φ e.1 * φ (e.1 + unitVec e.2)
  change (∑ x ∈ U, ∑ k : Fin 4, f (x, k)) = _
  rw [← Finset.sum_product]
  have hsub : E ⊆ U.product Finset.univ := fun e he =>
    Finset.mem_product.mpr ⟨hU e he, Finset.mem_univ _⟩
  have hh : (∑ e ∈ E, f e) = ∑ e ∈ U.product Finset.univ, f e := by
    refine Finset.sum_subset hsub fun e _ he => ?_
    simp [f, weakenedBonds, he]
  change (∑ e ∈ U.product Finset.univ, f e) = _
  rw [← hh]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  simp [f, weakenedBonds, he]

public theorem free_monomial_weakening_limit (hm : GibbsMoments.Stmt)
    (hfree : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {n : ℕ} (xs : Fin n → Site) (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) :
    let T (φ : Field) := (∏ i, φ (xs i)) * Real.exp (weakeningLog E w φ)
    Integrable T (freeState g lam) ∧ (∀ᶠ r in atTop, Integrable T (boxGibbs g lam r)) ∧
    Tendsto (fun r => ∫ φ, T φ ∂boxGibbs g lam r) atTop (𝓝 (∫ φ, T φ ∂freeState g lam)) := by
  classical
  intro T
  let V := (Finset.univ.image xs) ∪
    (E.image Prod.fst ∪ E.image (fun e => e.1 + unitVec e.2))
  let p (i : Fin n) : V := ⟨xs i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let u (e : E) : V := ⟨e.val.1, Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ e.property))⟩
  let v (e : E) : V := ⟨e.val.1 + unitVec e.val.2, Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ e.property))⟩
  let A (x : V) := ((Finset.univ : Finset (Fin n)).filter fun i => p i = x).card
  have hA (z : V → ℝ) : ∏ x, z x ^ A x = ∏ i, z (p i) := by
    simp only [A, ← Finset.prod_const]
    exact Finset.prod_fiberwise' Finset.univ p z
  have he (φ : Field) :
      bondRemovalTest (V := V) (Finset.univ : Finset E) u v (fun e => w e.val) A (restrictTo V φ) = T φ := by
    rw [bondRemovalTest, hA]
    have hsum : (∑ e : E, w e.val * φ e.val.1 * φ (e.val.1 + unitVec e.val.2)) =
        ∑ e ∈ E, w e * φ e.1 * φ (e.1 + unitVec e.2) := by
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach E (fun e => w e * φ e.1 * φ (e.1 + unitVec e.2))
    change (∏ i, φ (xs i)) * Real.exp (-(∑ e : E, w e.val * φ e.val.1 * φ (e.val.1 + unitVec e.val.2))) = _
    rw [hsum]
    rfl
  have hf := (hfree g hg lam).2
  let : IsProbabilityMeasure (freeState g lam) := hf.1
  simpa only [he] using
    (free_bond_removal_test_limit hm hg lam hf.2 (Finset.univ : Finset E) u v (fun e => w e.val) A)

/-- GPPS Proposition 2.10's boundary comparison, passed to the infinite
free state. The reweighted mean of a local monomial lies between the
free mean in an unperturbed inner box and the infinite free mean. -/
public theorem free_weakening_sandwich (hm : GibbsMoments.Stmt) (hGG : GriffithsGinibre.Stmt)
    (hfree : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    {r : ℕ} {n : ℕ} (xs : Fin n → Site) (hxs : ∀ i, xs i ∈ box r)
    (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (hw : ∀ e ∈ E, w e ∈ Set.Icc (0 : ℝ) 1)
    (hfar : ∀ e ∈ E, e.1 ∉ box r) :
    let Q := (freeState g lam).tilted (weakeningLog E w)
    (∫ φ, ∏ i, φ (xs i) ∂boxGibbs g lam r) ≤ (∫ φ, ∏ i, φ (xs i) ∂Q) ∧
      (∫ φ, ∏ i, φ (xs i) ∂Q) ≤ ∫ φ, ∏ i, φ (xs i) ∂freeState g lam := by
  classical
  intro Q
  let L := weakeningLog E w
  let b₀ (x : Site) (k : Fin 4) : ℝ := 1
  let b₁ := weakenedBonds E w
  let M (φ : Field) := ∏ i, φ (xs i)
  let N (k : ℕ) := dataSpecification g (freeBondData lam b₁) (box k) 0
  have h0 (k : ℕ) : dataSpecification g (freeBondData lam b₀) (box k) 0 = boxGibbs g lam k :=
    dataSpecification_uniform _ _ _ _ _
  have hb₀ (x : Site) (k : Fin 4) : b₀ x k ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb₁ (x : Site) (k : Fin 4) : b₁ x k ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [b₁, weakenedBonds]
    by_cases h : (x, k) ∈ E
    · rw [ite_eq_left h]
      exact ⟨sub_nonneg.mpr (hw _ h).2, sub_le_self _ (hw _ h).1⟩
    · rw [ite_eq_right h]
      exact ⟨zero_le_one, le_rfl⟩
  have hweak (x : Site) (k : Fin 4) : b₁ x k ≤ b₀ x k := (hb₁ x k).2
  have hinterior (x : Site) (hx : x ∈ box r) (k : Fin 4) (_ : x + unitVec k ∈ box r) :
      b₀ x k = b₁ x k := by
    change 1 = if (x, k) ∈ E then _ else _
    exact (ite_eq_right (fun he => hfar _ he hx)).symm
  have hweaklim := free_monomial_weakening_limit hm hfree hg lam xs E w
  have hnorm := free_monomial_weakening_limit hm hfree hg lam (fun i : Fin 0 => i.elim0) E w
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hnorm
  have hprob (k : ℕ) : IsProbabilityMeasure (boxGibbs g lam k) := by
    change IsProbabilityMeasure (specification g lam 0 (box k) 0)
    obtain ⟨_, hbox, _, _, _⟩ := hm g hg {(lam, (0 : ℝ))} isCompact_singleton
    rw [← dataSpecification_uniform]
    exact (hbox _ ⟨fun _ => Set.mem_singleton _, hb₀⟩ _ ∅ (Finset.empty_subset _) 0 0
      (fun _ _ => by simp)).1
  have hU : ∀ᶠ k in atTop, ∀ e ∈ E, e.1 ∈ box k :=
    (eventually_all_finset E).mpr fun e _ => eventually_mem_box e.1
  have hformula : ∀ᶠ k in atTop, (∫ φ, M φ ∂N k) =
      (∫ φ, M φ * Real.exp (L φ) ∂boxGibbs g lam k) /
        (∫ φ, Real.exp (L φ) ∂boxGibbs g lam k) := by
    filter_upwards [hU, hnorm.2.1] with k hk hi
    let : IsProbabilityMeasure (boxGibbs g lam k) := hprob k
    have hlog : bondLogTilt (box k) b₀ b₁ = L := funext (bond_log_eq_weakeningLog E w (box k) hk)
    have htilt : N k = (boxGibbs g lam k).tilted L := by
      apply Eq.trans (free_bond_tilt_eq hm hg lam (box k) b₀ b₁ hb₀ _ _) ?_
      · rwa [hlog, h0]
      · rw [hlog, h0]
        exact integral_exp_pos hi
      · rw [hlog, h0]
    rw [htilt, integral_tilted, ← integral_div]
    apply integral_congr_ae (ae_of_all _ fun φ => ?_)
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (L φ))]
  have hnormpos : 0 < ∫ φ, Real.exp (L φ) ∂freeState g lam := by
    let : IsProbabilityMeasure (freeState g lam) := (hfree g hg lam).2.1
    exact integral_exp_pos hnorm.1
  have hq : (∫ φ, M φ ∂Q) =
      (∫ φ, M φ * Real.exp (L φ) ∂freeState g lam) /
        (∫ φ, Real.exp (L φ) ∂freeState g lam) := by
    change (∫ φ, M φ ∂(freeState g lam).tilted L) = _
    rw [integral_tilted, ← integral_div]
    apply integral_congr_ae (ae_of_all _ fun φ => ?_)
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (L φ))]
  have hlim : Tendsto (fun k => ∫ φ, M φ ∂N k) atTop (𝓝 (∫ φ, M φ ∂Q)) := by
    rw [hq]
    exact (hweaklim.2.2.div hnorm.2.2 hnormpos.ne').congr' (hformula.mono fun _ h => h.symm)
  have hφlim : Tendsto (fun k => ∫ φ, M φ ∂boxGibbs g lam k) atTop
      (𝓝 (∫ φ, M φ ∂freeState g lam)) := by
    have hh := free_monomial_weakening_limit hm hfree hg lam xs ∅ (fun _ => 0)
    simpa only [weakeningLog, Finset.sum_empty, neg_zero, Real.exp_zero, mul_one] using hh.2.2
  have hfinite : ∀ᶠ k in atTop,
      (∫ φ, M φ ∂boxGibbs g lam r) ≤ (∫ φ, M φ ∂N k) ∧
        (∫ φ, M φ ∂N k) ≤ ∫ φ, M φ ∂boxGibbs g lam k := by
    filter_upwards [eventually_ge_atTop r] with k hk
    have hsub : box r ⊆ box k := by
      intro x hx
      rw [box, Fintype.mem_piFinset] at hx ⊢
      have hk' : (r : ℤ) ≤ k := by exact_mod_cast hk
      intro i
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hx i)
      exact Finset.mem_Icc.mpr ⟨(neg_le_neg hk').trans h1, h2.trans hk'⟩
    simpa only [M, N, h0] using free_bond_monomial_sandwich hm hGG hg lam hsub b₀ b₁ hb₁ hweak hinterior xs hxs
  exact ⟨ge_of_tendsto hlim (hfinite.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hlim hφlim (hfinite.mono fun _ h => h.2)⟩

private theorem weakeningLog_exp_le_quadratic (E : Finset (Site × Fin 4))
    (w : Site × Fin 4 → ℝ) (hw : ∀ e ∈ E, w e ∈ Set.Icc (0 : ℝ) 1) (φ : Field) :
    let V := E.image Prod.fst ∪ E.image (fun e => e.1 + unitVec e.2)
    Real.exp (weakeningLog E w φ) ≤ Real.exp (E.card * ∑ y ∈ V, φ y ^ 2) := by
  intro V
  apply Real.exp_le_exp.mpr
  rw [weakeningLog, ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ _ ∈ E, ∑ y ∈ V, φ y ^ 2 := by
      apply Finset.sum_le_sum
      intro e he
      have h₁ : φ e.1 ^ 2 ≤ ∑ y ∈ V, φ y ^ 2 := Finset.single_le_sum
        (fun y _ => sq_nonneg (φ y)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      have h₂ : φ (e.1 + unitVec e.2) ^ 2 ≤ ∑ y ∈ V, φ y ^ 2 := Finset.single_le_sum
        (fun y _ => sq_nonneg (φ y)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
      have hpair : |φ e.1 * φ (e.1 + unitVec e.2)| ≤ ∑ y ∈ V, φ y ^ 2 := by
        rw [abs_mul]
        nlinarith only [h₁, h₂, sq_abs (φ e.1), sq_abs (φ (e.1 + unitVec e.2)),
          sq_nonneg (|φ e.1| - |φ (e.1 + unitVec e.2)|)]
      calc
        _ ≤ |w e * φ e.1 * φ (e.1 + unitVec e.2)| := neg_le_abs _
        _ = w e * |φ e.1 * φ (e.1 + unitVec e.2)| := by
          rw [mul_assoc, abs_mul, abs_of_nonneg (hw e he).1]
        _ ≤ _ := by
          have hsum : 0 ≤ ∑ y ∈ V, φ y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg (φ y)
          exact (mul_le_mul_of_nonneg_left hpair (hw _ he).1).trans
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw _ he).2 hsum)
    _ = _ := by simp

private theorem free_weakening_normalizer_bound (hm : GibbsMoments.Stmt)
    (hfree : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ),
      E.card ≤ N → (∀ e ∈ E, w e ∈ Set.Icc (0 : ℝ) 1) →
      (∫ φ, Real.exp (weakeningLog E w φ) ∂freeState g lam) ≤ B := by
  obtain ⟨C, hC⟩ := local_exponential_moment hm hg lam 0 N
  let B := Real.exp ((N : ℝ) * (max C 0 * (2 * N)))
  refine ⟨B, Real.exp_pos _, ?_⟩
  intro E w hEN hw
  let V := E.image Prod.fst ∪ E.image (fun e => e.1 + unitVec e.2)
  have hc : V.card ≤ 2 * N := by
    have h₁ : (E.image Prod.fst).card ≤ E.card := Finset.card_image_le
    have h₂ : (E.image (fun e => e.1 + unitVec e.2)).card ≤ E.card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  have hnr := free_monomial_weakening_limit hm hfree hg lam (fun i : Fin 0 => i.elim0) E w
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hnr
  apply le_of_tendsto hnr.2.2
  filter_upwards [(eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)] with r hr
  have hh := hC (box r) V hr 0 0 (fun x _ => by simp)
  have hquad (φ : Field) : Real.exp (weakeningLog E w φ) ≤
      Real.exp ((N : ℝ) * ∑ y ∈ V, φ y ^ 2) := by
    refine (weakeningLog_exp_le_quadratic E w hw φ).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hEN) (Finset.sum_nonneg fun y _ => sq_nonneg (φ y))
  have hL : (∫⁻ φ, ENNReal.ofReal (Real.exp (weakeningLog E w φ)) ∂boxGibbs g lam r) ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (hquad φ)).trans ?_
    have hbox : (∫⁻ φ, ENNReal.ofReal (Real.exp ((N : ℝ) * ∑ y ∈ V, φ y ^ 2)) ∂boxGibbs g lam r) ≤
        ENNReal.ofReal (Real.exp ((N : ℝ) * (C * V.card))) := by simpa [boxGibbs] using hh
    refine hbox.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul (le_max_left _ _) (by exact_mod_cast hc) (Nat.cast_nonneg _) (le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
    (Real.measurable_exp.comp (by unfold weakeningLog; fun_prop)).aestronglyMeasurable]
  have hB0 : 0 ≤ B := Real.exp_nonneg _
  simpa only [ENNReal.toReal_ofReal hB0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hL

/-- The factorisation from the bond-weakening comparison in GPPS
Proposition 2.10, for a monomial and a translated bond exponential.
The exponential normalizer is uniformly bounded by the quartic estimate. -/
public theorem free_monomial_weakening_mixing (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {n : ℕ} (xs : Fin n → Site)
    (E : Finset (Site × Fin 4)) (w : Site × Fin 4 → ℝ) (hw : ∀ e ∈ E, w e ∈ Set.Icc (0 : ℝ) 1) :
    let ν := freeState g lam
    let M (φ : Field) := ∏ i, φ (xs i)
    let L (a : Site) (φ : Field) := weakeningLog E w (shiftField a φ)
    Tendsto (fun a =>
      (∫ φ, M φ * Real.exp (L a φ) ∂ν) - (∫ φ, M φ ∂ν) * ∫ φ, Real.exp (L a φ) ∂ν)
      cofinite (𝓝 0) := by
  classical
  intro ν M L
  let eShift (a : Site) (e : Site × Fin 4) := (e.1 + a, e.2)
  let Ea (a : Site) := E.image (eShift a)
  let wa (a : Site) (e : Site × Fin 4) := w (e.1 - a, e.2)
  have hi (a : Site) : Function.Injective (eShift a) := by
    intro e f hef
    have h₁ : e.1 + a = f.1 + a := congrArg Prod.fst hef
    have h₂ : (eShift a e).2 = (eShift a f).2 := congrArg Prod.snd hef
    exact Prod.ext (add_right_cancel h₁) h₂
  have hwa (a : Site) (e : Site × Fin 4) (he : e ∈ Ea a) : wa a e ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    simpa [wa, eShift] using hw f hf
  have hL (a : Site) : weakeningLog (Ea a) (wa a) = L a := by
    funext φ
    unfold weakeningLog L
    rw [show Ea a = E.image (eShift a) from rfl, Finset.sum_image (hi a).injOn]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    simp only [eShift, wa, add_sub_cancel_right, shiftField]
    rw [add_right_comm]
  obtain ⟨B, hB, hbound⟩ := free_weakening_normalizer_bound hm hfree hg lam E.card
  have hmass (a : Site) : (∫ φ, Real.exp (L a φ) ∂ν) ≤ B := by
    rw [← hL]
    exact hbound _ _ ((Finset.card_image_of_injective E (hi a)).le) (hwa a)
  have hpos (a : Site) : 0 < ∫ φ, Real.exp (L a φ) ∂ν := by
    let : IsProbabilityMeasure ν := (hfree g hg lam).2.1
    have hh := free_monomial_weakening_limit hm hfree hg lam (fun i : Fin 0 => i.elim0) (Ea a) (wa a)
    have hh' : Integrable (fun φ => Real.exp (L a φ)) ν := by
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hL] using hh.1
    exact integral_exp_pos hh'
  let m := ∫ φ, M φ ∂ν
  let mbox (r : ℕ) := ∫ φ, M φ ∂boxGibbs g lam r
  have hlim : Tendsto mbox atTop (𝓝 m) := by
    have hh := free_monomial_weakening_limit hm hfree hg lam xs ∅ (fun _ => 0)
    simpa only [weakeningLog, Finset.sum_empty, neg_zero, Real.exp_zero, mul_one] using hh.2.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hrS, hr⟩ := ((eventually_all.mpr fun i => eventually_mem_box (xs i)).and
    (Metric.tendsto_nhds.mp hlim (ε / B) (div_pos hε hB))).exists
  let Bad := (box r).biUnion fun x => E.image fun e => x - e.1
  filter_upwards [Bad.eventually_cofinite_notMem] with a ha
  have hfar (e : Site × Fin 4) (he : e ∈ Ea a) : e.1 ∉ box r := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    intro hc
    exact ha (Finset.mem_biUnion.mpr ⟨(eShift a f).1, hc,
      Finset.mem_image.mpr ⟨f, hf, by simp [eShift, add_sub_cancel_left]⟩⟩)
  let Q := ν.tilted (L a)
  let d := ∫ φ, Real.exp (L a φ) ∂ν
  let s := ∫ φ, M φ ∂Q
  have hs : mbox r ≤ s ∧ s ≤ m := by
    simpa only [hL] using free_weakening_sandwich hm hGG hfree hg lam xs hrS (Ea a) (wa a) (hwa a) hfar
  have hq : s = (∫ φ, M φ * Real.exp (L a φ) ∂ν) / d := by
    change (∫ φ, M φ ∂ν.tilted (L a)) = _
    rw [integral_tilted, ← integral_div]
    apply integral_congr_ae (ae_of_all _ fun φ => ?_)
    rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp (L a φ))]
  have hdpos : 0 < d := hpos a
  have hident : (∫ φ, M φ * Real.exp (L a φ) ∂ν) = s * d := by
    rw [hq, div_mul_cancel₀ _ hdpos.ne']
  change dist ((∫ φ, M φ * Real.exp (L a φ) ∂ν) - m * d) 0 < ε
  rw [hident, ← sub_mul, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hdpos.le,
    abs_of_nonpos (sub_nonpos.mpr hs.2)]
  have hr' : m - mbox r < ε / B := by
    rw [Real.dist_eq] at hr
    simpa only [neg_sub] using (neg_le_abs _).trans_lt hr
  calc
    _ ≤ (m - mbox r) * B := by
      rw [neg_sub]
      exact mul_le_mul (sub_le_sub_left hs.1 _) (hmass a) hdpos.le (sub_nonneg.mpr (hs.1.trans hs.2))
    _ < ε := (lt_div_iff₀ hB).mp hr'

end Phi44.Proofs.GPPSLimit
