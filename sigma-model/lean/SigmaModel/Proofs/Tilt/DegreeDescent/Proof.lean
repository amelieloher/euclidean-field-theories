module

public import SigmaModel.Statements.Tilt.MomentsAssembly
public import SigmaModel.Proofs.Tilt.DegreeDescent.Count
public import SigmaModel.Proofs.Tilt.DegreeDescent.Polynomial
public import SigmaModel.Proofs.Tilt.DegreeDescent.Moments

/-!
# `TiltDegreeDescent`, inductive descent by arithmetic descendants (P2:L5418–5422)

The profile at paper level `j` is the average of the profile at a fine level `l` over
independent descendants, one for each occurrence. For tuples of descendants whose distinct
sites are separated by `(H+l)^A₀` the separated trace estimate bounds every coefficient by
`C (H+l)^{-2}`. The other tuples have proportion at most `9 m² (H+l)^{2A₀} L^{-2(l-j)}` and are
bounded by Hölder's inequality. The level `l` is chosen large before the thresholds.

Open inputs: `TiltSeparatedTrace` and the moment bound `CalScalarMoments` (P2:L4992).
-/

public section

open MeasureTheory MvPolynomial Filter Topology SigmaModel.Tilt SigmaModel.Compact
  SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

namespace SigmaModel.TiltDegreeDescent

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}

/-- The product of one component of the fine profile for each offset. -/
private noncomputable def fineProduct (hs : s.Valid) {l : ℕ} (hl : l ≤ s.J) {m : ℕ}
    (b : Fin m → Site 0 0) (k : Fin m → Fin s.n) (x : s.LevelSite true (Fin.last s.J))
    (z : Cal.Run s true) : ℝ :=
  ∏ i, z.X hs (levelAt s l hl) (placed s.L l x (b i)) (k i)

/-- The occurrences of a tuple of offsets, as variables of the profile on their set. -/
private def occurrence {m : ℕ} (b : Fin m → Site 0 0) (k : Fin m → Fin s.n) (i : Fin m) :
    Finset.univ.image b × Fin s.n :=
  (⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩, k i)

private theorem fineProduct_integrable {l : ℕ} (hl : l ≤ s.J) {m : ℕ} (b : Fin m → Site 0 0)
    (k : Fin m → Fin s.n) (x : s.LevelSite true (Fin.last s.J)) (μ : Measure (Cal.Run s true))
    [IsFiniteMeasure μ] : Integrable (fineProduct hs hl b k x) μ := by
  have h := MomentsAsm.runEval_integrable (hs := hs) l hl (Finset.univ.image b) x
    (∏ i, MvPolynomial.X (occurrence b k i)) μ
  simp only [map_prod, eval_X] at h
  exact h

/-- Expansion of a monomial of the profile at level `j` into descendant tuples. -/
private theorem monomial_expand {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J)) (z : Cal.Run s true) {m K : ℕ}
    (hK : s.L ^ (l - j) = K) (c : Fin m → A × Fin s.n) :
    ∏ i, runProfile hs j (hjl.trans hl) A x z (c i) =
      ∑ e : Fin m → Fin K × Fin K, (((K : ℝ) ^ 2)⁻¹) ^ m *
        fineProduct hs hl (fun i => shift K (c i).1.val (e i)) (fun i => (c i).2) x z := by
  subst hK
  simp only [runProfile_descent hs hjl hl, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Finset.mul_sum, fineProduct]

/-- The mean discrepancy of a monomial at level `j`, from the descendant tuples at level `l`. -/
private theorem monomial_le (P T : Measure (Cal.Run s true)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure T] {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J) (A : Finset (Site 0 0))
    (S : Finset (s.LevelSite true (Fin.last s.J))) {m K : ℕ} (hK : s.L ^ (l - j) = K)
    (c : Fin m → A × Fin s.n) {ρ G W : ℝ} (hρ : 1 ≤ ρ) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (good : ∀ e : Fin m → Fin K × Fin K, Separated ρ (fun i => shift K (c i).1.val (e i)) →
      meanGap P T S
        (fineProduct hs hl (fun i => shift K (c i).1.val (e i)) (fun i => (c i).2)) ≤ G)
    (bad : ∀ e : Fin m → Fin K × Fin K, meanGap P T S
        (fineProduct hs hl (fun i => shift K (c i).1.val (e i)) (fun i => (c i).2)) ≤ W) :
    meanGap P T S (fun x z => ∏ i, runProfile hs j (hjl.trans hl) A x z (c i)) ≤
      G + 9 * (m : ℝ) ^ 2 * ρ ^ 2 / (K : ℝ) ^ 2 * W := by
  classical
  have hK0 : 0 < K := by
    rw [← hK]
    exact pow_pos (lt_of_lt_of_le two_pos hs.2.1) _
  have htot : (Fintype.card (Fin m → Fin K × Fin K) : ℝ) * (((K : ℝ) ^ 2)⁻¹) ^ m = 1 := by
    have hK' : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hK0.ne')
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq,
      Nat.cast_pow, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hK', one_pow]
  have hfun : (fun x z => ∏ i, runProfile hs j (hjl.trans hl) A x z (c i)) =
      fun x z => ∑ e : Fin m → Fin K × Fin K, (((K : ℝ) ^ 2)⁻¹) ^ m *
        fineProduct hs hl (fun i => shift K (c i).1.val (e i)) (fun i => (c i).2) x z :=
    funext fun x => funext fun z => monomial_expand hjl hl A x z hK c
  have h := meanGap_average_le P T S
    (fun e : Fin m → Fin K × Fin K =>
      fineProduct hs hl (fun i => shift K (c i).1.val (e i)) (fun i => (c i).2))
    (fun _ _ => fineProduct_integrable hl _ _ _ _) (fun _ _ => fineProduct_integrable hl _ _ _ _)
    (w := (((K : ℝ) ^ 2)⁻¹) ^ m) (G := G) (W := W) (by positivity) htot hG
    (fun e => ¬ Separated ρ (fun i => shift K (c i).1.val (e i)))
    (fun e he => good e (not_not.mp he)) bad
  rw [hfun]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (card_not_separated_le hK0 (fun i => (c i).1.val) hρ) hW))

/-- Hölder bound for a descendant tuple, under the two laws. -/
private theorem fineProduct_gap_le {E : Cal.Reference D true} (hE : E.Valid r)
    (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) {l : ℕ}
    (hl : l ≤ s.J) (S : Finset (s.LevelSite true (Fin.last s.J))) {m : ℕ} (hm : 0 < m)
    (b : Fin m → Site 0 0) (k : Fin m → Fin s.n) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (m : ℝ≥0)
        (fun z x => z.X hs (levelAt s l hl) x) M) :
    meanGap E.P (E.T0 T) S (fineProduct hs hl b k) ≤ 2 * M ^ m := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hv : Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) := by
    unfold Run.v
    fun_prop
  have hsupp : (E.P.map (Run.v (Fin.last s.J))) (levelSupport D r.t true (Fin.last s.J))ᶜ = 0 :=
    hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J)
  have hS : MeasurableSet (levelSupport D r.t true (Fin.last s.J))ᶜ :=
    isClosed_closure.measurableSet.compl
  have hsuppT : (T.map (Run.v (Fin.last s.J))) (levelSupport D r.t true (Fin.last s.J))ᶜ = 0 := by
    rw [Measure.map_apply hv hS]
    refine hT ?_
    rwa [Measure.map_apply hv hS] at hsupp
  have _ : IsProbabilityMeasure (E.P.map (Run.v (Fin.last s.J))) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (T.map (Run.v (Fin.last s.J))) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  refine meanGap_le_of_forall _ _ _ _ (by positivity) fun x _ => ?_
  have h1 : |∫ z, fineProduct hs hl b k x z ∂E.T0 T| ≤ M ^ m :=
    abs_integral_prod_le hE _ hsuppT _ hm hM hb (fun i => placed s.L l x (b i)) k
  have h2 : |∫ z, fineProduct hs hl b k x z ∂E.P| ≤ M ^ m := by
    rw [law_eq_fromEnd hE]
    exact abs_integral_prod_le hE _ hsupp _ hm hM hb (fun i => placed s.L l x (b i)) k
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)

/-- A separated descendant tuple, from the bound for its set of sites. -/
private theorem fineProduct_gap_le_coeff (P T : Measure (Cal.Run s true)) {l : ℕ}
    (hl : l ≤ s.J)
    (S : Finset (s.LevelSite true (Fin.last s.J))) {m : ℕ} (b : Fin m → Site 0 0)
    (k : Fin m → Fin s.n) :
    meanGap P T S (fineProduct hs hl b k) ≤
      (∑ x ∈ S, rotorCoeffNorm
        (momentPolynomial P T (runProfile hs l hl (Finset.univ.image b) x) m)) / S.card := by
  unfold meanGap
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  exact abs_moment_le P T (runProfile hs l hl (Finset.univ.image b) x) (occurrence b k)

/-- The bound `C_L (H+l)` for the strength at paper level `l`, raised to the amplitude. -/
private theorem strength_le {E : Cal.Reference D true} (hE : E.Valid r) {H : ℝ}
    (hsH : s.H = H) (hH : 1 ≤ H) {l : ℕ} (hl : l ≤ s.J) (ν : ℝ) :
    0 ≤ (D.b (levelAt s l hl).val) ^ ν ∧
      (D.b (levelAt s l hl).val) ^ ν ≤ r.CL ^ ⌈ν⌉₊ * (H + l) ^ ⌈ν⌉₊ := by
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hi : (levelAt s l hl).val ≤ s.J := Nat.sub_le _ _
  have hlow : 1 ≤ D.b (levelAt s l hl).val := (hsH ▸ hH).trans (hclock.2.2.1 _ hi)
  have hup := (hclock.2.2.2.2.1 _ hi).2.2
  rw [show s.J - (levelAt s l hl).val = l by change s.J - (s.J - l) = l; omega, hsH] at hup
  refine ⟨Real.rpow_nonneg (zero_le_one.trans hlow) _, ?_⟩
  rw [← mul_pow]
  refine (Real.rpow_le_rpow_of_exponent_le hlow (Nat.le_ceil ν)).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (zero_le_one.trans hlow) hup _

/-- The error at the fine level `l` vanishes as `l → ∞`. -/
private theorem tendsto_error {L : ℕ} (hL : 1 < L) {H : ℝ} (hH : 0 ≤ H) (C B : ℝ)
    (j m A₀ N : ℕ) :
    Tendsto (fun l : ℕ => C * (H + l) ^ (-2 : ℝ) +
        9 * (m : ℝ) ^ 2 * ((H + l) ^ A₀) ^ 2 / ((L : ℝ) ^ (l - j)) ^ 2 *
          (2 * (B * (H + l) ^ N) ^ m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℕ => C * (H + l) ^ (-2 : ℝ)) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop two_pos).comp
      (tendsto_atTop_add_const_left _ H tendsto_natCast_atTop_atTop)).const_mul C
  have h2 := (tendsto_descent hL hH (A₀ * 2 + N * m) j).const_mul (18 * (m : ℝ) ^ 2 * B ^ m)
  have h3 := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr fun l => ?_
  rw [pow_add, pow_mul, pow_mul, mul_pow]
  ring

/-- A polynomial of degree `m` is controlled by its ordered monomials. -/
private theorem gap_eval_le (P T : Measure (Cal.Run s true)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure T] {j : ℕ} (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (S : Finset (s.LevelSite true (Fin.last s.J))) {m : ℕ}
    (p : MvPolynomial (A × Fin s.n) ℝ) (hp : p.IsHomogeneous m) {δ : ℝ}
    (h : ∀ c : Fin m → A × Fin s.n,
      meanGap P T S (fun x z => ∏ i, runProfile hs j hj A x z (c i)) ≤ δ) :
    meanGap P T S (fun x z => eval (runProfile hs j hj A x z) p) ≤ rotorCoeffNorm p * δ := by
  have hocc : ∀ d : p.support, ∃ c : Fin m → A × Fin s.n, ∀ v : A × Fin s.n → ℝ,
      (d.val.prod fun i e => v i ^ e) = ∏ i, v (c i) := fun d =>
    exists_occurrences d.val (hp.degree_eq_sum_deg_support d.property).symm
  choose c hc using hocc
  have hexp : ∀ v : A × Fin s.n → ℝ,
      eval v p = ∑ d : p.support, p.coeff d.val * ∏ i, v (c d i) := by
    intro v
    rw [eval_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun d _ => by rw [← hc d v]; rfl
  have hint : ∀ (d : p.support) (x : s.LevelSite true (Fin.last s.J))
      (μ : Measure (Cal.Run s true)) [IsFiniteMeasure μ],
      Integrable (fun z => ∏ i, runProfile hs j hj A x z (c d i)) μ := by
    intro d x μ _
    have h := MomentsAsm.runEval_integrable (hs := hs) j hj A x
      (∏ i, MvPolynomial.X (c d i)) μ
    simp only [map_prod, eval_X] at h
    exact h
  have hsum : rotorCoeffNorm p = ∑ d : p.support, |p.coeff d.val| := by
    unfold rotorCoeffNorm
    rw [← Finset.sum_coe_sort]
    rfl
  simp only [hexp]
  refine (meanGap_sum_le P T S Finset.univ (fun d : p.support => p.coeff d.val)
    (fun d x z => ∏ i, runProfile hs j hj A x z (c d i))
    (fun d _ x => hint d x P) (fun d _ x => hint d x T)).trans ?_
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h (c d)) (abs_nonneg _)

end SigmaModel.TiltDegreeDescent

namespace SigmaModel

open TiltDegreeDescent

/-- Inductive descent by arithmetic descendants (P2:L5418–5422), from the separated trace
estimate and the moment bound for reverse starts. -/
theorem TiltDegreeDescent.proof_of (h₁ : TiltSeparatedTrace.Stmt)
    (h₂ : CalScalarMoments.Stmt) : TiltDegreeDescent.Stmt := by
  refine Tilt.calRules_mono (fun r hv h hf => ?_) (Tilt.calRules_and h₁ h₂)
  obtain ⟨hsep, hmom⟩ := h
  obtain ⟨H₁, hH₁, hsep⟩ := hsep hf
  obtain ⟨H₂, hH₂, hmom⟩ := hmom
  refine ⟨max H₁ H₂, le_max_of_le_left hH₁, fun H hH m hm hlow => ?_⟩
  have hH1 : 1 ≤ H := hH₁.trans ((le_max_left _ _).trans hH)
  obtain ⟨C, A₀, l₀, hC, -, hsep⟩ := hsep H ((le_max_left _ _).trans hH) m hm hlow
  obtain ⟨C', hC', hmom⟩ := hmom (m : ℝ≥0) (by exact_mod_cast hm)
  intro j A _ f hfm δ hδ
  have hn3 : 3 ≤ r.n := hv.1
  have hL10 : 10 ≤ r.L := hv.2.1
  set ν : ℝ := spinNu r.n 1 with hν
  set Λ : ℝ := rotorCoeffNorm (f r.n) with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set δ₀ : ℝ := δ / (Λ + 1) with hδ₀
  have hδ0 : 0 < δ₀ := div_pos hδ (by linarith)
  -- the fine level
  have hlim := tendsto_error (L := r.L) (by omega) (zero_le_one.trans hH1) C (C' * r.CL ^ ⌈ν⌉₊)
    j m A₀ ⌈ν⌉₊
  obtain ⟨l, herr, hl⟩ := ((hlim.eventually_lt_const (half_pos hδ0)).and
    (eventually_ge_atTop (max l₀ j))).exists
  have hjl : j ≤ l := (le_max_right _ _).trans hl
  have hHl : 1 ≤ H + l := le_add_of_le_of_nonneg hH1 (Nat.cast_nonneg _)
  set K : ℕ := r.L ^ (l - j) with hK
  set ρ : ℝ := (H + l) ^ A₀ with hρ
  have hρ1 : 1 ≤ ρ := one_le_pow₀ hHl
  -- the finitely many separated sets of offsets
  classical
  let S : Finset (Fin m → Site 0 0) :=
    ((Finset.univ : Finset ((Fin m → A) × (Fin m → Fin K × Fin K))).image
      fun p i => shift K (p.1 i).val (p.2 i)).filter (Separated ρ)
  have huni := MomentsAsm.uniformTilts_finset (r := r) (H := H) (j := l) S
    (fun b s hs _ E hl T o h =>
      (∑ x ∈ square o h, rotorCoeffNorm (momentPolynomial E.P (E.T0 T)
        (runProfile hs l hl (Finset.univ.image b) x) m)) / (square o h).card ≤
          C * (H + l) ^ (-2 : ℝ) + δ₀ / 2)
    (fun b hb => by
      have hbs : Separated ρ b := (Finset.mem_filter.mp hb).2
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      refine hsep l ((le_max_left _ _).trans hl) (Finset.univ.image b)
        (Finset.univ_nonempty.image b)
        (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
        (fun a ha a' ha' hne => ?_) (δ₀ / 2) (half_pos hδ0)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha'
      exact hbs i k hne)
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, huni⟩ := huni
  obtain ⟨β₁, hdepth⟩ := Tilt.large_depth r.n r.L H (r.C₁ + 2) l hn3 (by omega)
  refine ⟨h₀, max β₀ β₁, ε, hh₀, hβ₀.trans (le_max_left _ _), hε, ?_⟩
  intro s hs D hsH hβ hj E hE hO o h hh hw T _ hKL
  have hsn : s.n = r.n := hE.1.1
  have hsL : s.L = r.L := hE.1.2.1
  have hsD : s.D₀ = r.C₁ + 2 := hE.1.2.2.2.1
  have hlJ : l ≤ s.J := by
    unfold Schedule.J
    rw [hsn, hsL, hsH, hsD]
    exact hdepth s.β ((le_max_right _ _).trans hβ)
  have hall := huni s hs D hsH ((le_max_left _ _).trans hβ) hlJ E hE hO o h hh hw T hKL
  obtain ⟨hP, hT0⟩ := MomentsAsm.prob_of_valid hE T
  have hTP : T ≪ E.P :=
    (InformationTheory.klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL)).1
  -- the moment bound at the fine level
  obtain ⟨hb0, hbN⟩ := strength_le hE hsH hH1 hlJ ν
  set M : ℝ := C' * (D.b (levelAt s l hlJ).val) ^ ν with hM
  have hM0 : 0 ≤ M := mul_nonneg hC'.le hb0
  have hMN : M ≤ C' * r.CL ^ ⌈ν⌉₊ * (H + l) ^ ⌈ν⌉₊ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbN hC'.le
  have hmb : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (m : ℝ≥0)
        (fun z x => z.X hs (levelAt s l hlJ) x) M := by
    intro V hV
    have h := hmom s hs D (by rw [hsH]; exact (le_max_right _ _).trans hH) E hE
      (Fin.last s.J) V hV (levelAt s l hlJ)
    rwa [show min (levelAt s l hlJ).val (Fin.last s.J).val = (levelAt s l hlJ).val from
      min_eq_left (Nat.sub_le _ _),
      show spinNu s.n 1 = ν from congrArg (fun n => spinNu n 1) hsn] at h
  set W : ℝ := 2 * (C' * r.CL ^ ⌈ν⌉₊ * (H + l) ^ ⌈ν⌉₊) ^ m with hW
  have hW0 : 0 ≤ W := mul_nonneg zero_le_two (pow_nonneg (hM0.trans hMN) _)
  have hG0 : 0 ≤ C * (H + l) ^ (-2 : ℝ) + δ₀ / 2 :=
    add_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hHl) _)) (half_pos hδ0).le
  have hsK : s.L ^ (l - j) = K := by rw [hsL]
  -- every ordered monomial
  have hmono : ∀ c : Fin m → A × Fin s.n,
      meanGap E.P (E.T0 T) (square o h)
        (fun x z => ∏ i, runProfile hs j hj A x z (c i)) ≤ δ₀ := by
    intro c
    refine (monomial_le (hs := hs) E.P (E.T0 T) hjl hlJ A (square o h) hsK c hρ1 hG0 hW0
      (fun e he => ?_) (fun e => ?_)).trans ?_
    · have hmem : (fun i => shift K (c i).1.val (e i)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(fun i => (c i).1, e), Finset.mem_univ _, rfl⟩, he⟩
      exact (fineProduct_gap_le_coeff E.P (E.T0 T) hlJ _ _ _).trans (hall _ hmem)
    · refine (fineProduct_gap_le hE T hTP hlJ _ hm _ _ hM0 hmb).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMN _) zero_le_two
    have hKr : (K : ℝ) = (r.L : ℝ) ^ (l - j) := by rw [hK, Nat.cast_pow]
    rw [hKr]
    linarith
  -- the polynomial
  have hnorm : rotorCoeffNorm (f s.n) = Λ := congrArg (fun n => rotorCoeffNorm (f n)) hsn
  refine (gap_eval_le (hs := hs) E.P (E.T0 T) hj A (square o h) (f s.n) (hfm s.n)
    hmono).trans ?_
  rw [hnorm, hδ₀, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

end SigmaModel
