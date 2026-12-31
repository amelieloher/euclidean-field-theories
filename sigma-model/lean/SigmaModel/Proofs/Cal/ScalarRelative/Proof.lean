module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Proofs.Cal.ScalarRelative.Ratio
public import SigmaModel.Proofs.Cal.ScalarRelative.Sums
public import SigmaModel.Proofs.Cal.ScalarRelative.Initial

/-!
# `CalScalarRelative`, P2:L5072–5087

With a_k the average of v_k from level k to level j and P_k the product of the first k ratios,
X_j divided by the calibrated product minus v_j is the sum over i < j of (P_i / P_j) times the
defect a_i - z_i a_{i+1}, plus 1 / P_j times the average of q - v_0. The defects are bounded by
`CalScalarShort` and `CalScalarLong`, the quotients by `CalProductRatio`, and the last term by the
history moments of the initial step.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

namespace CalScalarRelative

/-- The average from a level to itself is the value at the site. -/
theorem average_self {s : Schedule} (hs : s.Valid) (j : Fin (s.J+1)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : s.LevelSite true j → F)
    (y : s.LevelSite true j) : Cal.average s hs true j j f y = f y := by
  have := s.levelNeZero hs true j
  have h : ∀ x : s.LevelSite true j, Cal.ancestor s true j j x = x := by
    intro x
    unfold Cal.ancestor
    simp only [Nat.sub_self, List.range_zero, List.foldl_nil]
    exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)
  have hD : Cal.descendants s hs true j j {y} = {y} := by
    ext x
    simp [Cal.descendants, h]
  unfold Cal.average
  rw [hD]
  simp

theorem average_sub {s : Schedule} (hs : s.Valid) (i j : Fin (s.J+1)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : s.LevelSite true i → F)
    (y : s.LevelSite true j) :
    Cal.average s hs true i j (fun x => f x - g x) y =
      Cal.average s hs true i j f y - Cal.average s hs true i j g y := by
  unfold Cal.average
  dsimp only
  rw [Finset.sum_sub_distrib, smul_sub]

/-- An average of fields with a common moment bound has this bound. -/
theorem average_lp {s : Schedule} (hs : s.Valid) (i j : Fin (s.J+1)) {Ω F : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) {p : ℝ≥0}
    (hp : 1 ≤ p) (f : Ω → s.LevelSite true i → F) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ x, MemLp (fun z => f z x) (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun z => f z x) ≤ e)
    (y : s.LevelSite true j) :
    MemLp (fun z => Cal.average s hs true i j (f z) y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => Cal.average s hs true i j (f z) y) ≤ e := by
  set A := Cal.descendants s hs true i j {y}
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hsum : MemLp (∑ x ∈ A, fun z => f z x) (p : ℝ≥0∞) μ :=
    memLp_finsetSum' A fun x _ => (hf x).1
  have heq : (fun z => Cal.average s hs true i j (f z) y) =
      (A.card : ℝ)⁻¹ • ∑ x ∈ A, fun z => f z x := by
    funext z
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  rw [heq]
  refine ⟨hsum.const_smul _, ?_⟩
  have h1 : (eLpNorm (∑ x ∈ A, fun z => f z x) p μ).toReal ≤ A.card * e := by
    have h2 : eLpNorm (∑ x ∈ A, fun z => f z x) p μ ≤
        ∑ x ∈ A, eLpNorm (fun z => f z x) p μ :=
      eLpNorm_sum_le hp'
    have h3 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun x _ => (hf x).1.eLpNorm_ne_top) h2
    rw [ENNReal.toReal_sum fun x _ => (hf x).1.eLpNorm_ne_top] at h3
    refine h3.trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul A _ e fun x _ => (hf x).2
  unfold euclidLp
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left he inv_mul_le_one

/-- The triangle inequality for a weighted sum and one further term. -/
theorem lp_weighted_le {Ω F ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure Ω) {p : ℝ≥0} (hp : 1 ≤ p) (S : Finset ι) (f : ι → Ω → F)
    (g : Ω → F) (c m : ι → ℝ) {d e : ℝ} (hc : ∀ i ∈ S, 0 ≤ c i) (hd : 0 ≤ d)
    (hf : ∀ i ∈ S, MemLp (f i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (f i) ≤ m i)
    (hg : MemLp g (p : ℝ≥0∞) μ ∧ euclidLp μ p g ≤ e) :
    MemLp (fun z => ∑ i ∈ S, c i • f i z + d • g z) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ i ∈ S, c i • f i z + d • g z) ≤ ∑ i ∈ S, c i * m i + d * e := by
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hci : ∀ i ∈ S, MemLp (c i • f i) (p : ℝ≥0∞) μ := fun i hi => (hf i hi).1.const_smul _
  have hsum : MemLp (∑ i ∈ S, c i • f i) (p : ℝ≥0∞) μ := memLp_finsetSum' S hci
  have hdg : MemLp (d • g) (p : ℝ≥0∞) μ := hg.1.const_smul _
  have heq : (fun z => ∑ i ∈ S, c i • f i z + d • g z) = (∑ i ∈ S, c i • f i) + d • g := by
    funext z
    rw [Pi.add_apply, Finset.sum_apply]
    rfl
  rw [heq]
  refine ⟨hsum.add hdg, ?_⟩
  have h1 : (eLpNorm (∑ i ∈ S, c i • f i) p μ).toReal ≤ ∑ i ∈ S, c i * m i := by
    have h2 : eLpNorm (∑ i ∈ S, c i • f i) p μ ≤ ∑ i ∈ S, eLpNorm (c i • f i) p μ :=
      eLpNorm_sum_le hp'
    have h3 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i hi => (hci i hi).eLpNorm_ne_top) h2
    rw [ENNReal.toReal_sum fun i hi => (hci i hi).eLpNorm_ne_top] at h3
    refine h3.trans (Finset.sum_le_sum fun i hi => ?_)
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (hc i hi)]
    exact mul_le_mul_of_nonneg_left (hf i hi).2 (hc i hi)
  have h4 : (eLpNorm (d • g) p μ).toReal ≤ d * e := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hg.2 hd
  unfold euclidLp
  have h5 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hsum.eLpNorm_ne_top, hdg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp')
  rw [ENNReal.toReal_add hsum.eLpNorm_ne_top hdg.eLpNorm_ne_top] at h5
  exact h5.trans (add_le_add h1 h4)

/-- The telescoping identity. -/
theorem telescope {F : Type*} [AddCommGroup F] [Module ℝ F] (a : ℕ → F) (w : ℕ → ℝ) (m : ℕ) :
    a 0 = (∏ l ∈ Finset.range m, w l) • a m +
      ∑ i ∈ Finset.range m, (∏ l ∈ Finset.range i, w l) • (a i - w i • a (i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, mul_smul, smul_sub]
    refine ih.trans ?_
    abel

/-- The relative error as a weighted sum of the defects and of the first undoing,
P2:L5072–5075. -/
theorem relative_eq {s : Schedule} (hs : s.Valid) (z : Fin s.J → ℝ) (j : Fin (s.J+1))
    (hpos : 0 < ∏ l ∈ Finset.range j.val, CalProductRatio.factor z l) (v : Run s true)
    (y : s.LevelSite true j) (R : ℕ → Amb s.n)
    (hR : ∀ i (hi : i < j.val),
      R i = meanDefect hs z ⟨i, hi.trans_le (Nat.lt_succ_iff.mp j.isLt)⟩ j v y) :
    (calProduct s z j)⁻¹ • v.X hs j y - (v.v j y : Amb s.n) =
      ∑ i ∈ Finset.range j.val, ((∏ l ∈ Finset.range i, CalProductRatio.factor z l) /
          (∏ l ∈ Finset.range j.val, CalProductRatio.factor z l)) • R i +
        (∏ l ∈ Finset.range j.val, CalProductRatio.factor z l)⁻¹ •
          Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y := by
  set w := CalProductRatio.factor z with hw
  set P := ∏ l ∈ Finset.range j.val, w l with hP
  set a : ℕ → Amb s.n := fun k => if h : k < s.J+1 then
    Cal.average s hs true ⟨k, h⟩ j (fun x => (v.v ⟨k, h⟩ x : Amb s.n)) y else 0 with ha
  have hβ : 0 < s.β := by
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
    linarith
  have hb : s.β ^ spinNu s.n 1 ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have haj : a j.val = (v.v j y : Amb s.n) := by
    rw [ha]
    exact (dite_eq_left j.isLt).trans (average_self hs j _ y)
  have ha0 : a 0 = Cal.average s hs true 0 j (fun x => (v.v 0 x : Amb s.n)) y := by
    rw [ha]
    exact dite_eq_left (Nat.succ_pos s.J)
  have hdef : ∀ i < j.val, R i = a i - w i • a (i+1) := by
    intro i hi
    have hiJ : i < s.J := hi.trans_le (Nat.lt_succ_iff.mp j.isLt)
    have h1 : i < s.J+1 := Nat.lt_succ_of_lt hiJ
    have h2 : i+1 < s.J+1 := Nat.succ_lt_succ hiJ
    rw [hR i hi, hw, CalProductRatio.factor_of_lt z hiJ, ha]
    dsimp only
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  have htel : a 0 = P • a j.val +
      ∑ i ∈ Finset.range j.val, (∏ l ∈ Finset.range i, w l) • R i := by
    refine (telescope a w j.val).trans (congrArg₂ (· + ·) rfl ?_)
    exact Finset.sum_congr rfl fun i hi => by rw [hdef i (Finset.mem_range.mp hi)]
  have hX : (calProduct s z j)⁻¹ • v.X hs j y =
      P⁻¹ • Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n)) y := by
    rw [CalProductRatio.calProduct_eq, ← hw, ← hP]
    unfold Run.X
    rw [smul_smul, mul_inv, mul_comm (s.β ^ spinNu s.n 1)⁻¹, mul_assoc,
      inv_mul_cancel₀ hb, mul_one]
  have hq : Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n)) y =
      Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y + a 0 := by
    rw [average_sub, ha0, sub_add_cancel]
  have hsum : ∑ i ∈ Finset.range j.val, ((∏ l ∈ Finset.range i, w l) / P) • R i =
      P⁻¹ • ∑ i ∈ Finset.range j.val, (∏ l ∈ Finset.range i, w l) • R i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
  rw [hX, hq, htel, hsum, smul_add, smul_add, inv_smul_smul₀ hpos.ne', haj]
  abel

end CalScalarRelative

/-- The relative spin error before the product is calibrated, from the short and the long
arithmetic errors. P2:L5083–5087. -/
theorem CalScalarRelative.proof_of (short : CalScalarShort.Stmt) (long : CalScalarLong.Stmt) :
    CalScalarRelative.Stmt := by
  unfold CalScalarShort.Stmt at short
  unfold CalScalarLong.Stmt at long
  unfold CalScalarRelative.Stmt
  refine Cal.forLargeRules_mono ?_ (Cal.forLargeRules_and short long)
  rintro r hr ⟨⟨H₁, hH₁, short⟩, H₂, -, long⟩
  obtain ⟨B, c, β₀, hB, hc, -, hmove⟩ := CalScalarRelative.restart_moved_le hr
  obtain ⟨H₃, -, ratio⟩ := CalProductRatio.of_valid hr
  have hCL := CalProductRatio.CL_pos hr
  set K : ℝ := max r.CL 1
  have hK : 1 ≤ K := le_max_right _ _
  set H₀ : ℝ := max H₁ (max H₂ (max H₃ (max β₀ 2))) with hH₀
  have le1 : H₁ ≤ H₀ := le_max_left _ _
  have le2 : H₂ ≤ H₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have le3 : H₃ ≤ H₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)
  have le4 : β₀ ≤ H₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  have le5 : 2 ≤ H₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  refine ⟨H₀, hH₁.trans le1, fun b₀ Cz hb₀ hCz Cp hCp p hp => ?_⟩
  obtain ⟨Cr, A, hCr, hA, ratio⟩ := ratio b₀ Cz hb₀ hCz
  obtain ⟨Cs, hCs, short⟩ := short b₀ Cz hb₀ hCz Cp hCp p hp
  obtain ⟨Cl, hCl, long⟩ := long b₀ Cz hb₀ hCz Cp hCp p hp (A+3) (by linarith)
  obtain ⟨C₁, hC₁, hsum⟩ := CalScalarRelative.sum_le hA hCr.le hCs.le hCl.le hK
  have hp0 : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le one_pos hp
  set Ce : ℝ := 2 * B ^ (1 / (p : ℝ)) with hCe
  have hCe0 : 0 ≤ Ce := mul_nonneg zero_le_two (Real.rpow_nonneg hB.le _)
  obtain ⟨C₂, hC₂, hinit⟩ := CalScalarRelative.initial_le (Ce := Ce) (κ := c / p) hA hCr.le
    hCe0 (div_pos hc hp0) hK
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun s hs D hH E hE z hz w ν hν j hj y => ?_⟩
  set μ := E.restart w ν with hμ
  have hM : E.Markov := hE.2.2.2.1
  have : IsProbabilityMeasure μ := by
    have := hν.1.1
    have : IsMarkovKernel (E.givenV w) := hM.2.2.2.2.2.2.1 w
    rw [hμ]
    unfold Reference.restart
    infer_instance
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hH2 : 2 ≤ s.H := le5.trans hH
  obtain ⟨hlow, hup⟩ := CalProductRatio.clock_compare D hclock hCL (by linarith)
  have hHβ : s.H ≤ s.β := hs.2.2.2.2.2.1
  have hβ1 : 1 ≤ s.β := by linarith
  have hjJ : j.val ≤ s.J := Nat.lt_succ_iff.mp j.isLt
  set b : ℕ → ℝ := fun m => D.b m with hbdef
  have hb1 : ∀ i ≤ s.J, 1 ≤ b i := fun i hi => by
    have := hclock.2.2.1 i hi
    exact le_trans (by linarith) this
  have hb0 : b 0 = s.β := hclock.1.2.1
  have hstep : ∀ i < s.J, b i ≤ 2 * b (i+1) := by
    intro i hi
    have h := (hclock.1.2.2.2 i hi).1
    have hpos : 0 < b i := one_pos.trans_le (hb1 i hi.le)
    change 1/2 ≤ D.b ((i : ℤ) + 1) / D.b i at h
    rw [le_div_iff₀ hpos] at h
    change b i ≤ 2 * D.b ((i+1 : ℕ) : ℤ)
    rw [Nat.cast_add_one]
    change 1/2 * b i ≤ D.b ((i : ℤ) + 1) at h
    linarith
  have hbjβ : b j.val ≤ K ^ 2 * s.β := by
    have h1 := hup j.val hjJ
    have h2 := hlow 0 (Nat.zero_le _)
    change (s.H + ((s.J - 0 : ℕ) : ℝ)) / K ≤ b 0 at h2
    rw [hb0, Nat.sub_zero, div_le_iff₀ (one_pos.trans_le hK)] at h2
    have h3 : ((s.J - j.val : ℕ) : ℝ) ≤ (s.J : ℝ) := by exact_mod_cast Nat.sub_le _ _
    refine h1.trans ?_
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  set P : ℕ → ℝ := fun m => ∏ l ∈ Finset.range m, CalProductRatio.factor z l with hPdef
  have hPpos : ∀ m ≤ s.J, 0 < P m := by
    intro m hm
    refine Finset.prod_pos fun l hl => ?_
    have hl' : l < s.J := (Finset.mem_range.mp hl).trans_le hm
    rw [CalProductRatio.factor_of_lt z hl']
    exact (hz ⟨l, hl'⟩).1
  have hquot : ∀ i ≤ j.val, P i / P j.val ≤ Cr * (b i / b j.val) ^ A := by
    intro i hi
    have hi' : i < s.J+1 := lt_of_le_of_lt hi j.isLt
    have h := (ratio s hs D (le3.trans hH) E hE z hz ⟨i, hi'⟩ j hi).2
    rw [CalProductRatio.calProduct_eq, CalProductRatio.calProduct_eq,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (one_pos.trans_le hβ1) _).ne'] at h
    exact h
  set R : ℕ → Run s true → Amb s.n := fun i v =>
    if h : i < s.J then meanDefect hs z ⟨i, h⟩ j v y else 0 with hRdef
  set m : ℕ → ℝ := fun i => euclidLp μ p (R i) with hmdef
  have hRfun : ∀ i (hi : i < j.val), R i = fun v => meanDefect hs z ⟨i, hi.trans_le hjJ⟩ j v y := by
    intro i hi
    funext v
    exact dite_eq_left (hi.trans_le hjJ)
  have hshort : ∀ i < j.val, MemLp (R i) (p : ℝ≥0∞) μ ∧
      m i ≤ Cs * (spinNoise (b (i+1)) / (s.L : ℝ) ^ (j.val - (i+1)) +
        spinNoise (b (i+1)) ^ 2) := by
    intro i hi
    have h := short s hs D (le1.trans hH) E hE z hz w ν hν ⟨i, hi.trans_le hjJ⟩ j hi hj y
    rw [hmdef]
    dsimp only
    rw [hRfun i hi]
    exact h
  have hlong : ∀ i < j.val, 2 * longLag (b (i+1)) ≤ j.val - (i+1) →
      m i ≤ Cl * b (i+1) ^ (-(A+3)) := by
    intro i hi hlag
    have h := (long s hs D (le2.trans hH) E hE z hz w ν hν ⟨i, hi.trans_le hjJ⟩ j hi hj
      hlag y).2
    rw [hmdef]
    dsimp only
    rw [hRfun i hi]
    exact h
  -- the first undoing of the cutoff
  set e : ℝ := 2 * (B * Real.exp (-c * s.β)) ^ (1 / (p : ℝ)) with hedef
  have he0 : 0 ≤ e := mul_nonneg zero_le_two
    (Real.rpow_nonneg (mul_nonneg hB.le (Real.exp_pos _).le) _)
  have hmeasq : ∀ x, Measurable (fun v : Run s true => (v.q x : Amb s.n)) := fun x =>
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp measurable_fst.fst)
  have hmeasv : ∀ x, Measurable (fun v : Run s true => (v.v 0 x : Amb s.n)) := fun x =>
    measurable_subtype_coe.comp
      ((measurable_pi_apply x).comp ((measurable_pi_apply _).comp measurable_fst.snd))
  have hdiff := CalScalarRelative.average_lp hs 0 j μ hp
    (fun v x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) he0 (fun x => by
      refine CalScalarRelative.memLp_euclidLp_sub_le μ hp (hmeasq x).aestronglyMeasurable
        (hmeasv x).aestronglyMeasurable (fun v => by simp) (fun v => by simp)
        (T := {v : Run s true | v.q x ≠ v.v 0 x}) ?_ (fun v hv => ?_)
        (mul_nonneg hB.le (Real.exp_pos _).le)
        (hmove s hs D ((le4.trans hH).trans hHβ) E hE w ν hν.1 x)
      · exact (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst.fst)
          ((measurable_pi_apply x).comp
            ((measurable_pi_apply _).comp measurable_fst.snd))).compl
      · exact congrArg Subtype.val (not_not.mp hv)) y
  have htotal := CalScalarRelative.lp_weighted_le μ hp (Finset.range j.val) R
    (fun v => Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y)
    (fun i => P i / P j.val) m (d := (P j.val)⁻¹) (e := e)
    (fun i hi => div_nonneg (hPpos i ((Finset.mem_range.mp hi).le.trans hjJ)).le
      (hPpos _ hjJ).le) (inv_nonneg.mpr (hPpos _ hjJ).le)
    (fun i hi => ⟨(hshort i (Finset.mem_range.mp hi)).1, le_rfl⟩) hdiff
  have heq : (fun v : Run s true => (calProduct s z j)⁻¹ • v.X hs j y - (v.v j y : Amb s.n)) =
      fun v => ∑ i ∈ Finset.range j.val, (P i / P j.val) • R i v + (P j.val)⁻¹ •
        Cal.average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y := by
    funext v
    exact CalScalarRelative.relative_eq hs z j (hPpos _ hjJ) v y (fun i => R i v)
      fun i hi => dite_eq_left (hi.trans_le hjJ)
  rw [heq]
  refine ⟨htotal.1, htotal.2.trans ?_⟩
  have h1 : ∑ i ∈ Finset.range j.val, (P i / P j.val) * m i ≤ C₁ * spinNoise (b j.val) :=
    hsum s.L hs.2.1 s.H hH2 s.J b hb1 hlow hup hstep j.val hjJ _ m
      (fun i hi => hquot i hi.le) (fun i _ => ENNReal.toReal_nonneg)
      (fun i hi => (hshort i hi).2) hlong
  have h2 : (P j.val)⁻¹ * e ≤ C₂ * spinNoise (b j.val) := by
    refine hinit s.β (b j.val) _ e hβ1 (hb1 _ hjJ) hbjβ he0 ?_ (le_of_eq ?_)
    · have h := hquot 0 (Nat.zero_le _)
      rw [hb0] at h
      simpa only [hPdef, Finset.range_zero, Finset.prod_empty, one_div] using h
    · have hexp : -c * s.β * (1 / (p : ℝ)) = -(c / p * s.β) := by ring
      rw [hedef, hCe, Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul, hexp, mul_assoc]
  rw [add_mul]
  exact add_le_add h1 h2

end SigmaModel
