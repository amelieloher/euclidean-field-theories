module

public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Proofs.Cal.TestsLimit.Geometry
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Grad.HistoryCoupling.Undo

/-!
# One site of the posterior, for `CalTestsLimit` (P2:L5174–5188)

The appended reverse kernel moves a given spin with probability at most `B e^{-c b}`
(`l.hist.inverse`). The posterior mean of a block average of the microscopic spins depends only
locally on the field of its own level (`p.cal.posterior`), and the posterior given the appended
observation is its mean over the appended reverse kernel.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal Hist

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)}

/-- At every supported output of the appended cutoff, its reverse kernel moves a given spin with
probability at most `B e^{-c b}`. -/
theorem appended_move (r : Cal.Rules) (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Reference D true), E.Valid r →
    ∀ i : Fin (s.J+1), b₀ ≤ D.b i.val →
    ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ x : s.LevelSite true i,
      E.appendReverse i V {V' | V' x ≠ V x} ≤
        ENNReal.ofReal (B * Real.exp (-c * D.b i.val)) := by
  have hrv := hr
  obtain ⟨hn3, -, -, -, htv, -, -, -, -, -, -, ha₂, -, -, -, -, -, hα, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hCm, hcD, hcP, -⟩ := hrv
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = r.n := ⟨_, rfl⟩
  have hn3' : 3 ≤ n := hn ▸ hn3
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmom⟩ :=
    HistoryMoments.proof n hn3' r.α hα r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCm hcD hcP 1 le_rfl
  refine ⟨B, c, b₀, hB, hc, hb₀, fun s hs D E hE i hb V hV x => ?_⟩
  have hsn : s.n = n := hE.1.1.trans hn.symm
  subst hsn
  have : NeZero (s.sideAt true i) := s.levelNeZero hs true i
  let := (E.appended i).order
  have happ := hE.2.1.2 i
  have hp := happ.1
  have hsm := happ.2.1
  have hterm := happ.2.2.2.1
  have hdb : (E.appended i).data.b = D.b i.val := happ.2.2.2.2.1
  obtain ⟨rad, hstage⟩ := happ.2.2.2.2.2
  have hR : 3 ≤ s.sideAt true i.val := hs.2.2.2.2.2.2.2.2.1 true i.val (by omega)
  have hmesh : s.mesh = r.t.mesh := hE.1.2.2.1
  have hmesh0 : 0 < s.mesh := by
    have h2 : 2 ≤ r.t.mesh := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hτ : 0 < r.t.τ := htv.2.2.2.2.1
  have hchart : spinState V ∈ (E.appended i).data.chart := by
    rw [hterm.2.2.1]
    have h := ((hE.1.2.2.2.2.2.2.2.2.2.2.2.1 true i).2.2 V
      (CalReverseMGF.chord_le_of_mem_outputSupport ha₂ hmesh0 r.cut hV)).2
    intro e
    exact (h e).trans_le (by linarith)
  have hN := HistoryNormalisation.proof s.n hn3' r.Cmove r.Pmove r.cDrop r.cPath hCm hcD hcP
    _ hR _ _ _ (E.appended i).data hp hsm ∅ MeasurableSet.empty
  obtain ⟨-, -, -, hundo, -, hall⟩ := hN
  obtain ⟨-, -, hprob, hact⟩ := hall (spinState V) hchart
  have := hprob
  have hm : Measurable (((E.appended i).data.weights ∅).undo (spinState V)) :=
    hundo.of_uncurry_left
  have hset : MeasurableSet {V' : Config (s.LevelSite true i) s.n | V' x ≠ V x} :=
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
  have hmove := GradHistoryCoupling.measure_moved_le hp (spinState V) hact x
  have hbound := hmom _ hR _ _ _ (E.appended i).data (by rw [hdb]; exact hb) hp hsm
    hstage.incoming ∅ MeasurableSet.empty (spinState V) hchart ((E.appended i).data.block x)
  rw [hE.2.2.2.2.1.2.2.1 i V hV, ← hdb]
  refine le_trans (le_of_eq ?_) (hmove.trans (ENNReal.ofReal_le_ofReal hbound))
  exact Measure.map_apply hm hset

/-! ### The posterior mean -/

/-- The microscopic block average of level `i`, as a function of the microscopic field. -/
private noncomputable def blockSpin (hs : s.Valid) (i : Fin (s.J+1)) (y : s.LevelSite true i)
    (q : Level s true 0) : Amb s.n :=
  s.β ^ spinNu s.n 1 • Cal.average s hs true 0 i (fun x => (q x : Amb s.n)) y

private theorem measurable_blockSpin (i : Fin (s.J+1)) (y : s.LevelSite true i) :
    Measurable (blockSpin hs i y) := by
  have _ := s.levelNeZero hs true 0
  refine Continuous.measurable ?_
  unfold blockSpin Cal.average
  dsimp only
  fun_prop

theorem measurable_X (i : Fin (s.J+1)) (y : s.LevelSite true i) :
    Measurable fun z : Run s true => z.X hs i y :=
  (measurable_blockSpin (hs := hs) i y).comp (measurable_fst.comp measurable_fst)

theorem norm_X_le (i : Fin (s.J+1)) (y : s.LevelSite true i) (z : Run s true) :
    ‖z.X hs i y‖ ≤ |s.β ^ spinNu s.n 1| := by
  unfold Run.X
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine average_norm_le (Fin.zero_le i) _ _ fun x _ => ?_
  exact (mem_sphere_zero_iff_norm.mp (z.q x).2).le

theorem integrable_X (μ : Measure (Run s true)) [IsFiniteMeasure μ] (i : Fin (s.J+1))
    (y : s.LevelSite true i) : Integrable (fun z : Run s true => z.X hs i y) μ :=
  Integrable.of_bound (measurable_X i y).aestronglyMeasurable _
    (ae_of_all _ fun z => norm_X_le i y z)

theorem stronglyMeasurable_meanX [IsMarkovKernel (E.givenV i)] (j : Fin (s.J+1))
    (x : s.LevelSite true j) : StronglyMeasurable fun V => E.meanX i j V x :=
  (measurable_X j x).stronglyMeasurable.integral_kernel (κ := E.givenV i)

theorem norm_meanX_le [IsMarkovKernel (E.givenV i)] (j : Fin (s.J+1))
    (x : s.LevelSite true j) (V : Level s true i) :
    ‖E.meanX i j V x‖ ≤ |s.β ^ spinNu s.n 1| := by
  refine (norm_integral_le_of_norm_le_const (μ := E.givenV i V)
    (ae_of_all _ fun z => norm_X_le j x z)).trans ?_
  rw [probReal_univ, mul_one]

/-- The posterior mean of a coarser block average is the average of the posterior means. -/
theorem meanX_blocks [IsMarkovKernel (E.givenV i)] {j : Fin (s.J+1)} (hij : i ≤ j)
    (x : s.LevelSite true j) (V : Level s true i) :
    E.meanX i j V x = Cal.average s hs true i j (fun y => E.meanX i i V y) x := by
  have h : ∀ z : Run s true,
      z.X hs j x = Cal.average s hs true i j (fun y => z.X hs i y) x := by
    intro z
    unfold Run.X
    rw [average_blocks (Fin.zero_le i) hij]
    unfold Cal.average
    dsimp only
    rw [← Finset.smul_sum, smul_comm]
  unfold Reference.meanX
  simp only [h]
  unfold Cal.average
  dsimp only
  rw [integral_smul, integral_finsetSum _ fun y _ => integrable_X _ i y]

theorem integrable_meanX [IsMarkovKernel (E.givenV i)] (ν : Measure (Level s true i))
    [IsFiniteMeasure ν] (j : Fin (s.J+1)) (x : s.LevelSite true j) :
    Integrable (fun V => E.meanX i j V x) ν :=
  Integrable.of_bound (stronglyMeasurable_meanX j x).aestronglyMeasurable _
    (ae_of_all _ fun V => norm_meanX_le j x V)

/-- The posterior given the appended observation of a coarser block is the average. -/
theorem Y_blocks [IsMarkovKernel (E.givenV i)] [IsMarkovKernel (E.appendReverse i)]
    {j : Fin (s.J+1)} (hij : i ≤ j) (x : s.LevelSite true j) (M : Level s true i) :
    E.Y i j M x = Cal.average s hs true i j (fun y => E.Y i i M y) x := by
  unfold Reference.Y
  simp only [meanX_blocks hij]
  unfold Cal.average
  dsimp only
  rw [integral_smul, integral_finsetSum _ fun y _ => integrable_meanX _ i y]

/-! ### Locality of the posterior mean of one block -/

private theorem norm_le_sum_coord {n : ℕ} (v : Amb n) : ‖v‖ ≤ ∑ a : Fin n, |v a| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 a, mul_one, Real.norm_eq_abs,
    EuclideanSpace.basisFun_repr]

private theorem coord_le_norm {n : ℕ} (v : Amb n) (a : Fin n) : |v a| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v a

/-- A fourth moment bound for a block average bounds its posterior mean. -/
theorem norm_meanX_le_moment [IsMarkovKernel (E.givenV i)] (y : s.LevelSite true i)
    (V : Level s true i) {N : ℝ}
    (hmom : fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N) :
    ‖E.meanX i i V y‖ ≤ N := by
  have hmem : MemLp (fun z : Run s true => z.X hs i y) 4 (E.givenV i V) := (hmom y).1
  have hle : (eLpNorm (fun z : Run s true => z.X hs i y) 4 (E.givenV i V)).toReal ≤ N :=
    (hmom y).2
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hmem.aestronglyMeasurable]
  refine le_trans (ENNReal.toReal_mono hmem.eLpNorm_ne_top ?_) hle
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- Locality of the posterior mean of one block average, from the agreement estimate for tests
with a fourth moment at most one. -/
theorem norm_meanX_sub_le [IsMarkovKernel (E.givenV i)] (y : s.LevelSite true i)
    (V V' : Level s true i) {N δ : ℝ} (hN : 0 < N) (R : ℕ)
    (hmom : ∀ W ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i W) 4 (fun z x => z.X hs i x) N)
    (hag : letI := s.levelNeZero hs true i
      ∀ f : Level s true (Target.level (s := s) none) → ℝ,
      LocalTest hs true i {y} none f → FourthBound r E false i none f →
      Set.EqOn V V' (Compact.neighbourhood {y} R) →
      |(∫ z, f (Target.field none z) ∂E.reverseRun false i V) -
        ∫ z, f (Target.field none z) ∂E.reverseRun false i V'| ≤ δ)
    (heq : letI := s.levelNeZero hs true i
      Set.EqOn V V' (Compact.neighbourhood {y} R)) :
    ‖E.meanX i i V y - E.meanX i i V' y‖ ≤ s.n * (N * δ) := by
  have _ := s.levelNeZero hs true i
  have _ := s.levelNeZero hs true 0
  have hcoord : ∀ a : Fin s.n, |(E.meanX i i V y - E.meanX i i V' y) a| ≤ N * δ := by
    intro a
    set f : Level s true 0 → ℝ := fun q => blockSpin hs i y q a / N with hf
    have hfm : Measurable f := by
      have h : Measurable fun v : Amb s.n => v a :=
        (PiLp.continuous_apply 2 (fun _ : Fin s.n => ℝ) a).measurable
      exact (h.comp (measurable_blockSpin i y)).div_const N
    have hfX : ∀ z : Run s true, f z.q = (z.X hs i y) a / N := fun z => rfl
    have hloc : LocalTest hs true i {y} none f := by
      refine ⟨hfm, fun q q' h => ?_⟩
      have h' : Cal.average s hs true 0 i (fun x => (q x : Amb s.n)) y =
          Cal.average s hs true 0 i (fun x => (q' x : Amb s.n)) y := by
        unfold Cal.average
        dsimp only
        exact congrArg _ (Finset.sum_congr rfl fun x hx => congrArg Subtype.val (h hx))
      simp only [hf, blockSpin, h']
    have hfour : FourthBound r E false i none f := by
      intro W hW
      change MemLp (fun z : Run s true => f z.q) 4 (E.givenV i W) ∧
        (eLpNorm (fun z : Run s true => f z.q) 4 (E.givenV i W)).toReal ≤ 1
      obtain ⟨hmem, hle⟩ := hmom W hW y
      change (eLpNorm (fun z : Run s true => z.X hs i y) 4 (E.givenV i W)).toReal ≤ N at hle
      have hmem4 : MemLp (fun z : Run s true => z.X hs i y) 4 (E.givenV i W) := hmem
      have hfmz : AEStronglyMeasurable (fun z : Run s true => f z.q) (E.givenV i W) :=
        (hfm.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
      have hbd : ∀ᵐ z ∂E.givenV i W, ‖f z.q‖ ≤ N⁻¹ * ‖z.X hs i y‖ := by
        refine ae_of_all _ fun z => ?_
        rw [hfX, Real.norm_eq_abs, abs_div, abs_of_pos hN, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (coord_le_norm _ a) hN.le
      refine ⟨hmem4.of_le_mul hfmz hbd, ?_⟩
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfmz hbd 4
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hmem4.eLpNorm_ne_top) h).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hN.le), inv_mul_le_iff₀ hN,
        mul_one]
      exact hle
    have h := hag f hloc hfour heq
    change |(∫ z, f z.q ∂E.givenV i V) - ∫ z, f z.q ∂E.givenV i V'| ≤ δ at h
    have hint : ∀ W : Level s true i,
        (E.meanX i i W y) a = N * ∫ z, f z.q ∂E.givenV i W := by
      intro W
      have e := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm
        (integrable_X (hs := hs) (E.givenV i W) i y)
      change (∫ z, (z.X hs i y) a ∂E.givenV i W) = (E.meanX i i W y) a at e
      rw [← e, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (z.X hs i y) a = N * f z.q
      rw [hfX]
      field_simp
    rw [PiLp.sub_apply, hint, hint, ← mul_sub, abs_mul, abs_of_pos hN]
    exact mul_le_mul_of_nonneg_left h hN.le
  refine (norm_le_sum_coord _).trans ((Finset.sum_le_sum fun a _ => hcoord a).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The posterior mean at a supported field against the posterior given an appended output: the
locality error, and twice the bound of the mean on the two events that a spin moved near `y`. -/
theorem norm_meanX_sub_Y_le [IsMarkovKernel (E.givenV i)] [IsMarkovKernel (E.appendReverse i)]
    (y : s.LevelSite true i) (v M : Level s true i) (hv : v ∈ levelSupport D r.t true i)
    (hsupp : E.appendReverse i M (levelSupport D r.t true i)ᶜ = 0)
    {N η p : ℝ} (hN : 0 ≤ N) (hη : 0 ≤ η) (hp : 0 ≤ p)
    (R : ℕ) (A : Finset (s.LevelSite true i)) (hA : A.card ≤ (2*R+1)^2)
    (hbd : ∀ V ∈ levelSupport D r.t true i, ‖E.meanX i i V y‖ ≤ N)
    (hag : ∀ V ∈ levelSupport D r.t true i, Set.EqOn v V A →
      ‖E.meanX i i v y - E.meanX i i V y‖ ≤ η)
    (hmove : ∀ x, E.appendReverse i M {V | V x ≠ M x} ≤ ENNReal.ofReal p)
    (bad : ℝ) (hbad0 : 0 ≤ bad) (hbad : ¬ Set.EqOn v M A → bad = 1) :
    ‖E.meanX i i v y - E.Y i i M y‖ ≤ η + 2*N*bad + 2*N*((2*R+1 : ℝ)^2*p) := by
  classical
  set κ : Measure (Level s true i) := E.appendReverse i M with hκ
  have hset : ∀ x, MeasurableSet {V : Level s true i | V x ≠ M x} := fun x =>
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
  set g : Level s true i → ℝ := fun V =>
    η + 2*N*bad + 2*N*∑ x ∈ A, {V : Level s true i | V x ≠ M x}.indicator (fun _ => (1 : ℝ)) V
    with hg
  have hind : ∀ x ∈ A, Integrable
      (({V : Level s true i | V x ≠ M x}).indicator fun _ => (1 : ℝ)) κ := fun x _ =>
    (integrable_const (1 : ℝ)).indicator (hset x)
  have hgi : Integrable g κ :=
    (integrable_const _).add ((integrable_finsetSum A hind).const_mul (2*N))
  have hdiff : E.meanX i i v y - E.Y i i M y =
      ∫ V, (E.meanX i i v y - E.meanX i i V y) ∂κ := by
    rw [integral_sub (integrable_const _) (integrable_meanX _ i y), integral_const,
      probReal_univ, one_smul]
    rfl
  have hae : ∀ᵐ V ∂κ, ‖E.meanX i i v y - E.meanX i i V y‖ ≤ g V := by
    have hs' : ∀ᵐ V ∂κ, V ∈ levelSupport D r.t true i := mem_ae_iff.2 hsupp
    filter_upwards [hs'] with V hV
    have hsum0 : 0 ≤ ∑ x ∈ A,
        {V : Level s true i | V x ≠ M x}.indicator (fun _ => (1 : ℝ)) V :=
      Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : ‖E.meanX i i v y - E.meanX i i V y‖ ≤ 2*N := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hbd v hv, hbd V hV]
    by_cases h1 : Set.EqOn v M A
    · by_cases h3 : Set.EqOn V M A
      · refine (hag V hV (h1.trans h3.symm)).trans ?_
        simp only [hg]
        have := mul_nonneg (mul_nonneg zero_le_two hN) hbad0
        have := mul_nonneg (mul_nonneg zero_le_two hN) hsum0
        linarith
      · obtain ⟨x, hx, hne⟩ : ∃ x ∈ A, V x ≠ M x := by
          by_contra h
          exact h3 fun x hx => not_not.1 fun hne => h ⟨x, hx, hne⟩
        have hone : (1 : ℝ) ≤ ∑ x ∈ A,
            {V : Level s true i | V x ≠ M x}.indicator (fun _ => (1 : ℝ)) V := by
          refine le_trans ?_ (Finset.single_le_sum
            (fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hx)
          rw [Set.indicator_of_mem (show V ∈ {V : Level s true i | V x ≠ M x} from hne)]
        refine h2.trans ?_
        simp only [hg]
        have := mul_nonneg (mul_nonneg zero_le_two hN) hbad0
        have := mul_le_mul_of_nonneg_left hone (mul_nonneg zero_le_two hN)
        linarith
    · refine h2.trans ?_
      simp only [hg, hbad h1]
      have := mul_nonneg (mul_nonneg zero_le_two hN) hsum0
      linarith
  rw [hdiff]
  refine (norm_integral_le_of_norm_le hgi hae).trans ?_
  have hint : ∫ V, g V ∂κ = η + 2*N*bad + 2*N*∑ x ∈ A, κ.real {V | V x ≠ M x} := by
    rw [hg, integral_add (integrable_const _) ((integrable_finsetSum A hind).const_mul (2*N)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_finsetSum A hind]
    congr 2
    exact Finset.sum_congr rfl fun x _ => integral_indicator_one (hset x)
  rw [hint]
  have hsum : ∑ x ∈ A, κ.real {V | V x ≠ M x} ≤ (2*R+1 : ℝ)^2*p := by
    refine (Finset.sum_le_card_nsmul A _ p fun x _ => ?_).trans ?_
    · exact ENNReal.toReal_le_of_le_ofReal hp (hmove x)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp
      exact_mod_cast hA
  have := mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two hN)
  linarith

end SigmaModel.CalTestsLimit
