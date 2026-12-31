module

public import SigmaModel.Proofs.Cal.ScalarBump.Alignment
public import SigmaModel.Statements.Cal.Bonds

/-!
# The scalar of one bump tends to one, for `CalScalarBump`

P2:L5115–5119. The ratio `λ` is evaluated on the run restarted from a constant field, where the
bond bounds and the controlled vector approximation apply.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

theorem integral_norm_eq_euclidLp {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (hf : AEStronglyMeasurable f μ) :
    ∫ ω, ‖f ω‖ ∂μ = euclidLp μ 1 f := by
  unfold euclidLp
  rw [integral_norm_eq_lintegral_enorm hf, ENNReal.coe_one, eLpNorm_one_eq_lintegral_enorm hf]

theorem integrable_norm_of_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → F} (hf : AEStronglyMeasurable f μ) {B : ℝ}
    (hB : ∀ ω, ‖f ω‖ ≤ B) : Integrable (fun ω => ‖f ω‖) μ :=
  (Integrable.of_bound hf B (ae_of_all _ hB)).norm

/-- A bump average of a field small in `L¹` at every site is small in `L¹`. -/
theorem integral_norm_bumpAverage_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)}
    (hik : i ≤ k) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → s.LevelSite true i → Amb s.n) (hf : ∀ x, Integrable (fun ω => f ω x) μ) {c : ℝ}
    (hc : ∀ x, ∫ ω, ‖f ω x‖ ∂μ ≤ c) (y : s.LevelSite true k) :
    ∫ ω, ‖bumpAverage s hs true r.φ i k (f ω) y‖ ∂μ ≤ c := by
  let := s.levelNeZero hs true i
  have hφ : IsBump r.φ := hr.2.2.2.1
  have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
  have hw := weight_nonneg hs r.φ hφ i k y
  have hint (x : s.LevelSite true i) :
      Integrable (fun ω => bumpWeight s hs true r.φ i k y x * ‖f ω x‖) μ :=
    ((hf x).norm).const_mul _
  have h1 : Integrable (fun ω => bumpAverage s hs true r.φ i k (f ω) y) μ := by
    unfold bumpAverage
    exact integrable_finsetSum _ fun x _ => (hf x).fun_smul (bumpWeight s hs true r.φ i k y x)
  calc ∫ ω, ‖bumpAverage s hs true r.φ i k (f ω) y‖ ∂μ
      ≤ ∫ ω, ∑ x, bumpWeight s hs true r.φ i k y x * ‖f ω x‖ ∂μ := by
        refine integral_mono h1.norm (integrable_finsetSum _ fun x _ => hint x) fun ω => ?_
        unfold bumpAverage
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw x)]
    _ = ∑ x, bumpWeight s hs true r.φ i k y x * ∫ ω, ‖f ω x‖ ∂μ := by
        rw [integral_finsetSum _ fun x _ => hint x]
        simp only [integral_const_mul]
    _ ≤ ∑ x, bumpWeight s hs true r.φ i k y x * c :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc x) (hw x)
    _ = c := by
        rw [← Finset.sum_mul, weight_sum hs r.φ hφ (legal hE) hL hik y, one_mul]

theorem measurable_val (j : Fin (s.J+1)) (x : s.LevelSite true j) :
    Measurable (fun z : Run s true => (z.v j x : Amb s.n)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply x).comp (measurable_v j))

theorem norm_val {n : ℕ} (x : Sph n) : ‖(x : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

theorem integrable_diff {μ : Measure (Run s true)} [IsFiniteMeasure μ] (j k : Fin (s.J+1))
    (x : s.LevelSite true j) (y : s.LevelSite true k) :
    Integrable (fun z => (z.v j x : Amb s.n) - (z.v k y : Amb s.n)) μ := by
  refine Integrable.of_bound ((measurable_val j x).sub (measurable_val k y)).aestronglyMeasurable
    2 (ae_of_all _ fun z => (norm_sub_le _ _).trans ?_)
  rw [norm_val, norm_val]
  norm_num

/-- Telescoping along the ancestors of one site. -/
theorem drift {μ : Measure (Run s true)} [IsFiniteMeasure μ] (i w : Fin (s.J+1)) (hiw : i ≤ w)
    {c : ℝ} (hstep : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ w →
      ∀ x : (s.grid hs true l).X, ∫ z, ‖(z.v l.castSucc x : Amb s.n) -
        (z.v l.succ ((s.grid hs true l).index x) : Amb s.n)‖ ∂μ ≤ c)
    (x : s.LevelSite true i) :
    ∫ z, ‖(z.v i x : Amb s.n) - (z.v w (Cal.ancestor s true i w x) : Amb s.n)‖ ∂μ ≤
      ((w.val - i.val : ℕ) : ℝ) * c := by
  have H : ∀ j (_ : i ≤ j), j ≤ w →
      ∫ z, ‖(z.v i x : Amb s.n) - (z.v j (Cal.ancestor s true i j x) : Amb s.n)‖ ∂μ ≤
        ((j.val - i.val : ℕ) : ℝ) * c := by
    refine level_induction (i := i) (P := fun j _ => j ≤ w →
      ∫ z, ‖(z.v i x : Amb s.n) - (z.v j (Cal.ancestor s true i j x) : Amb s.n)‖ ∂μ ≤
        ((j.val - i.val : ℕ) : ℝ) * c) ?_ ?_
    · intro _
      rw [anc_self hs, Nat.sub_self]
      simp
    intro k hik ih hkw
    have hk := ih ((Fin.castSucc_le_succ k).trans hkw)
    have hs' := hstep k hik hkw (Cal.ancestor s true i k.castSucc x)
    have hcount : ((k.succ.val - i.val : ℕ) : ℝ) = ((k.castSucc.val - i.val : ℕ) : ℝ) + 1 := by
      have h : i.val ≤ k.val := hik
      rw [Fin.val_succ, Fin.val_castSucc, Nat.sub_add_comm h, Nat.cast_add_one]
    rw [hcount, add_mul, one_mul, anc_succ hs k hik]
    have h1 := (integrable_diff (μ := μ) i k.castSucc x
      (Cal.ancestor s true i k.castSucc x)).norm
    have h2 := (integrable_diff (μ := μ) k.castSucc k.succ
      (Cal.ancestor s true i k.castSucc x)
      ((s.grid hs true k).index (Cal.ancestor s true i k.castSucc x))).norm
    refine le_trans ?_ (add_le_add hk hs')
    refine le_trans ?_ (integral_add h1 h2).le
    refine integral_mono ?_ (h1.add h2) fun z => norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact (integrable_diff (μ := μ) i k.succ x
      ((s.grid hs true k).index (Cal.ancestor s true i k.castSucc x))).norm
  exact H w hiw le_rfl

/-- The two conditional means at the constant field, from the bounds of the restarted run. -/
theorem ratio_bounds (hr : r.Valid) (hE : E.Valid r) {i w : Fin (s.J+1)} (hiw : i ≤ w)
    (x : s.LevelSite true w) {Cc Cb G : ℝ} (hCb : 0 ≤ Cb)
    (hctl : fieldLpLe (E.givenV w (constField w (north hs))) 1
      (fun z x => z.U D i x - (z.v i x : Amb s.n)) (Cc * spinNoise (D.b i.val)))
    (hbond : ∀ l : Fin (s.J+1), l ≤ w →
      bondLp true l hs (E.givenV w (constField w (north hs))) 1 ≤ Cb * spinNoise (D.b l.val) +
        (1/2 : ℝ)^(w.val-l.val) *
          bondLp true w hs (E.givenV w (constField w (north hs))) 1)
    (hdist : ∀ l : Fin s.J, l.succ ≤ w →
      fieldLpLe (E.givenV w (constField w (north hs))) 1
        (fun z (x : (s.grid hs true l).X) => (z.v l.castSucc x : Amb s.n) -
          (z.v l.succ ((s.grid hs true l).index x) : Amb s.n))
        (Cb * (spinNoise (D.b (l.val+1 : ℕ)) +
          bondLp true l.succ hs (E.givenV w (constField w (north hs))) 1)))
    (hG : ∀ l : Fin s.J, i ≤ l.castSucc → l.succ ≤ w → spinNoise (D.b (l.val+1 : ℕ)) ≤ G) :
    |⟪(north hs : Amb s.n), G0 E r i w x (constField w (north hs))⟫ -
        ⟪(north hs : Amb s.n), G1 E r i w x (constField w (north hs))⟫| ≤
          Cc * spinNoise (D.b i.val) ∧
      |⟪(north hs : Amb s.n), G1 E r i w x (constField w (north hs))⟫ - 1| ≤
        ((w.val - i.val : ℕ) : ℝ) * (Cb * (1 + Cb) * G) := by
  have hV := const_mem (hs := hs) (D := D) hr hE w (north hs)
  have hprob := givenV_prob hE w (constField w (north hs))
  have hae := givenV_ae hE w _ hV
  set μ := E.givenV w (constField w (north hs)) with hμ
  set e := (north hs : Amb s.n) with he
  have hen : ‖e‖ = 1 := norm_val _
  have hfv : Integrable (fun z : Run s true => fv hs r i w x (z.v i)) μ :=
    Integrable.of_bound ((continuous_fv i w x).measurable.comp
      (measurable_v i)).aestronglyMeasurable 1 (ae_of_all _ fun z => norm_fv_le hr hE hiw x _)
  have hfq : Integrable (fun z : Run s true => fq D r i w x z.q) μ :=
    Integrable.of_bound ((continuous_fq i w x).measurable.comp
      (measurable_field none)).aestronglyMeasurable (qBound D i)
      (ae_of_all _ fun z => norm_fq_le hr hE hiw x _)
  have hmU (y : s.LevelSite true i) : Measurable (fun z : Run s true => z.U D i y) := by
    have h : Continuous (fun q : Level s true 0 => (D.b i.val)^(-spinNu s.n 1) •
        (s.β ^ spinNu s.n 1 • average s hs true 0 i (fun z => (q z : Amb s.n)) y)) := by
      unfold Cal.average
      fun_prop
    exact h.measurable.comp (measurable_field none)
  have hUv (y : s.LevelSite true i) :
      Integrable (fun z : Run s true => z.U D i y - (z.v i y : Amb s.n)) μ := by
    refine Integrable.of_bound ((hmU y).sub (measurable_val i y)).aestronglyMeasurable
      (qBound D i + 1) (ae_of_all _ fun z => (norm_sub_le _ _).trans (add_le_add ?_
        (norm_val _).le))
    change ‖(D.b i.val)^(-spinNu s.n 1) •
      (s.β ^ spinNu s.n 1 • average s hs true 0 i (fun w => (z.q w : Amb s.n)) y)‖ ≤ _
    unfold qBound
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_average_le _ (fun z => (norm_val _).le) y)
  constructor
  · have hsub : G0 E r i w x (constField w (north hs)) - G1 E r i w x (constField w (north hs)) =
        ∫ z, bumpAverage s hs true r.φ i w (fun y => z.U D i y - (z.v i y : Amb s.n)) x ∂μ := by
      unfold G0 G1
      rw [← hμ, ← integral_sub hfq hfv]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change bumpAverage s hs true r.φ i w (fun y => z.U D i y) x -
        bumpAverage s hs true r.φ i w (fun y => (z.v i y : Amb s.n)) x = _
      unfold bumpAverage
      simp only [smul_sub, Finset.sum_sub_distrib]
    have h : ‖G0 E r i w x (constField w (north hs)) -
        G1 E r i w x (constField w (north hs))‖ ≤ Cc * spinNoise (D.b i.val) := by
      rw [hsub]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_norm_bumpAverage_le hr hE hiw _ hUv (fun y => ?_) x
      rw [integral_norm_eq_euclidLp (hUv y).aestronglyMeasurable]
      exact (hctl y).2
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hen, one_mul]
  have hzero : bondLp true w hs μ 1 ≤ 0 := by
    let := s.levelNeZero hs true w
    unfold bondLp
    refine ciSup_le fun b => ?_
    have h : (fun z : Run s true => chord (z.v w) b) =ᵐ[μ] fun _ => (0 : ℝ) := by
      refine hae.mono fun z hz => ?_
      simp only [hz.1, chord, constField, sub_self, norm_zero]
    unfold euclidLp
    rw [eLpNorm_congr_ae h]
    simp
  have hbondl (l : Fin (s.J+1)) (hl : l ≤ w) :
      bondLp true l hs μ 1 ≤ Cb * spinNoise (D.b l.val) := by
    have h := hbond l hl
    have h' : (1/2 : ℝ)^(w.val-l.val) * bondLp true w hs μ 1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hzero
    linarith
  have hstep (l : Fin s.J) (hil : i ≤ l.castSucc) (hlw : l.succ ≤ w) (y : (s.grid hs true l).X) :
      ∫ z, ‖(z.v l.castSucc y : Amb s.n) -
        (z.v l.succ ((s.grid hs true l).index y) : Amb s.n)‖ ∂μ ≤ Cb * (1 + Cb) * G := by
    have h := (hdist l hlw y).2
    refine (integral_norm_eq_euclidLp
      (integrable_diff (μ := μ) l.castSucc l.succ y _).aestronglyMeasurable).trans_le
      (h.trans ?_)
    have h1 := hbondl l.succ hlw
    have h2 : D.b l.succ.val = D.b (l.val+1 : ℕ) := by
      rw [Fin.val_succ]
    rw [h2] at h1
    have h3 := hG l hil hlw
    have h4 : 0 ≤ spinNoise (D.b (l.val+1 : ℕ)) := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc Cb * (spinNoise (D.b (l.val+1 : ℕ)) + bondLp true l.succ hs μ 1)
        ≤ Cb * ((1 + Cb) * spinNoise (D.b (l.val+1 : ℕ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hCb
      _ ≤ Cb * ((1 + Cb) * G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) hCb
      _ = Cb * (1 + Cb) * G := by ring
  have hone : ∫ z, ⟪e, fv hs r i w x (z.v i)⟫ ∂μ = ⟪e, G1 E r i w x (constField w (north hs))⟫ :=
    integral_inner hfv e
  have hφ : IsBump r.φ := hr.2.2.2.1
  have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
  let := s.levelNeZero hs true i
  have hsum := weight_sum hs r.φ hφ (legal hE) hL hiw x
  have hrew : ∀ᵐ z ∂μ, fv hs r i w x (z.v i) - e = bumpAverage s hs true r.φ i w
      (fun y => (z.v i y : Amb s.n) - (z.v w (Cal.ancestor s true i w y) : Amb s.n)) x := by
    refine hae.mono fun z hz => ?_
    unfold fv bumpAverage
    simp only [hz.1, constField, ← he, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      one_smul]
  have h : ‖G1 E r i w x (constField w (north hs)) - e‖ ≤
      ((w.val - i.val : ℕ) : ℝ) * (Cb * (1 + Cb) * G) := by
    have h1 : G1 E r i w x (constField w (north hs)) - e =
        ∫ z, (fv hs r i w x (z.v i) - e) ∂μ := by
      rw [integral_sub hfv (integrable_const _), integral_const, probReal_univ, one_smul]
      rfl
    rw [h1, integral_congr_ae hrew]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_norm_bumpAverage_le hr hE hiw _
      (fun y => integrable_diff (μ := μ) i w y _) (fun y => drift i w hiw hstep y) x
  have h2 : ⟪e, G1 E r i w x (constField w (north hs))⟫ - 1 =
      ⟪e, G1 E r i w x (constField w (north hs)) - e⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hen, one_pow]
  rw [h2]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rwa [hen, one_mul]

end SigmaModel.CalScalarBump
