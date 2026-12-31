module

public import SigmaModel.Proofs.Cal.ScalarBump.Laws

/-!
# The two conditional observables of the scalar ratio

For `CalScalarBump`; P2:L4988–4991 and P2:L5113–5124: the bump averages on level `k` of the
normalised block spin and of the field of level `i`, their recursion through the reverse steps
and their transformation under the symmetries.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- The bump average on level `k` of the normalised block spin of level `i`. -/
@[expose] noncomputable def fq (D : Chain s hs) (r : Rules) (i k : Fin (s.J+1))
    (x : s.LevelSite true k) (q : Level s true 0) : Amb s.n :=
  bumpAverage s hs true r.φ i k (fun y => (D.b i.val)^(-spinNu s.n 1) •
    (s.β ^ spinNu s.n 1 •
      average s hs true 0 i (fun z => (q z : Amb s.n)) y)) x

/-- The bump average on level `k` of the field of level `i`. -/
@[expose] noncomputable def fv (hs : s.Valid) (r : Rules) (i k : Fin (s.J+1))
    (x : s.LevelSite true k) (v : Level s true i) : Amb s.n :=
  bumpAverage s hs true r.φ i k (fun y => (v y : Amb s.n)) x

/-- The bound of the normalised block spin, not uniform in the schedule. -/
@[expose] noncomputable def qBound (D : Chain s hs) (i : Fin (s.J+1)) : ℝ :=
  ‖(D.b i.val)^(-spinNu s.n 1)‖ * ‖s.β ^ spinNu s.n 1‖

theorem legal (hE : E.Valid r) : ∀ k : Fin s.J, (s.grid hs true k).Legal :=
  fun k => grid_legal hE k

theorem norm_bumpAverage_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : s.LevelSite true i → F) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (y : s.LevelSite true k) :
    ‖bumpAverage s hs true r.φ i k f y‖ ≤ B := by
  let := s.levelNeZero hs true i
  have hφ : IsBump r.φ := hr.2.2.2.1
  have hL : 10 ≤ s.L := by rw [hE.1.2.1]; exact hr.2.1
  unfold bumpAverage
  calc ‖∑ x, bumpWeight s hs true r.φ i k y x • f x‖
      ≤ ∑ x, bumpWeight s hs true r.φ i k y x * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        have h := weight_nonneg hs r.φ hφ i k y x
        rw [norm_smul, Real.norm_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (hf x) h
    _ = B := by
        rw [← Finset.sum_mul, weight_sum hs r.φ hφ (legal hE) hL hik y, one_mul]

theorem norm_average_le {i j : Fin (s.J+1)} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : s.LevelSite true i → F) (hf : ∀ x, ‖f x‖ ≤ 1)
    (y : s.LevelSite true j) : ‖average s hs true i j f y‖ ≤ 1 := by
  unfold Cal.average
  set A := descendants s hs true i j {y}
  change ‖(A.card : ℝ)⁻¹ • ∑ x ∈ A, f x‖ ≤ 1
  have h : ‖∑ x ∈ A, f x‖ ≤ (A.card : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hf x).trans ?_)
    simp
  rw [norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · simp [h0]
  · calc (A.card : ℝ)⁻¹ * ‖∑ x ∈ A, f x‖ ≤ (A.card : ℝ)⁻¹ * A.card :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by exact_mod_cast h0.ne')

theorem norm_fq_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    (x : s.LevelSite true k) (q : Level s true 0) : ‖fq D r i k x q‖ ≤ qBound D i := by
  refine norm_bumpAverage_le hr hE hik _ (fun y => ?_) x
  unfold qBound
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine mul_le_of_le_one_right (norm_nonneg _) (norm_average_le _ (fun z => ?_) y)
  exact (mem_sphere_zero_iff_norm.1 (q z).2).le

theorem norm_fv_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    (x : s.LevelSite true k) (v : Level s true i) : ‖fv hs r i k x v‖ ≤ 1 :=
  norm_bumpAverage_le hr hE hik _ (fun y => (mem_sphere_zero_iff_norm.1 (v y).2).le) x

theorem continuous_fq (i k : Fin (s.J+1)) (x : s.LevelSite true k) :
    Continuous (fq D r i k x) := by
  unfold fq bumpAverage Cal.average
  fun_prop

theorem continuous_fv (i k : Fin (s.J+1)) (x : s.LevelSite true k) :
    Continuous (fv hs r i k x) := by
  unfold fv bumpAverage
  fun_prop

/-- The conditional mean on level `k` of the averaged block spin. -/
@[expose] noncomputable def G0 (E : Reference D true) (r : Rules) (i k : Fin (s.J+1))
    (x : s.LevelSite true k) (W : Level s true k) : Amb s.n :=
  ∫ z, fq D r i k x z.q ∂E.givenV k W

/-- The conditional mean on level `k` of the averaged field of level `i`. -/
@[expose] noncomputable def G1 (E : Reference D true) (r : Rules) (i k : Fin (s.J+1))
    (x : s.LevelSite true k) (W : Level s true k) : Amb s.n :=
  ∫ z, fv hs r i k x (z.v i) ∂E.givenV k W

theorem measurable_G0 (i k : Fin (s.J+1)) (x : s.LevelSite true k) :
    Measurable (G0 E r i k x) := by
  have h : Measurable (fun z : Run s true => fq D r i k x z.q) :=
    (continuous_fq i k x).measurable.comp (measurable_field none)
  exact (StronglyMeasurable.integral_kernel (κ := E.givenV k) h.stronglyMeasurable).measurable

theorem measurable_G1 (i k : Fin (s.J+1)) (x : s.LevelSite true k) :
    Measurable (G1 E r i k x) := by
  have h : Measurable (fun z : Run s true => fv hs r i k x (z.v i)) :=
    (continuous_fv i k x).measurable.comp (measurable_v i)
  exact (StronglyMeasurable.integral_kernel (κ := E.givenV k) h.stronglyMeasurable).measurable

theorem integral_kernel_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : β → Amb s.n} (hm : Measurable h) {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B) :
    ∫ q, h q ∂(μ.bind κ) = ∫ a, ∫ q, h q ∂κ a ∂μ := by
  have : IsProbabilityMeasure ((κ ∘ₖ Kernel.const Unit μ) ()) := inferInstance
  exact Kernel.integral_comp (η := κ) (κ := Kernel.const Unit μ) (a := ())
    (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB))

theorem integral_bumpAverage {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {i k : Fin (s.J+1)} (f : s.LevelSite true i → α → Amb s.n) (hf : ∀ x, Integrable (f x) μ)
    (y : s.LevelSite true k) :
    ∫ a, bumpAverage s hs true r.φ i k (fun x => f x a) y ∂μ =
      bumpAverage s hs true r.φ i k (fun x => ∫ a, f x a ∂μ) y := by
  let := s.levelNeZero hs true i
  unfold bumpAverage
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · exact fun x _ => (hf x).smul (bumpWeight s hs true r.φ i k y x)

/-- One reverse step for a bounded test of a finer field. -/
theorem integral_field_step (hE : E.Valid r) (k : Fin s.J) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) (jt : Target s) (hj : jt.level ≤ k.castSucc)
    (h : Level s true jt.level → Amb s.n) (hm : Measurable h) {B : ℝ} (hB : ∀ q, ‖h q‖ ≤ B) :
    ∫ z, h (jt.field z) ∂E.givenV k.succ V =
      ∫ W, ∫ z, h (jt.field z) ∂E.givenV k.castSucc W ∂E.reverse.steps k V := by
  have hf := measurable_field (s := s) jt
  have hM : IsMarkovKernel (E.givenV k.castSucc) := hE.2.2.2.1.2.2.2.2.2.2.1 _
  have hκ : IsMarkovKernel ((E.givenV k.castSucc).map jt.field) :=
    Kernel.IsMarkovKernel.map _ hf
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Level s true k.castSucc), μ = E.reverse.steps k V :=
    ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := hμ ▸ steps_prob hE k V
  have h1 : (E.givenV k.succ V).map jt.field =
      μ.bind ((E.givenV k.castSucc).map jt.field) := by
    refine (law_field hE k V hV jt hj).trans ?_
    rw [hμ]
    congr 1
    funext W
    exact (Kernel.map_apply _ hf W).symm
  have h2 : ∫ z, h (jt.field z) ∂E.givenV k.succ V =
      ∫ W, ∫ z, h (jt.field z) ∂E.givenV k.castSucc W ∂μ := by
    rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable, h1,
      integral_kernel_bind _ _ hm hB]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    change ∫ q, h q ∂((E.givenV k.castSucc).map jt.field) W = _
    rw [Kernel.map_apply _ hf W, integral_map hf.aemeasurable hm.aestronglyMeasurable]
  rw [h2, hμ]
  rfl

theorem integrable_G {k : Fin (s.J+1)} {G : Level s true k → Amb s.n} (hm : Measurable G)
    {B : ℝ} (hB : ∀ W, ‖G W‖ ≤ B) (μ : Measure (Level s true k)) [IsFiniteMeasure μ] :
    Integrable G μ :=
  Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)

theorem norm_G0_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    (x : s.LevelSite true k) (W : Level s true k) : ‖G0 E r i k x W‖ ≤ qBound D i := by
  have := givenV_prob hE k W
  have h := norm_integral_le_of_norm_le_const (μ := E.givenV k W)
    (ae_of_all _ fun z : Run s true => norm_fq_le (D := D) hr hE hik x z.q)
  simpa [G0] using h

theorem norm_G1_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    (x : s.LevelSite true k) (W : Level s true k) : ‖G1 E r i k x W‖ ≤ 1 := by
  have := givenV_prob hE k W
  have h := norm_integral_le_of_norm_le_const (μ := E.givenV k W)
    (ae_of_all _ fun z : Run s true => norm_fv_le (hs := hs) hr hE hik x (z.v i))
  simpa [G1] using h

/-- The one-step recursion of an observable which averages correctly. -/
theorem obs_step (hE : E.Valid r) (k : Fin s.J) (jt : Target s) (hj : jt.level ≤ k.castSucc)
    (f : (m : Fin (s.J+1)) → s.LevelSite true m → Level s true jt.level → Amb s.n)
    (hm : ∀ m x, Measurable (f m x)) {B : ℝ} (hB : ∀ x q, ‖f k.castSucc x q‖ ≤ B)
    (hB' : ∀ x q, ‖f k.succ x q‖ ≤ B)
    (hav : ∀ y q, f k.succ y q =
      bumpAverage s hs true r.φ k.castSucc k.succ (fun x => f k.castSucc x q) y)
    (V : Level s true k.succ) (hV : V ∈ levelSupport D r.t true k.succ)
    (y : s.LevelSite true k.succ) :
    ∫ z, f k.succ y (jt.field z) ∂E.givenV k.succ V =
      bumpAverage s hs true r.φ k.castSucc k.succ
        (fun x => ∫ W, ∫ z, f k.castSucc x (jt.field z) ∂E.givenV k.castSucc W
          ∂E.reverse.steps k V) y := by
  have hf := measurable_field (s := s) jt
  rw [integral_field_step hE k V hV jt hj _ (hm _ y) (hB' y)]
  have h1 (W : Level s true k.castSucc) :
      ∫ z, f k.succ y (jt.field z) ∂E.givenV k.castSucc W =
        bumpAverage s hs true r.φ k.castSucc k.succ
          (fun x => ∫ z, f k.castSucc x (jt.field z) ∂E.givenV k.castSucc W) y := by
    have := givenV_prob hE k.castSucc W
    simp only [hav]
    exact integral_bumpAverage _ _ (fun x => Integrable.of_bound
      ((hm _ x).comp hf).aestronglyMeasurable B (ae_of_all _ fun z => hB x _)) y
  refine (integral_congr_ae (ae_of_all _ h1)).trans ?_
  have hmG (x : s.LevelSite true k.castSucc) :
      Measurable (fun W => ∫ z, f k.castSucc x (jt.field z) ∂E.givenV k.castSucc W) :=
    (StronglyMeasurable.integral_kernel (κ := E.givenV k.castSucc)
      ((hm _ x).comp hf).stronglyMeasurable).measurable
  have hbG (x : s.LevelSite true k.castSucc) (W : Level s true k.castSucc) :
      ‖∫ z, f k.castSucc x (jt.field z) ∂E.givenV k.castSucc W‖ ≤ B := by
    have := givenV_prob hE k.castSucc W
    have h := norm_integral_le_of_norm_le_const (μ := E.givenV k.castSucc W)
      (ae_of_all _ fun z : Run s true => hB x (jt.field z))
    simpa using h
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Level s true k.castSucc), μ = E.reverse.steps k V :=
    ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := hμ ▸ steps_prob hE k V
  have h := integral_bumpAverage (hs := hs) (r := r) μ
    (fun x W => ∫ z, f k.castSucc x (jt.field z) ∂E.givenV k.castSucc W)
    (fun x => Integrable.of_bound (hmG x).aestronglyMeasurable B (ae_of_all _ (hbG x))) y
  rw [hμ] at h
  exact h

theorem fq_step (i : Fin (s.J+1)) (k : Fin s.J) (hik : i ≤ k.castSucc)
    (y : s.LevelSite true k.succ) (q : Level s true 0) :
    fq D r i k.succ y q = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => fq D r i k.castSucc x q) y :=
  (average_comp hs r.φ hik (Fin.castSucc_le_succ k) _ y).symm

theorem fv_step (i : Fin (s.J+1)) (k : Fin s.J) (hik : i ≤ k.castSucc)
    (y : s.LevelSite true k.succ) (v : Level s true i) :
    fv hs r i k.succ y v = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => fv hs r i k.castSucc x v) y :=
  (average_comp hs r.φ hik (Fin.castSucc_le_succ k) _ y).symm

theorem G0_step (hr : r.Valid) (hE : E.Valid r) (i : Fin (s.J+1)) (k : Fin s.J)
    (hik : i ≤ k.castSucc) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) (y : s.LevelSite true k.succ) :
    G0 E r i k.succ y V = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => ∫ W, G0 E r i k.castSucc x W ∂E.reverse.steps k V) y :=
  obs_step hE k none (Fin.zero_le _) (fun m x q => fq D r i m x q)
    (fun m x => (continuous_fq i m x).measurable)
    (fun x q => norm_fq_le hr hE hik x q)
    (fun x q => norm_fq_le hr hE (hik.trans (Fin.castSucc_le_succ k)) x q)
    (fun y q => fq_step i k hik y q) V hV y

theorem G1_step (hr : r.Valid) (hE : E.Valid r) (i : Fin (s.J+1)) (k : Fin s.J)
    (hik : i ≤ k.castSucc) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) (y : s.LevelSite true k.succ) :
    G1 E r i k.succ y V = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => ∫ W, G1 E r i k.castSucc x W ∂E.reverse.steps k V) y :=
  obs_step hE k (some i) hik (fun m x v => fv hs r i m x v)
    (fun m x => (continuous_fv i m x).measurable)
    (fun x v => norm_fv_le hr hE hik x v)
    (fun x v => norm_fv_le hr hE (hik.trans (Fin.castSucc_le_succ k)) x v)
    (fun y v => fv_step i k hik y v) V hV y

/-- A symmetry of the reverse steps moves a test of a finer field. -/
theorem integral_sym (hE : E.Valid r) (hsupp : StepSupport E r) {w : Fin (s.J+1)}
    (S : Sym E r w) (jt : Target s) (l : Fin (s.J+1)) (hl : l ≤ w) (hj : jt.level ≤ l)
    (V : Level s true l) (hV : V ∈ levelSupport D r.t true l)
    (h : Level s true jt.level → Amb s.n) (hm : Measurable h) :
    ∫ z, h (jt.field z) ∂E.givenV l (S.T l V) =
      ∫ z, h (S.T jt.level (jt.field z)) ∂E.givenV l V := by
  have hf := measurable_field (s := s) jt
  have hT := S.meas jt.level
  rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable,
    law_sym hE hsupp S jt l hl hj V hV, integral_map hT.aemeasurable hm.aestronglyMeasurable]
  exact integral_map hf.aemeasurable (hm.comp hT).aestronglyMeasurable

theorem bumpAverage_linear {i k : Fin (s.J+1)} (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (f : s.LevelSite true i → Amb s.n) (y : s.LevelSite true k) :
    bumpAverage s hs true r.φ i k (fun x => a (f x)) y =
      a (bumpAverage s hs true r.φ i k f y) := by
  unfold bumpAverage
  simp only [map_sum, map_smul]

theorem fq_rot (i k : Fin (s.J+1)) (x : s.LevelSite true k) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (q : Level s true 0) : fq D r i k x (rotConfig a q) = a (fq D r i k x q) := by
  unfold fq
  rw [← bumpAverage_linear]
  congr 1
  funext y
  have h : average s hs true 0 i (fun z => (rotConfig a q z : Amb s.n)) y =
      a (average s hs true 0 i (fun z => (q z : Amb s.n)) y) := by
    unfold Cal.average
    simp only [map_smul, map_sum]
    rfl
  rw [h, map_smul, map_smul]

theorem fv_rot (i k : Fin (s.J+1)) (x : s.LevelSite true k) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (v : Level s true i) : fv hs r i k x (rotConfig a v) = a (fv hs r i k x v) := by
  unfold fv
  rw [← bumpAverage_linear]
  rfl

theorem fq_shift (hE : E.Valid r) {i k w : Fin (s.J+1)} (hik : i ≤ k) (hkw : k ≤ w)
    (x : s.LevelSite true k) (c : s.LevelSite true w) (q : Level s true 0) :
    fq D r i k x (shift (lift s 0 w c) q) = fq D r i k (x + lift s k w c) q := by
  unfold fq
  have h1 (y : s.LevelSite true i) :
      average s hs true 0 i (fun z => (shift (lift s 0 w c) q z : Amb s.n)) y =
        average s hs true 0 i (fun z => (q z : Amb s.n)) (y + lift s i w c) := by
    rw [← mean_translate hs (legal hE) (Fin.zero_le i), lift_comp hs (Fin.zero_le i)
      (hik.trans hkw)]
    rfl
  simp only [h1]
  have h2 : lift s i w c = lift s i k (lift s k w c) := (lift_comp hs hik hkw c).symm
  rw [h2]
  exact average_shift hs r.φ (legal hE) hik (fun y => (D.b i.val)^(-spinNu s.n 1) •
    (s.β ^ spinNu s.n 1 • average s hs true 0 i (fun z => (q z : Amb s.n)) y))
    (lift s k w c) x

theorem fv_shift (hE : E.Valid r) {i k w : Fin (s.J+1)} (hik : i ≤ k) (hkw : k ≤ w)
    (x : s.LevelSite true k) (c : s.LevelSite true w) (v : Level s true i) :
    fv hs r i k x (shift (lift s i w c) v) = fv hs r i k (x + lift s k w c) v := by
  unfold fv
  have h2 : lift s i w c = lift s i k (lift s k w c) := (lift_comp hs hik hkw c).symm
  rw [h2]
  exact average_shift hs r.φ (legal hE) hik (fun y => (v y : Amb s.n)) (lift s k w c) x

theorem G0_rot (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) (i k : Fin (s.J+1))
    (x : s.LevelSite true k) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (V : Level s true k)
    (hV : V ∈ levelSupport D r.t true k) :
    G0 E r i k x (rotConfig a V) = a (G0 E r i k x V) := by
  have h := integral_sym hE hsupp (rotationSym hr hE a k) none k le_rfl (Fin.zero_le _) V hV
    (fq D r i k x) (continuous_fq i k x).measurable
  simp only [rotationSym_T] at h
  refine h.trans (Eq.trans ?_ (a.toContinuousLinearEquiv.integral_comp_comm _))
  exact integral_congr_ae (ae_of_all _ fun z => fq_rot i k x a z.q)

theorem G1_rot (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) (i k : Fin (s.J+1))
    (hik : i ≤ k) (x : s.LevelSite true k) (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n) (V : Level s true k)
    (hV : V ∈ levelSupport D r.t true k) :
    G1 E r i k x (rotConfig a V) = a (G1 E r i k x V) := by
  have h := integral_sym hE hsupp (rotationSym hr hE a k) (some i) k le_rfl hik V hV
    (fv hs r i k x) (continuous_fv i k x).measurable
  simp only [rotationSym_T] at h
  refine h.trans (Eq.trans ?_ (a.toContinuousLinearEquiv.integral_comp_comm _))
  exact integral_congr_ae (ae_of_all _ fun z => fv_rot i k x a (z.v i))

theorem G0_shift (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i k w : Fin (s.J+1)}
    (hik : i ≤ k) (hkw : k ≤ w) (x : s.LevelSite true k) (c : s.LevelSite true w)
    (V : Level s true k) (hV : V ∈ levelSupport D r.t true k) :
    G0 E r i k x (shift (lift s k w c) V) = G0 E r i k (x + lift s k w c) V := by
  have h := integral_sym hE hsupp (shiftSym hr hE w c) none k hkw (Fin.zero_le _) V hV
    (fq D r i k x) (continuous_fq i k x).measurable
  simp only [shiftSym_T] at h
  refine h.trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => fq_shift hE hik hkw x c z.q)

theorem G1_shift (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i k w : Fin (s.J+1)}
    (hik : i ≤ k) (hkw : k ≤ w) (x : s.LevelSite true k) (c : s.LevelSite true w)
    (V : Level s true k) (hV : V ∈ levelSupport D r.t true k) :
    G1 E r i k x (shift (lift s k w c) V) = G1 E r i k (x + lift s k w c) V := by
  have h := integral_sym hE hsupp (shiftSym hr hE w c) (some i) k hkw hik V hV
    (fv hs r i k x) (continuous_fv i k x).measurable
  simp only [shiftSym_T] at h
  refine h.trans ?_
  exact integral_congr_ae (ae_of_all _ fun z => fv_shift hE hik hkw x c (z.v i))

end SigmaModel.CalScalarBump
