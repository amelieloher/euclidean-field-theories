module

public import SigmaModel.Proofs.Moves.InitialSelectors.Flow

/-!
# The selection weight of one initial flow (P2:L1590–1598, L1748, L1760)

The product of a chord cutoff, a slope cutoff of width `b^{-1/2}` and a curvature cutoff. Its
closed support satisfies the weak tests of `CompactInitialFlowTests`, it is one on the strict
tests, its jets of order `m` are at most `C b^{m/2}` uniformly in the volume, and it is read from
the spins near the centre of the flow.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesInitialSelectors

open SigmaModel.MovesMixture

variable {n R : ℕ} [NeZero R]

/-- The data of the tests: radius of the cutoff, chord threshold and curvature threshold. -/
@[expose] noncomputable def weight (δ h₀ : ℝ) (k : ℕ) (b : ℝ) (y y' : Site R R)
    (z : Sph n) (q : Config (Site R R) n) : ℝ :=
  Real.smoothTransition (1 / (3 * δ ^ 2) * ‖(q y : Amb n) - q y'‖ ^ 2 + -(1 / 3)) *
    Real.smoothTransition (-Real.sqrt b * localFirst y k z q + 1) *
    Real.smoothTransition (-(1 / (2 * h₀)) * localSecond y k z q + -1)

theorem weight_nonneg (δ h₀ : ℝ) (k : ℕ) (b : ℝ) (y y' : Site R R) (z : Sph n)
    (q : Config (Site R R) n) : 0 ≤ weight δ h₀ k b y y' z q :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

theorem weight_le_one (δ h₀ : ℝ) (k : ℕ) (b : ℝ) (y y' : Site R R) (z : Sph n)
    (q : Config (Site R R) n) : weight δ h₀ k b y y' z q ≤ 1 := by
  have h : ∀ a c : ℝ, 0 ≤ c → a ≤ 1 → c ≤ 1 → a * c ≤ 1 := fun a c hc ha hc' =>
    (mul_le_mul_of_nonneg_right ha hc).trans (by rwa [one_mul])
  exact h _ _ (Real.smoothTransition.nonneg _) (h _ _ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _))
    (Real.smoothTransition.le_one _)

/-- A positive weight passes the weak tests. -/
theorem weight_pos {δ h₀ b : ℝ} {k : ℕ} (hh : 0 < h₀) (hb : 0 < b) {y y' : Site R R}
    {z : Sph n} {q : Config (Site R R) n} (h : 0 < weight δ h₀ k b y y' z q) :
    localFirst y k z q ≤ b ^ (-1 / 2 : ℝ) ∧ localSecond y k z q ≤ -2 * h₀ := by
  have h1 : 0 < Real.smoothTransition (-Real.sqrt b * localFirst y k z q + 1) := by
    refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) fun h0 => ?_
    rw [weight, ← h0, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  have h2 : 0 < Real.smoothTransition (-(1 / (2 * h₀)) * localSecond y k z q + -1) := by
    refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) fun h0 => ?_
    rw [weight, ← h0, mul_zero] at h
    exact lt_irrefl 0 h
  have h3 : 0 < -Real.sqrt b * localFirst y k z q + 1 :=
    lt_of_not_ge fun hle => h1.ne' (Real.smoothTransition.zero_of_nonpos hle)
  have h4 : 0 < -(1 / (2 * h₀)) * localSecond y k z q + -1 :=
    lt_of_not_ge fun hle => h2.ne' (Real.smoothTransition.zero_of_nonpos hle)
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  refine ⟨?_, ?_⟩
  · have he : b ^ (-1 / 2 : ℝ) = (Real.sqrt b)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hb.le]
      norm_num
    rw [he, inv_eq_one_div, le_div_iff₀ hs]
    linarith
  · have h5 : 1 / (2 * h₀) * localSecond y k z q < -1 := by linarith
    have h6 := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < 2 * h₀ by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h6
    linarith

/-- The strict tests give the full weight. -/
theorem weight_eq_one {δ h₀ b : ℝ} {k : ℕ} (hδ : 0 < δ) (hh : 0 < h₀) {y y' : Site R R}
    {z : Sph n} {q : Config (Site R R) n} (hc : 2 * δ ≤ ‖(q y : Amb n) - q y'‖)
    (h1 : localFirst y k z q ≤ 0) (h2 : localSecond y k z q ≤ -4 * h₀) :
    weight δ h₀ k b y y' z q = 1 := by
  have e1 : (1 : ℝ) ≤ 1 / (3 * δ ^ 2) * ‖(q y : Amb n) - q y'‖ ^ 2 + -(1 / 3) := by
    have h3 := pow_le_pow_left₀ (by positivity) hc 2
    have h4 : (4 : ℝ) / 3 ≤ 1 / (3 * δ ^ 2) * ‖(q y : Amb n) - q y'‖ ^ 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ three_pos (by positivity)]
      nlinarith
    linarith
  have e2 : (1 : ℝ) ≤ -Real.sqrt b * localFirst y k z q + 1 := by
    have := mul_nonneg (Real.sqrt_nonneg b) (neg_nonneg.mpr h1)
    linarith
  have e3 : (1 : ℝ) ≤ -(1 / (2 * h₀)) * localSecond y k z q + -1 := by
    have h3 : 2 ≤ 1 / (2 * h₀) * -localSecond y k z q := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  unfold weight
  rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2,
    Real.smoothTransition.one_of_one_le e3, one_mul, one_mul]

/-! ### Continuity -/

theorem continuous_localSum {α : Type*} [TopologicalSpace α] (y : Site R R) (k : ℕ)
    {g : α → Site R R → Site R R → ℝ} (h : ∀ x x', Continuous fun a => g a x x') :
    Continuous fun a => localSum y k (g a) := by
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ => ?_
  split_ifs
  · exact h x x'
  · exact continuous_const

theorem continuous_localFirst (y : Site R R) (k : ℕ) :
    Continuous fun w : Sph n × Config (Site R R) n => localFirst y k w.1 w.2 := by
  have hz : Continuous fun w : Sph n × Config (Site R R) n => (w.1 : Amb n) :=
    continuous_subtype_val.comp continuous_fst
  have hq : ∀ x, Continuous fun w : Sph n × Config (Site R R) n => (w.2 x : Amb n) :=
    fun x => continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  refine continuous_localSum y k fun x x' => ?_
  unfold pairF
  exact ((((continuous_const.mul ((hq x).inner (hq x'))).sub continuous_const).mul
    (hz.inner (hq x))).add (((continuous_const.mul ((hq x).inner (hq x'))).sub
    continuous_const).mul (hz.inner (hq x')))).div_const 2

theorem continuous_localSecond (y : Site R R) (k : ℕ) :
    Continuous fun w : Sph n × Config (Site R R) n => localSecond y k w.1 w.2 := by
  have hz : Continuous fun w : Sph n × Config (Site R R) n => (w.1 : Amb n) :=
    continuous_subtype_val.comp continuous_fst
  have hq : ∀ x, Continuous fun w : Sph n × Config (Site R R) n => (w.2 x : Amb n) :=
    fun x => continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  refine continuous_localSum y k fun x x' => ?_
  have hr := (hq x).inner (𝕜 := ℝ) (hq x')
  have hc := hz.inner (𝕜 := ℝ) (hq x)
  have hd := hz.inner (𝕜 := ℝ) (hq x')
  unfold pairS pairF
  exact (((((((continuous_const.mul hr).sub continuous_const).mul continuous_const).mul
    (continuous_const.sub (hc.pow 2))).add ((((continuous_const.mul hr).sub
    continuous_const).mul continuous_const).mul (continuous_const.sub (hd.pow 2)))).sub
    (((continuous_const.mul hc).add (continuous_const.mul hd)).mul
    ((((continuous_const.mul hr).sub continuous_const).mul hc).add
    (((continuous_const.mul hr).sub continuous_const).mul hd))))).div_const 2

theorem continuous_weight (δ h₀ : ℝ) (k : ℕ) (b : ℝ) (y y' : Site R R) :
    Continuous fun w : Sph n × Config (Site R R) n => weight δ h₀ k b y y' w.1 w.2 := by
  have hq : ∀ x, Continuous fun w : Sph n × Config (Site R R) n => (w.2 x : Amb n) :=
    fun x => continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  have h1 := continuous_localFirst (n := n) y k
  have h2 := continuous_localSecond (n := n) y k
  have h3 := Real.smoothTransition.continuous
  unfold weight
  exact ((h3.comp ((continuous_const.mul (((hq y).sub (hq y')).norm.pow 2)).add
    continuous_const)).mul (h3.comp ((continuous_const.mul h1).add continuous_const))).mul
    (h3.comp ((continuous_const.mul h2).add continuous_const))

/-! ### Jets, uniformly in the volume -/

/-- A smooth function of two adjacent spins, with its two cutoff values and the direction. -/
theorem exists_smoothBound_pair {F : ℝ × ℝ × Amb n × Amb n × Amb n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (x x' : Site R R) (a b : ℝ), a ∈ Icc (0 : ℝ) 1 →
      b ∈ Icc (0 : ℝ) 1 → ∀ z : Sph n,
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
        F (a, b, z, r (.inl x), r (.inl x'))) m C := by
  let φ : (ℝ × ℝ × Amb n) × (Amb n × Amb n) → ℝ := fun w =>
    F (w.1.1, w.1.2.1, w.1.2.2, ‖w.2.1‖⁻¹ • w.2.1, ‖w.2.2‖⁻¹ • w.2.2)
  let V : Set ((ℝ × ℝ × Amb n) × (Amb n × Amb n)) := {w | w.2.1 ≠ 0 ∧ w.2.2 ≠ 0}
  have hV : IsOpen V :=
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V := by
    intro w hw
    apply ContDiffAt.contDiffWithinAt
    have h1 : w.2.1 ≠ 0 := hw.1
    have h2 : w.2.2 ≠ 0 := hw.2
    have h3 : ‖w.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr h1
    have h4 : ‖w.2.2‖ ≠ 0 := norm_ne_zero_iff.mpr h2
    have n1 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : (ℝ × ℝ × Amb n) × (Amb n × Amb n) => ‖w.2.1‖) w :=
      ContDiffAt.norm ℝ (by fun_prop) h1
    have n2 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : (ℝ × ℝ × Amb n) × (Amb n × Amb n) => ‖w.2.2‖) w :=
      ContDiffAt.norm ℝ (by fun_prop) h2
    have h5 : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : (ℝ × ℝ × Amb n) × (Amb n × Amb n) =>
          (w.1.1, w.1.2.1, w.1.2.2, ‖w.2.1‖⁻¹ • w.2.1, ‖w.2.2‖⁻¹ • w.2.2)) w := by
      fun_prop (disch := assumption)
    exact hF.contDiffAt.comp w h5
  let K : Set ((ℝ × ℝ × Amb n) × (Amb n × Amb n)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Amb n) 1) ×ˢ
      (Metric.sphere (0 : Amb n) 1 ×ˢ Metric.sphere (0 : Amb n) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))).prod
      ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hKV : K ⊆ V := fun w hw =>
    ⟨spin_ne (⟨w.2.1, hw.2.1⟩ : Sph n), spin_ne (⟨w.2.2, hw.2.2⟩ : Sph n)⟩
  obtain ⟨C, hC, h⟩ := smoothBound_of_local hV hφ hK hKV m
  refine ⟨C, hC, fun R _ x x' a b ha hb z => ?_⟩
  let L : (Site R R ⊕ Empty → Amb n) →L[ℝ] Amb n × Amb n :=
    (ContinuousLinearMap.proj (.inl x)).prod (ContinuousLinearMap.proj (.inl x'))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, Prod.norm_def]
    exact max_le (norm_le_pi_norm v _) (norm_le_pi_norm v _)
  refine h _ n L hL (a, b, z) _ (fun q => ⟨⟨ha, hb, z.2⟩, (q _).2, (q _).2⟩) fun v hv => ?_
  obtain ⟨hne, -⟩ := hv
  refine ⟨⟨hne _, hne _⟩, ?_⟩
  rw [normalizedExtension, dite_eq_left hne]
  rfl

private theorem contDiff_inners :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ × Amb n × Amb n × Amb n => inner ℝ p.2.2.2.1 p.2.2.2.2) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ × Amb n × Amb n × Amb n => inner ℝ p.2.2.1 p.2.2.2.1) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ × Amb n × Amb n × Amb n => inner ℝ p.2.2.1 p.2.2.2.2) :=
  ⟨ContDiff.inner ℝ (by fun_prop) (by fun_prop), ContDiff.inner ℝ (by fun_prop) (by fun_prop),
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)⟩

theorem contDiff_pairF :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × Amb n × Amb n × Amb n =>
      pairF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 / 2 := by
  obtain ⟨hr, hc, hd⟩ := contDiff_inners (n := n)
  unfold pairF
  fun_prop

theorem contDiff_pairS :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × Amb n × Amb n × Amb n =>
      pairS p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 / 2 := by
  obtain ⟨hr, hc, hd⟩ := contDiff_inners (n := n)
  unfold pairS pairF
  fun_prop

/-- A local sum of pair functions, uniformly in the volume. -/
theorem exists_smoothBound_localSum {F : ℝ × ℝ × Amb n × Amb n × Amb n → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) [NeZero R] (y : Site R R) (z : Sph n),
      smoothBound (fun r : Config (Site R R ⊕ Empty) n => localSum y k fun x x' =>
        F (logMoveCutoff y k x, logMoveCutoff y k x', z, r (.inl x), r (.inl x'))) m C := by
  obtain ⟨C, hC, h⟩ := exists_smoothBound_pair hF m
  let N : ℕ := (2 * (k + 1) + 1) ^ 2
  refine ⟨(N : ℝ) * ((N : ℝ) * C), by positivity, fun R _ y z => ?_⟩
  have hN : (thick {y} (k + 1)).card ≤ N := by
    refine (card_thick_le _ _).trans ?_
    rw [Finset.card_singleton, one_mul]
  have hN' : ((thick {y} (k + 1)).card : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∀ x x' : Site R R, smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
      if siteDist x x' = 1 then F (logMoveCutoff y k x, logMoveCutoff y k x', z,
        r (.inl x), r (.inl x')) else 0) m C := by
    intro x x'
    split_ifs
    · exact h R x x' _ _ (cutoff_mem y k x) (cutoff_mem y k x') z
    · exact smoothBound_const 0 C m (by simpa using hC)
  have h2 := smoothBound_sum (thick {y} (k + 1)) fun x _ =>
    smoothBound_sum (thick {y} (k + 1)) fun x' _ => h1 x x'
  refine smoothBound_of_le h2 ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul hN' (mul_le_mul_of_nonneg_right hN' hC) (by positivity) (by positivity)

theorem exists_smoothBound_weight {δ h₀ : ℝ} (k m : ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (R : ℕ) [NeZero R] (y y' : Site R R) (z : Sph n) (b : ℝ), 1 ≤ b →
      smoothBound (fun r : Config (Site R R ⊕ Empty) n =>
        weight δ h₀ k b y y' z fun x => r (.inl x)) m (W * Real.sqrt b ^ m) := by
  have hchord : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ × Amb n × Amb n × Amb n =>
      ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 :=
    ContDiff.norm_sq ℝ (by fun_prop)
  obtain ⟨C0, hC0, h0⟩ := exists_smoothBound_pair hchord m
  obtain ⟨C1, hC1, h1⟩ := exists_smoothBound_localSum (n := n) contDiff_pairF k m
  obtain ⟨C2, hC2, h2⟩ := exists_smoothBound_localSum (n := n) contDiff_pairS k m
  let D : ℝ := max 1 (max C0 (max C1 C2))
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : C0 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD1 : C1 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hD2 : C2 ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨E, hE, he⟩ := exists_smoothBound_transition m hD
  let l0 : ℝ := max 1 |1 / (3 * δ ^ 2)|
  let l2 : ℝ := max 1 |-(1 / (2 * h₀))|
  have hl0 : 1 ≤ l0 := le_max_left _ _
  have hl2 : 1 ≤ l2 := le_max_left _ _
  refine ⟨2 ^ m * (2 ^ m * (E * l0 ^ m) * E) * (E * l2 ^ m), by positivity,
    fun R _ y y' z b hb => ?_⟩
  have hs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb
  have f0 := he _ n _ (smoothBound_of_le
    (h0 R y y' 0 0 (by simp) (by simp) z) hD0) (1 / (3 * δ ^ 2)) (-(1 / 3)) l0 hl0
    (le_max_right _ _)
  have f1 := he _ n _ (smoothBound_of_le (h1 R y z) hD1) (-Real.sqrt b) 1 (Real.sqrt b) hs
    (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])
  have f2 := he _ n _ (smoothBound_of_le (h2 R y z) hD2) (-(1 / (2 * h₀))) (-1) l2 hl2
    (le_max_right _ _)
  have hp : 0 ≤ E * l0 ^ m := by positivity
  have hp1 : 0 ≤ E * Real.sqrt b ^ m := by positivity
  have hp2 : 0 ≤ E * l2 ^ m := by positivity
  have h3 := smoothBound_mul (smoothBound_mul f0 f1 hp hp1) f2 (by positivity) hp2
  refine smoothBound_of_le h3 (le_of_eq ?_)
  ring

/-! ### Invariance and transport -/

omit [NeZero R] in
theorem pairF_rot (o : Amb n ≃ₗᵢ[ℝ] Amb n) (a b : ℝ) (z u v : Amb n) :
    pairF a b (o z) (o u) (o v) = pairF a b z u v := by
  simp only [pairF, o.inner_map_map]

theorem weight_rot (o : Amb n ≃ₗᵢ[ℝ] Amb n) (δ h₀ : ℝ) (k : ℕ) (b : ℝ) (y y' : Site R R)
    (z : Sph n) (q : Config (Site R R) n) :
    weight δ h₀ k b y y' (rotSpin o z) (rotConfig o q) = weight δ h₀ k b y y' z q := by
  have hF : localFirst y k (rotSpin o z) (rotConfig o q) = localFirst y k z q := by
    unfold localFirst
    congr 1
    funext x x'
    change pairF _ _ (o z) (o (q x)) (o (q x')) / 2 = _
    rw [pairF_rot]
  have hS : localSecond y k (rotSpin o z) (rotConfig o q) = localSecond y k z q := by
    unfold localSecond
    congr 1
    funext x x'
    change pairS _ _ (o z) (o (q x)) (o (q x')) / 2 = _
    simp only [pairS, pairF_rot, o.inner_map_map]
  have hc : ‖(rotConfig o q y : Amb n) - rotConfig o q y'‖ = ‖(q y : Amb n) - q y'‖ := by
    change ‖o (q y) - o (q y')‖ = _
    rw [← map_sub, o.norm_map]
  unfold weight
  rw [hF, hS, hc]

/-- The data by which a map of sites transports the local tests around `y` to `Y`. -/
structure Transport {R' : ℕ} [NeZero R'] (k : ℕ) (y : Site R R) (Y : Site R' R')
    (f : Site R R → Site R' R') : Prop where
  maps : ∀ x ∈ thick {y} (k + 1), f x ∈ thick {Y} (k + 1)
  inj : ∀ x ∈ thick {y} (k + 1), ∀ x' ∈ thick {y} (k + 1), f x = f x' → x = x'
  surj : ∀ w ∈ thick {Y} (k + 1), ∃ x ∈ thick {y} (k + 1), f x = w
  adj : ∀ x ∈ thick {y} (k + 1), ∀ x' ∈ thick {y} (k + 1),
    (siteDist (f x) (f x') = 1 ↔ siteDist x x' = 1)
  cutoff : ∀ x ∈ thick {y} (k + 1), logMoveCutoff Y k (f x) = logMoveCutoff y k x

theorem localSum_transport {R' : ℕ} [NeZero R'] {k : ℕ} {y : Site R R} {Y : Site R' R'}
    {f : Site R R → Site R' R'} (t : Transport k y Y f) {g : Site R R → Site R R → ℝ}
    {g' : Site R' R' → Site R' R' → ℝ}
    (h : ∀ x ∈ thick {y} (k + 1), ∀ x' ∈ thick {y} (k + 1), g x x' = g' (f x) (f x')) :
    localSum y k g = localSum Y k g' := by
  unfold localSum
  refine Finset.sum_bij (fun x _ => f x) (fun x hx => t.maps x hx)
    (fun x hx x' hx' he => t.inj x hx x' hx' he)
    (fun w hw => by
      obtain ⟨x, hx, he⟩ := t.surj w hw
      exact ⟨x, hx, he⟩) fun x hx => ?_
  refine Finset.sum_bij (fun x' _ => f x') (fun x' hx' => t.maps x' hx')
    (fun a ha a' ha' he => t.inj a ha a' ha' he)
    (fun w hw => by
      obtain ⟨x', hx', he⟩ := t.surj w hw
      exact ⟨x', hx', he⟩) fun x' hx' => ?_
  simp only [t.adj x hx x' hx', h x hx x' hx']

theorem weight_transport {R' : ℕ} [NeZero R'] {k : ℕ} {y y' : Site R R} {Y Y' : Site R' R'}
    {f : Site R R → Site R' R'} (t : Transport k y Y f) (hy : f y = Y) (hy' : f y' = Y')
    (hm : y' ∈ thick {y} (k + 1)) {q : Config (Site R R) n} {q' : Config (Site R' R') n}
    (hq : ∀ x ∈ thick {y} (k + 1), q x = q' (f x)) (δ h₀ b : ℝ) (z : Sph n) :
    weight δ h₀ k b y y' z q = weight δ h₀ k b Y Y' z q' := by
  have hym : y ∈ thick {y} (k + 1) := subset_thick _ _ (Finset.mem_singleton_self _)
  have hF : localFirst y k z q = localFirst Y k z q' :=
    localSum_transport t fun x hx x' hx' => by
      rw [t.cutoff x hx, t.cutoff x' hx', hq x hx, hq x' hx']
  have hS : localSecond y k z q = localSecond Y k z q' :=
    localSum_transport t fun x hx x' hx' => by
      rw [t.cutoff x hx, t.cutoff x' hx', hq x hx, hq x' hx']
  unfold weight
  rw [hF, hS, hq y hym, hq y' hm, hy, hy']

theorem weight_congr {k : ℕ} {y y' : Site R R} (hm : y' ∈ thick {y} (k + 1))
    {q q' : Config (Site R R) n} (hq : ∀ x ∈ thick {y} (k + 1), q x = q' x) (δ h₀ b : ℝ)
    (z : Sph n) : weight δ h₀ k b y y' z q = weight δ h₀ k b y y' z q' :=
  weight_transport (f := id)
    ⟨fun _ h => h, fun _ _ _ _ h => h, fun w hw => ⟨w, hw, rfl⟩, fun _ _ _ _ => Iff.rfl,
      fun _ _ => rfl⟩ rfl rfl hm hq δ h₀ b z

end SigmaModel.MovesInitialSelectors
