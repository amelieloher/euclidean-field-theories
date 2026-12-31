module

public import SigmaModel.Proofs.Moves.TerminalSelectors.SmoothJets

/-!
# Smoothed closed tests (P2:L1736–1738, L1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

`testWeight w ι G q z` is the smoothing, over the sites read through `ι`, of the indicator of
the closed test `G` with parameter `z`. It is supported where some field within `w` passes, it
is one where all of them pass, and its jets are polynomial in the number of read sites and in
`1 / w`.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.CapSmooth

variable {n : ℕ} {X Y Z : Type*} [Fintype Y]

/-- The smoothed indicator of the test `G` at the field `q` and the parameter `z`. -/
@[expose] noncomputable def testWeight (w : ℝ) (ι : Y → X) (G : Set (Config Y n × Z))
    (q : Config X n) (z : Z) : ℝ :=
  smooth w (fun p => G.indicator (fun _ => (1 : ℝ)) (p, z)) fun a => (q (ι a) : Amb n)

/-- Some field within `w` of `q` on the read sites passes the test. -/
@[expose] def Near (w : ℝ) (ι : Y → X) (G : Set (Config Y n × Z)) (q : Config X n) (z : Z) :
    Prop :=
  ∃ p : Config Y n, (p, z) ∈ G ∧ ∀ a, ‖(p a : Amb n) - q (ι a)‖ ≤ w

variable {w : ℝ} {ι : Y → X} {G : Set (Config Y n × Z)}

theorem testWeight_nonneg (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) (q : Config X n) (z : Z) :
    0 ≤ testWeight w ι G q z :=
  smooth_nonneg hn hw hw1 _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

variable [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem measurable_slice (hG : IsClosed G) (z : Z) :
    Measurable fun p : Config Y n => G.indicator (fun _ => (1 : ℝ)) (p, z) := by
  have h : IsClosed ((fun p : Config Y n => (p, z)) ⁻¹' G) :=
    hG.preimage (continuous_id.prodMk continuous_const)
  exact (measurable_const (a := (1 : ℝ))).indicator h.measurableSet

omit [Fintype Y] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem abs_slice_le (p : Config Y n) (z : Z) :
    |G.indicator (fun _ => (1 : ℝ)) (p, z)| ≤ 1 := by
  by_cases h : (p, z) ∈ G
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]
    exact zero_le_one

theorem indicator_one_congr {α β : Type*} {s : Set α} {t : Set β} {a : α} {b : β}
    (h : a ∈ s ↔ b ∈ t) : s.indicator (fun _ => (1 : ℝ)) a = t.indicator (fun _ => (1 : ℝ)) b := by
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, indicator_of_mem (h.mp ha)]
  · rw [indicator_of_notMem ha, indicator_of_notMem (mt h.mpr ha)]

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem testWeight_le_one (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) (hG : IsClosed G)
    (q : Config X n) (z : Z) : testWeight w ι G q z ≤ 1 :=
  smooth_le_one hn hw hw1 (fun _ => norm_eq_of_mem_sphere _) (measurable_slice hG z)
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    fun p => (le_abs_self _).trans (abs_slice_le p z)

omit [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem near_of_ne_zero (hw : 0 < w) {q : Config X n} {z : Z} (h : testWeight w ι G q z ≠ 0) :
    Near w ι G q z := by
  obtain ⟨p, hp, hF⟩ := exists_of_smooth_ne_zero hw (fun _ => norm_eq_of_mem_sphere _) h
  refine ⟨p, ?_, hp⟩
  by_contra hc
  exact hF (indicator_of_notMem hc _)

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
/-- The same on the closed support. -/
theorem near_of_mem_closure {α : Type*} [TopologicalSpace α] (hw : 0 < w) (hG : IsClosed G)
    {q : α → Config X n} {z : α → Z} (hq : Continuous q) (hz : Continuous z) {a : α}
    (h : a ∈ closure {a | 0 < testWeight w ι G (q a) (z a)}) : Near w ι G (q a) (z a) := by
  have hcl : IsClosed {a | Near w ι G (q a) (z a)} := by
    have h1 : IsClosed {u : α × Config Y n |
        (u.2, z u.1) ∈ G ∧ ∀ b, ‖(u.2 b : Amb n) - q u.1 (ι b)‖ ≤ w} := by
      have h2 : ∀ b, IsClosed {u : α × Config Y n | ‖(u.2 b : Amb n) - q u.1 (ι b)‖ ≤ w} := by
        intro b
        refine isClosed_le ?_ continuous_const
        exact ((continuous_subtype_val.comp ((continuous_apply b).comp continuous_snd)).sub
          (continuous_subtype_val.comp
            ((continuous_apply (ι b)).comp (hq.comp continuous_fst)))).norm
      have e : {u : α × Config Y n | (u.2, z u.1) ∈ G ∧ ∀ b, ‖(u.2 b : Amb n) - q u.1 (ι b)‖ ≤ w}
          = (fun u : α × Config Y n => (u.2, z u.1)) ⁻¹' G ∩
            ⋂ b, {u | ‖(u.2 b : Amb n) - q u.1 (ι b)‖ ≤ w} := by
        ext u
        simp
      rw [e]
      exact (hG.preimage (continuous_snd.prodMk (hz.comp continuous_fst))).inter
        (isClosed_iInter h2)
    have h2 := isClosedMap_fst_of_compactSpace (X := α) (Y := Config Y n) _ h1
    convert h2 using 1
    ext b
    simp only [Near, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact closure_minimal (fun b hb => near_of_ne_zero hw (ne_of_gt hb)) hcl h

omit [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem testWeight_eq_one (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1) {q : Config X n} {z : Z}
    (h : ∀ p : Config Y n, (∀ a, ‖(p a : Amb n) - q (ι a)‖ ≤ w) → (p, z) ∈ G) :
    testWeight w ι G q z = 1 :=
  smooth_eq_one hn hw hw1 (fun _ => norm_eq_of_mem_sphere _) fun p hp =>
    indicator_of_mem (h p hp) _

omit [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem testWeight_congr {q q' : Config X n} (h : ∀ a, q (ι a) = q' (ι a)) (z : Z) :
    testWeight w ι G q z = testWeight w ι G q' z := by
  unfold testWeight
  simp only [h]

theorem measurable_testWeight (hn : 0 < n) (hG : IsClosed G) [BorelSpace Z]
    [SecondCountableTopology Z] :
    Measurable fun u : Config X n × Z => testWeight w ι G u.1 u.2 := by
  refine measurable_smooth hn w
    (F := fun (u : Config X n × Z) p => G.indicator (fun _ => (1 : ℝ)) (p, u.2)) ?_
    (q := fun (u : Config X n × Z) a => (u.1 (ι a) : Amb n))
    (measurable_pi_iff.mpr fun a =>
      measurable_subtype_coe.comp ((measurable_pi_apply (ι a)).comp measurable_fst))
  exact ((measurable_const (a := (1 : ℝ))).indicator hG.measurableSet).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem measurable_testWeight_at (hn : 0 < n) (hG : IsClosed G) (z : Z) :
    Measurable fun q : Config X n => testWeight w ι G q z :=
  measurable_smooth hn w (F := fun _ p => G.indicator (fun _ => (1 : ℝ)) (p, z))
    ((measurable_slice hG z).comp measurable_snd)
    (q := fun (u : Config X n) a => (u (ι a) : Amb n))
    (measurable_pi_iff.mpr fun a => measurable_subtype_coe.comp (measurable_pi_apply (ι a)))

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem testWeight_rot (hn : 0 < n) (hG : IsClosed G) (a : Amb n ≃ₗᵢ[ℝ] Amb n)
    {z z' : Z} (h : ∀ p : Config Y n, (rotConfig a p, z') ∈ G ↔ (p, z) ∈ G) (q : Config X n) :
    testWeight w ι G (rotConfig a q) z' = testWeight w ι G q z := by
  refine (smooth_rot a w (measurable_slice hG z') hn
    (fun b => (q (ι b) : Amb n))).trans ?_
  unfold testWeight
  congr 1
  funext p
  exact indicator_one_congr (h p)

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
/-- A bijection of the read sites which carries the test carries the weight. -/
theorem testWeight_comap {X' Y' Z' : Type*} [Fintype Y'] [TopologicalSpace Z']
    [MeasurableSpace Z'] [OpensMeasurableSpace Z'] (hn : 0 < n) (hw : 0 < w) (hw1 : w ≤ 1)
    {ι' : Y' → X'} {G' : Set (Config Y' n × Z')} (hG : IsClosed G) (β : Y ≃ Y')
    {q : Config X n} {q' : Config X' n} (hq : ∀ a, q' (ι' (β a)) = q (ι a)) {z : Z} {z' : Z'}
    (h : ∀ p : Config Y' n, (p, z') ∈ G' ↔ (p ∘ β, z) ∈ G) :
    testWeight w ι' G' q' z' = testWeight w ι G q z := by
  have he : (fun p : Config Y' n => G'.indicator (fun _ => (1 : ℝ)) (p, z')) =
      fun p => G.indicator (fun _ => (1 : ℝ)) (p ∘ β, z) := by
    funext p
    exact indicator_one_congr (h p)
  unfold testWeight
  rw [he, smooth_comap hn hw hw1 β.injective (G := fun p => G.indicator (fun _ => (1 : ℝ)) (p, z))
    (measurable_slice hG z) (q := fun b => (q' (ι' b) : Amb n))
    fun _ => norm_eq_of_mem_sphere _]
  congr 1
  funext a
  simp only [Function.comp_apply, hq]

/-- The jets of the weight, uniformly in the volume and in the number of sites not read. -/
theorem exists_testWeight_jets (hn : 0 < n) (m : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (X Y : Type) [Fintype X] [Fintype Y] (Z : Type) [TopologicalSpace Z]
      [MeasurableSpace Z] [OpensMeasurableSpace Z] (w : ℝ), 0 < w → w ≤ 1 →
      ∀ (ι : Y → X) (G : Set (Config Y n × Z)), IsClosed G → ∀ z : Z,
        smoothBound (fun q : Config X n => testWeight w ι G q z) m
          ((((Fintype.card Y : ℝ) + 1) * (E / w ^ (n + 2))) ^ m) := by
  obtain ⟨E, hE, h⟩ := exists_smooth_jet_bound hn m
  refine ⟨E, hE, fun X Y _ _ Z _ _ _ w hw hw1 ι G hG z => ?_⟩
  set F : Config Y n → ℝ := fun p => G.indicator (fun _ => (1 : ℝ)) (p, z) with hF
  have hFm : Measurable F := measurable_slice hG z
  have hF1 : ∀ p, |F p| ≤ 1 := fun p => abs_slice_le p z
  set L : (X → Amb n) →L[ℝ] (Y → Amb n) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n)
      (ι a) with hL
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun v : Y → Amb n => smooth w F v :=
    (contDiff_smooth hn w hFm hF1).1
  have hext : ∀ v : X → Amb n, (∀ x, v x ≠ 0) →
      normalizedExtension (fun q : Config X n => testWeight w ι G q z) v =
        smooth w F fun a => hat (v (ι a)) := by
    intro v hv
    rw [normalizedExtension, dite_eq_left hv]
    rfl
  have hhat : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : X → Amb n => fun a : Y => hat (v (ι a)))
      (ambientChart univ) := by
    refine contDiffOn_pi.mpr fun a v hv => ContDiffAt.contDiffWithinAt ?_
    have h0 : v (ι a) ≠ 0 := hv.1 _
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : X → Amb n => v (ι a)) v :=
      (contDiff_apply ℝ (Amb n) (ι a)).contDiffAt
    exact ((h1.norm ℝ h0).inv (norm_ne_zero_iff.mpr h0)).smul h1
  refine ⟨(hsm.comp_contDiffOn hhat).congr fun v hv => hext v hv.1, fun q k hk => ?_⟩
  set q0 : X → Amb n := fun x => (q x : Amb n) with hq0
  have hnear : normalizedExtension (fun q : Config X n => testWeight w ι G q z)
      =ᶠ[nhds q0] (fun v : Y → Amb n => smooth w F v) ∘ L := by
    have h1 : ∀ᶠ v in nhds q0, ∀ x, 1 / 2 < ‖v x‖ := by
      refine Filter.eventually_all.mpr fun x => ?_
      have h2 : Filter.Tendsto (fun v : X → Amb n => ‖v x‖) (nhds q0) (nhds ‖q0 x‖) :=
        ((continuous_apply x).norm).tendsto q0
      have h3 : ‖q0 x‖ = 1 := norm_eq_of_mem_sphere _
      rw [h3] at h2
      exact h2.eventually_const_lt (by norm_num)
    filter_upwards [h1] with v hv
    have h0 : ∀ x, v x ≠ 0 := fun x h => by
      have := hv x
      rw [h, norm_zero] at this
      linarith
    have hcap : ∀ (u p : Amb n), 1 / 2 < ‖u‖ → cap w (hat u) p = cap w u p := by
      intro u p hu
      have h4 : u ≠ 0 := fun h => by
        rw [h, norm_zero] at hu
        linarith
      have h5 : ‖hat u‖ = 1 := by
        rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h4)]
      unfold cap
      rw [rad_unit h5, rad_eq (by nlinarith)]
      rfl
    rw [hext v h0]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hcap _ _ (hv _)]
    rfl
  rw [(hnear.iteratedFDeriv ℝ k).eq_of_nhds,
    L.iteratedFDeriv_comp_right hsm q0 (WithTop.coe_le_coe.mpr le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL1 : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a => norm_le_pi_norm v (ι a)
  have h2 : ∏ _i : Fin k, ‖L‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL1
  refine (mul_le_of_le_one_right (norm_nonneg _) h2).trans ?_
  refine (h Y w hw hw1 F hFm hF1 (L q0) (fun a => norm_eq_of_mem_sphere _) k hk).trans ?_
  have h3 : 1 ≤ E / w ^ (n + 2) :=
    (one_le_div₀ (pow_pos hw _)).mpr ((pow_le_one₀ hw.le hw1).trans hE)
  have h4 : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  have h5 : 1 ≤ ((Fintype.card Y : ℝ) + 1) * (E / w ^ (n + 2)) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left h4) h3
  refine (pow_le_pow_left₀ (mul_nonneg h4 (by linarith)) ?_ k).trans (pow_le_pow_right₀ h5 hk)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by linarith)

end SigmaModel.CapSmooth
