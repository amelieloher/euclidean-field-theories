module

public import SigmaModel.Statements.JoinCont.Stages

/-! # C5 path operations, P2:L4156–4160, L4500–4519
Concatenation of continuous pieces and locality of energy on the fixed exterior.
-/

@[expose] public section

open MeasureTheory Set

namespace SigmaModel

/-- Concatenate two homotopies using the first and second halves of the unit interval. -/
theorem joinContHomotopyTrans : JoinContHomotopyTrans.Stmt := by
  rintro R S H u v w p q ⟨p0, p1, hp, cp, dp, K, hK, lp⟩ ⟨q0, q1, hq, cq, dq, L, hL, lq⟩
  have hvu : EqOn v u Sᶜ := by rw [← p1]; exact (hp 1 (by simp)).2.1
  set r : ℝ → JoinContField := fun t => if t ≤ 1 / 2 then p (2 * t) else q (2 * t - 1) with hr
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, max (2 * t - 1) 0 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
  have key : ∀ t : ℝ, (r t = p (min (2 * t) 1) ∧ q (max (2 * t - 1) 0) = v) ∨
      (r t = q (max (2 * t - 1) 0) ∧ p (min (2 * t) 1) = v) := by
    intro t
    by_cases h : t ≤ 1 / 2
    · left
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by simp only [hr, ite_eq_left h], q0⟩
    · right
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by simp only [hr, ite_eq_right h], p1⟩
  have cmin : ContinuousOn (fun tx : ℝ × E2 => (min (2 * tx.1) 1, tx.2))
      (Icc 0 1 ×ˢ joinContRegion R) := by fun_prop
  have cmax : ContinuousOn (fun tx : ℝ × E2 => (max (2 * tx.1 - 1) 0, tx.2))
      (Icc 0 1 ×ˢ joinContRegion R) := by fun_prop
  have hvR : JoinContRegular R v := by rw [← p1]; exact (hp 1 (by simp)).1
  have cv : ContinuousOn (fun tx : ℝ × E2 => v tx.2) (Icc 0 1 ×ˢ joinContRegion R) :=
    hvR.1.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have dv : ContinuousOn (fun tx : ℝ × E2 => fderiv ℝ v tx.2) (Icc 0 1 ×ˢ joinContRegion R) :=
    (hvR.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  refine ⟨r, ?_, ?_, ?_, ?_, ?_, 2 * K + 2 * L, by positivity, ?_⟩
  · rcases key 0 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rw [h]
    · simpa using p0
    · simp [hr] at h; simp at h'; simp [q0, ← h', p0]
  · rcases key 1 with ⟨h, h'⟩ | ⟨h, _⟩ <;> rw [h]
    · norm_num at h' ⊢; rw [p1, ← h', q1]
    · norm_num; exact q1
  · intro t ht
    show JoinContRegular R (r t) ∧ EqOn (r t) u Sᶜ ∧ joinContEnergy (r t) (joinContDisk R) ≤ H
    rcases key t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hp _ (m1 t ht)
    · obtain ⟨a, b, c⟩ := hq _ (m2 t ht)
      exact ⟨a, b.trans hvu, c⟩
  · have h := ((cp.comp cmin (fun x hx => ⟨m1 _ hx.1, hx.2⟩)).add
      (cq.comp cmax (fun x hx => ⟨m2 _ hx.1, hx.2⟩))).sub cv
    refine h.congr fun tx _ => ?_
    show r tx.1 tx.2 = p _ tx.2 + q _ tx.2 - v tx.2
    rcases key tx.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
  · have h := ((dp.comp cmin (fun x hx => ⟨m1 _ hx.1, hx.2⟩)).add
      (dq.comp cmax (fun x hx => ⟨m2 _ hx.1, hx.2⟩))).sub dv
    refine h.congr fun tx htx => ?_
    show fderiv ℝ (r tx.1) tx.2 = fderiv ℝ (p _) tx.2 + fderiv ℝ (q _) tx.2 - fderiv ℝ v tx.2
    rcases key tx.1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
  · intro s hs t ht x hx
    have e : ∀ t, r t x = p (min (2 * t) 1) x + q (max (2 * t - 1) 0) x - v x := by
      intro t
      rcases key t with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
    show ‖r s x - r t x‖ ≤ _
    have sum_sub (a b c d f : Amb 3) : a + b - f - (c + d - f) = (a - c) + (b - d) := by
      abel
    rw [e, e, sum_sub]
    refine (norm_add_le _ _).trans ?_
    have h1 := lp _ (m1 s hs) _ (m1 t ht) x hx
    have h2 := lq _ (m2 s hs) _ (m2 t ht) x hx
    have h3 : |min (2 * s) 1 - min (2 * t) 1| ≤ 2 * |s - t| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [← mul_sub, abs_mul]; simp
    have h4 : |max (2 * s - 1) 0 - max (2 * t - 1) 0| ≤ 2 * |s - t| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [show 2 * s - 1 - (2 * t - 1) = 2 * (s - t) by ring, abs_mul]; simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hK, mul_le_mul_of_nonneg_left h4 hL]

theorem joinContHomotopyConst {R H : ℝ} {S : Set E2} {v : JoinContField} (hv : JoinContRegular R v)
    (he : joinContEnergy v (joinContDisk R) ≤ H) : JoinContHomotopy R S H v v (fun _ => v) := by
  refine ⟨rfl, rfl, fun _ _ => ⟨hv, fun _ _ => rfl, he⟩, ?_, ?_, 0, le_rfl, ?_⟩
  · exact hv.1.continuousOn.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  · exact (hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  · intro s hs t ht x hx; simp

theorem joinContHomotopyCalculus : JoinContHomotopyCalculus.Stmt := by
  rintro R S H v w p ⟨p0, p1, hp, cp, dp, K, hK, lp⟩
  have h1 := hp 1 (by simp)
  rw [p1] at h1
  have mm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have cm : ContinuousOn (fun tx : ℝ × E2 => (1 - tx.1, tx.2))
      (Icc 0 1 ×ˢ joinContRegion R) := by fun_prop
  refine ⟨h1.1, h1.2.2, h1.2.1, ⟨by simp [p1], by simp [p0], ?_, ?_, ?_, K, hK, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨a, b, c⟩ := hp _ (mm t ht)
    exact ⟨a, b.trans h1.2.1.symm, c⟩
  · exact cp.comp cm (fun x hx => ⟨mm _ hx.1, hx.2⟩)
  · exact dp.comp cm (fun x hx => ⟨mm _ hx.1, hx.2⟩)
  · intro s hs t ht x hx
    have := lp _ (mm s hs) _ (mm t ht) x hx
    rwa [show 1 - s - (1 - t) = -(s - t) by ring, abs_neg] at this
  · intro S' H' hS hH
    exact ⟨p0, p1, fun t ht => ⟨(hp t ht).1, (hp t ht).2.1.mono (compl_subset_compl.2 hS),
      (hp t ht).2.2.trans hH⟩, cp, dp, K, hK, lp⟩

theorem joinCont_density_nonneg (q : E2 → Amb 3) (x : E2) : 0 ≤ insertionEnergyDensity q x := by
  unfold insertionEnergyDensity
  positivity

theorem joinCont_energy_nonneg (v : JoinContField) (S : Set E2) : 0 ≤ joinContEnergy v S :=
  integral_nonneg fun x => joinCont_density_nonneg v x

theorem joinCont_density_congr {u v : JoinContField} {U : Set E2} (hU : IsOpen U) (h : EqOn u v U)
    {x : E2} (hx : x ∈ U) : insertionEnergyDensity u x = insertionEnergyDensity v x := by
  unfold insertionEnergyDensity
  rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

theorem joinCont_density_cont {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v) :
    ContinuousOn (insertionEnergyDensity v) (joinContRegion R) := by
  have h := hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  unfold insertionEnergyDensity
  refine ContinuousOn.div_const (continuousOn_finsetSum _ fun i _ => ?_) _
  exact ((h.clm_apply continuousOn_const).norm).pow 2

theorem joinCont_density_int {R ρ : ℝ} (hρ : ρ < R + 2)
    {v : JoinContField} (hv : JoinContRegular R v)
    {S : Set E2} (hS : S ⊆ joinContDisk ρ) : IntegrableOn (insertionEnergyDensity v) S := by
  refine IntegrableOn.mono_set ?_ hS
  exact ((joinCont_density_cont hv).mono (Metric.closedBall_subset_ball hρ)).integrableOn_compact
    (isCompact_closedBall _ _)
/-- Changes on S are seen by the energy on S only. -/
theorem joinCont_energy_split {R : ℝ} {v w : JoinContField} (hv : JoinContRegular R v)
    (hw : JoinContRegular R w) {S : Set E2} (hS : MeasurableSet S) (hf : volume (frontier S) = 0)
    (h : EqOn w v Sᶜ) {T : Set E2} (hT : MeasurableSet T) (hTR : T ⊆ joinContDisk (R + 1)) :
    joinContEnergy w T - joinContEnergy v T =
      joinContEnergy w (T ∩ S) - joinContEnergy v (T ∩ S) := by
  have iw := joinCont_density_int (by linarith) hw hTR
  have iv := joinCont_density_int (by linarith) hv hTR
  have e : joinContEnergy w (T \ S) = joinContEnergy v (T \ S) := by
    refine setIntegral_congr_ae (hT.diff hS) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hf] with x hx hxS
    refine joinCont_density_congr (U := interior Sᶜ) isOpen_interior (h.mono interior_subset) ?_
    by_contra hc
    refine hx ?_
    rw [← frontier_compl]
    exact ⟨subset_closure hxS.2, hc⟩
  have a := integral_inter_add_sdiff hS iw
  have b := integral_inter_add_sdiff hS iv
  unfold joinContEnergy at *
  linarith

theorem joinCont_energy_mono {R ρ : ℝ} (hρ : ρ < R + 2)
    {v : JoinContField} (hv : JoinContRegular R v)
    {S T : Set E2} (hST : S ⊆ T) (hT : T ⊆ joinContDisk ρ) :
    joinContEnergy v S ≤ joinContEnergy v T :=
  setIntegral_mono_set (joinCont_density_int hρ hv hT)
    (ae_of_all _ fun x => joinCont_density_nonneg v x) hST.eventuallyLE

theorem joinCont_ball_frontier (r : ℝ) : volume (frontier (Metric.ball (0 : E2) r)) = 0 :=
  measure_mono_null Metric.frontier_ball_subset_sphere (Measure.addHaar_sphere volume _ _)


private theorem regionCover {R R' : ℝ} (hle : R ≤ R') :
    joinContRegion R ∪ (joinContRegion R' \ joinContDisk R) = joinContRegion R' := by
  apply Subset.antisymm
  · intro x hx
    rcases hx with hx | hx
    · exact Metric.ball_subset_ball (by linarith) hx
    · exact hx.1
  · intro x hx
    by_cases h : x ∈ joinContRegion R
    · exact Or.inl h
    · right
      refine ⟨hx, fun hd => h ?_⟩
      exact Metric.closedBall_subset_ball (by linarith) hd

private theorem regularExtend {R R' : ℝ} (hle : R ≤ R') {v w : JoinContField}
    (hv : JoinContRegular R' v) (hw : JoinContRegular R w)
    (he : EqOn w v (joinContDisk R)ᶜ) : JoinContRegular R' w := by
  rw [JoinContRegular, ← regionCover hle]
  have ho : IsOpen (joinContRegion R' \ joinContDisk R) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have he' : EqOn w v (joinContRegion R' \ joinContDisk R) := he.mono fun _ hx => hx.2
  refine ⟨hw.1.union_of_isOpen ((hv.1.mono sdiff_subset).congr he') Metric.isOpen_ball ho, ?_⟩
  rintro x (hx | hx)
  · exact hw.2 x hx
  · rw [he' hx]
    exact hv.2 x hx.1

/-- Extending both fields adds the same energy to each side. -/
private theorem energyExtend {R R' : ℝ} (hle : R ≤ R') {v w : JoinContField}
    (hv : JoinContRegular R' v) (hw : JoinContRegular R' w)
    (he : EqOn w v (joinContDisk R)ᶜ) :
    joinContEnergy w (joinContDisk R') = joinContEnergy w (joinContDisk R) +
      (joinContEnergy v (joinContDisk R') - joinContEnergy v (joinContDisk R)) := by
  have hd : joinContDisk R ⊆ joinContDisk R' := Metric.closedBall_subset_closedBall hle
  have h := joinCont_energy_split hv hw Metric.isClosed_closedBall.measurableSet
    (measure_mono_null Metric.frontier_closedBall_subset_sphere
      (Measure.addHaar_sphere volume (0 : E2) R)) he Metric.isClosed_closedBall.measurableSet
    (Metric.closedBall_subset_closedBall (by linarith : R' ≤ R' + 1))
  change joinContEnergy w (joinContDisk R') - joinContEnergy v (joinContDisk R') =
    joinContEnergy w (joinContDisk R' ∩ joinContDisk R) -
      joinContEnergy v (joinContDisk R' ∩ joinContDisk R) at h
  rw [inter_eq_right.mpr hd] at h
  linarith

private theorem continuousOnSpatialCover {A : Type*} [TopologicalSpace A] {R R' : ℝ}
    (hle : R ≤ R') {f : ℝ × E2 → A}
    (h : ContinuousOn f (Icc 0 1 ×ˢ joinContRegion R))
    (h' : ContinuousOn f (Icc 0 1 ×ˢ (joinContRegion R' \ joinContDisk R))) :
    ContinuousOn f (Icc 0 1 ×ˢ joinContRegion R') := by
  have ho : IsOpen (joinContRegion R' \ joinContDisk R) :=
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  intro p hp
  have hs : p.2 ∈ joinContRegion R ∪ (joinContRegion R' \ joinContDisk R) :=
    (regionCover hle).symm ▸ hp.2
  rcases hs with hs | hs
  · apply (h p ⟨hp.1, hs⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_snd.continuousAt
        (Metric.isOpen_ball.mem_nhds hs))] with x hx hx'
    exact ⟨hx.1, hx'⟩
  · apply (h' p ⟨hp.1, hs⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_snd.continuousAt (ho.mem_nhds hs))] with x hx hx'
    exact ⟨hx.1, hx'⟩

private theorem homotopyExtend {R R' : ℝ} (hle : R ≤ R') {S : Set E2}
    (hS : S ⊆ Metric.ball 0 R) {H : ℝ} {v w ref : JoinContField} {p : ℝ → JoinContField}
    (href : JoinContRegular R' ref) (hvr : EqOn v ref Sᶜ) (h : JoinContHomotopy R S H v w p) :
    JoinContHomotopy R' S
      (H + joinContEnergy ref (joinContDisk R') - joinContEnergy ref (joinContDisk R)) v w p := by
  obtain ⟨p0, p1, hp, cp, dp, K, hK, lp⟩ := h
  have hs : (joinContDisk R)ᶜ ⊆ Sᶜ :=
    compl_subset_compl.2 (hS.trans Metric.ball_subset_closedBall)
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : EqOn (p t) ref (joinContDisk R)ᶜ :=
    ((hp t ht).2.1.trans hvr).mono hs
  have he' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      EqOn (fun x => fderiv ℝ (p t) x) (fderiv ℝ ref) (joinContDisk R)ᶜ :=
    fun _ hx => ((he t ht).eventuallyEq_of_mem
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)).fderiv_eq
  refine ⟨p0, p1, ?_, continuousOnSpatialCover hle cp ?_,
    continuousOnSpatialCover hle dp ?_, K, hK, ?_⟩
  · intro t ht
    have hr := regularExtend hle href (hp t ht).1 (he t ht)
    refine ⟨hr, (hp t ht).2.1, ?_⟩
    rw [energyExtend hle href hr (he t ht)]
    linarith [(hp t ht).2.2]
  · have hc := href.1.continuousOn.comp continuous_snd.continuousOn
        (fun (z : ℝ × E2) (hz : z ∈ Icc 0 1 ×ˢ (joinContRegion R' \ joinContDisk R)) => hz.2.1)
    exact hc.congr (fun z hz => he z.1 hz.1 hz.2.2)
  · have hc := (href.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).comp
        continuous_snd.continuousOn
        (fun (z : ℝ × E2) (hz : z ∈ Icc 0 1 ×ˢ (joinContRegion R' \ joinContDisk R)) => hz.2.1)
    exact hc.congr (fun z hz => he' z.1 hz.1 hz.2.2)
  · intro s hst t htt x _
    by_cases hx : x ∈ joinContRegion R
    · exact lp s hst t htt x hx
    · have hx' : x ∉ joinContDisk R := fun hd =>
        hx (Metric.closedBall_subset_ball (by linarith) hd)
      rw [he s hst hx', he t htt hx', sub_self, norm_zero]
      positivity

private theorem insertionFixed {ψ D R S v w} (h : JoinContInsertion ψ D R S v w) :
    EqOn v w Sᶜ :=
  let ⟨_, _, _, _, _, _, _, _, hS, _, _, he, _⟩ := h
  he.mono (compl_subset_compl.2 hS)

private theorem chainFixed {ψ D R S H n v w} (h : JoinContChain ψ D R S H n v w) :
    EqOn w v Sᶜ := by
  induction h with
  | refl _ _ => exact fun _ _ => rfl
  | hom p h =>
    have he := (h.2.2.1 1 (by simp)).2.1
    rwa [h.2.1] at he
  | jump _ _ _ _ h =>
    exact h.elim (fun h' => (insertionFixed h').symm) insertionFixed
  | trans _ _ ih1 ih2 => exact ih2.trans ih1

private theorem insertionExtend {ψ D R R' S v w} (hle : R ≤ R')
    (hv : JoinContRegular R' v) (hw : JoinContRegular R' w)
    (h : JoinContInsertion ψ D R S v w) : JoinContInsertion ψ D R' S v w := by
  obtain ⟨z, t, d, a, o, ht, hD, hd, hZ, hS, hforms, he, hg⟩ := h
  have he' : EqOn w v (joinContDisk R)ᶜ :=
    he.symm.mono (compl_subset_compl.2
      (hZ.trans (hS.trans Metric.ball_subset_closedBall)))
  have heq := energyExtend hle hv hw he'
  refine ⟨z, t, d, a, o, ht, hD, hd, hZ, hS.trans (Metric.ball_subset_ball hle), hforms, he, ?_⟩
  linarith

/-- Extend a chain over the larger disk using the unchanged exterior of its start. -/
theorem joinContChainExtend : JoinContChainExtend.Stmt := by
  intro ψ D R R' S H n v w hle hS hv h
  have go : ∀ {n u w}, JoinContChain ψ D R S H n u w → EqOn u v Sᶜ →
      JoinContChain ψ D R' S
        (H + joinContEnergy v (joinContDisk R') - joinContEnergy v (joinContDisk R)) n u w := by
    intro n u w hc
    induction hc with
    | refl hr hH =>
      intro he
      have he' := he.mono (compl_subset_compl.2 (hS.trans Metric.ball_subset_closedBall))
      have hr' := regularExtend hle hv hr he'
      exact .refl hr' (by linarith [energyExtend hle hv hr' he'])
    | hom p hp =>
      exact fun he => .hom p (homotopyExtend hle hS hv he hp)
    | jump hu hw eu ew hp =>
      intro he
      have hew := (hp.elim (fun h' => (insertionFixed h').symm) insertionFixed).trans he
      have hs : (joinContDisk R)ᶜ ⊆ Sᶜ :=
        compl_subset_compl.2 (hS.trans Metric.ball_subset_closedBall)
      have hu' := regularExtend hle hv hu (he.mono hs)
      have hw' := regularExtend hle hv hw (hew.mono hs)
      exact .jump hu' hw' (by linarith [energyExtend hle hv hu' (he.mono hs)])
        (by linarith [energyExtend hle hv hw' (hew.mono hs)])
        (hp.imp (insertionExtend hle hu' hw') (insertionExtend hle hw' hu'))
    | trans h₁ _ ih₁ ih₂ =>
      exact fun he => .trans (ih₁ he) (ih₂ ((chainFixed h₁).trans he))
  exact go h (fun _ _ => rfl)

end SigmaModel
