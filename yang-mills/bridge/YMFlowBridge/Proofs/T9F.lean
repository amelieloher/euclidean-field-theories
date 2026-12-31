/-
Uses OpenAI's YM library (Apache License 2.0).
-/
import YMFlowBridge.Assembly

noncomputable section

namespace Bridge.T9F

open YMFlow MeasureTheory YM.RG YM.RG.Supply

private theorem side_eq {n : ℕ} {p : Sheet (G n)} {b : ℕ+} (F : YM.HS.PrefixFamily p b)
    {nn v k : ℕ} {L' : ℕ+} (hp : ((F.levels nn).S.period v).val = L') :
    sideAt b b.pos nn L' k = (F.levels nn).S.side (nn - k) v := by
  apply PNat.eq
  rw [F.side nn (nn - k) v (Nat.sub_le ..)]
  rw [F.periods] at hp
  change _ * _ = _
  rw [hp, mul_comm]

private theorem op_eq {n : ℕ} {p : Sheet (G n)} {b : ℕ+} (F : YM.HS.PrefixFamily p b)
    (hfirst : p.first = 4) (hb3 : 3 ≤ b.val) (ho : Odd b.val)
    {nn i v : ℕ} (hi : i < nn)
    (h : ((F.levels nn).S.side (i + 1) v).val = b.val * ((F.levels nn).S.side i v).val) :
    (F.levels nn).clock.op i v = stepData p.kernel b hb3 ho h := by
  have hpatch : ((F.levels nn).clock.op i v).patch = patchOf b hb3 ho := by
    unfold Calendar.op patchOf
    change Patch.mk _ _ _ _ _ = Patch.mk _ _ _ _ _
    exact Patch.mk.injEq .. |>.mpr ⟨F.block nn i hi, (F.index nn (i + 1) hi).trans hfirst⟩
  cases e : (F.levels nn).clock.op i v with
  | mk patch kernel sizes =>
    rw [e] at hpatch
    have hk : kernel = p.kernel := by
      exact (congrArg StepData.kernel e).symm.trans (F.kernel nn)
    subst kernel
    cases hpatch
    rfl

private theorem read_cont {n : ℕ} {L : ℕ+} :
    Continuous (read : Field (Torus L) (SU (n + 2)) → YM.Wilson.Config (G n) L) := by
  apply continuous_pi
  intro e
  exact ((continuous_subtype_val.subtype_mk _).subtype_mk _).comp
    (continuous_apply e)

private theorem bare_eq {n : ℕ} (h0d : T0d.Stmt) {L : ℕ+} (β : ℝ)
    (U : Field (Torus L) (SU (n + 2))) :
    YM.Wilson.bare β (read U) = Real.exp (-(β * wilsonAction U)) := by
  unfold YM.Wilson.bare YM.Wilson.energy wilsonAction
  rw [← neg_mul]
  congr 3
  funext p
  rw [← (h0d n (hol U p)).1]
  congr 1
  simp [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel, YM.Lattice.Step.vec, YM.Lattice.posDir, YM.Lattice.negDir, YM.Lattice.Step.read, YM.Lattice.Step.used,
    hol, read, toEl_mul, toEl_inv, mul_assoc, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rfl
open scoped ENNReal
open YM.Wilson (Config prior bare)

private def law {n : ℕ} {L s : ℕ+} (h : L = s) (f : Config (G n) s → ℝ) (Z : ℝ) :
    Measure (Field (Torus L) (SU (n + 2))) :=
  (haarField (N := n + 2) L).withDensity fun U => ENNReal.ofReal (f (read (castField h U)) / Z)

private theorem mix {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] (μ : Measure X) (η : Measure Y) (ν : Measure W)
    [SFinite μ] [SFinite η] [SFinite ν]
    (g : X → W → Y) (hg : Measurable fun p : X × W => g p.1 p.2)
    (w : X → ℝ≥0∞) (hw : Measurable w) (d : X → Y → ℝ≥0∞)
    (hd : Measurable fun p : X × Y => d p.1 p.2)
    (hs : ∀ x, ν.map (g x) = η.withDensity (d x)) :
    ((μ.withDensity w).prod ν).map (fun p => g p.1 p.2) =
      η.withDensity fun y => ∫⁻ x, w x * d x y ∂μ := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA), withDensity_apply _ hA]
  have hsection (x : X) :
      ν (Prod.mk x ⁻¹' ((fun p => g p.1 p.2) ⁻¹' A)) = ∫⁻ y in A, d x y ∂η := by
    have hm : Measurable (g x) := hg.comp (measurable_const.prodMk measurable_id)
    exact (Measure.map_apply hm hA).symm.trans (by rw [hs, withDensity_apply _ hA])
  simp_rw [hsection]
  rw [lintegral_withDensity_eq_lintegral_mul μ hw
    (Measurable.lintegral_prod_right (ν := η.restrict A) hd)]
  have he (x : X) : w x * (∫⁻ y in A, d x y ∂η) = ∫⁻ y in A, w x * d x y ∂η :=
    (lintegral_const_mul _ (hd.comp (measurable_const.prodMk measurable_id))).symm
  simp_rw [Pi.mul_apply, he]
  let a := fun p : X × Y => w p.1 * d p.1 p.2
  have ha : Measurable a := (hw.comp measurable_fst).mul hd
  rw [← lintegral_prod a ha.aemeasurable, lintegral_prod_symm' a ha]

private theorem measurable_noise_map {X W E H : Type*}
    [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace H] [Mul H] [MeasurableMul₂ H]
    (q : X × W → E → H) (hq : Measurable q) :
    Measurable fun x : X × ((E → H) × W) => fun e => x.2.1 e * q (x.1, x.2.2) e := by
  apply measurable_pi_iff.mpr
  intro e
  have h1 : Measurable fun x : X × ((E → H) × W) => x.2.1 e :=
    (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
  have he : Measurable fun x : X × ((E → H) × W) => (x.1, x.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact h1.mul ((measurable_pi_apply e).comp (hq.comp he))

private theorem push_weight {n : ℕ} (h0e : T0e.Stmt) {c f : ℕ+}
    (S : StepData c f) (γ : ℝ) (hk : S.IsKernel γ (G n))
    (F : Config (G n) f → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hF : Continuous F) (hpos : ∀ U, 0 ≤ F U) (V : Config (G n) c) :
    (∫⁻ U : Field (Torus f) (SU (n + 2)),
      ENNReal.ofReal (F (read U) / Z) * ENNReal.ofReal (S.density γ (read U) V) ∂haarField f) =
      ENNReal.ofReal (S.push γ F V / Z) := by
  have hFi : Integrable F (prior (G n) f) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Integrable (fun U => (S.density γ U V • F U) / Z) (prior (G n) f) :=
    (StepData.push_slice hk V F hFi).div_const Z
  have hn (U : Config (G n) f) : 0 ≤ (S.density γ U V • F U) / Z :=
    div_nonneg (mul_nonneg (hk.positive U _) (hpos U)) hZ.le
  have hmeas : Measurable fun U : Config (G n) f =>
      ENNReal.ofReal ((S.density γ U V * F U) / Z) :=
    (((hk.meas.comp (measurable_id.prodMk measurable_const)).mul hF.measurable).div_const Z).ennreal_ofReal
  calc
    _ = ∫⁻ U, ENNReal.ofReal ((S.density γ U V * F U) / Z) ∂prior (G n) f := by
      rw [← (h0e n).2 f, lintegral_map hmeas (read_cont (n := n) (L := f)).measurable]
      apply lintegral_congr
      intro U
      rw [← ENNReal.ofReal_mul (div_nonneg (hpos _) hZ.le), div_mul_eq_mul_div, mul_comm (F _)]
    _ = _ := by
      have hh := ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall hn)
      rw [integral_div] at hh
      simpa only [smul_eq_mul, StepData.push] using hh.symm

private theorem push_law {n : ℕ} (h0e : T0e.Stmt) (h6 : T6c.Stmt n)
    (p : Sheet (G n)) (hp : p.kernel.penalty = 1) (b : ℕ+) (hb3 : 3 ≤ b.val)
    (ho : Odd b.val) {c f : ℕ+} (h : f.val = b.val * c.val)
    (hq : Measurable fun x : Field (Torus f) (SU (n + 2)) × Ω c =>
      Q (n := n) p.kernel b hb3 ho (Lc := c) (Lf := f) h x.1 x.2)
    (γ : ℝ) (F : Config (G n) f → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hF : Continuous F) (hpos : ∀ U, 0 ≤ F U)
    (hk : (stepData p.kernel b hb3 ho (Lc := c) (Lf := f) h).IsKernel γ (G n)) :
    blockLaw (N := n + 2) (b := b.val) h (Q (n := n) p.kernel b hb3 ho (Lc := c) (Lf := f) h) hq γ (law (n := n) rfl F Z) =
      law (n := n) rfl ((stepData p.kernel b hb3 ho (Lc := c) (Lf := f) h).push γ F) Z := by
  let S := stepData p.kernel b hb3 ho (Lc := c) (Lf := f) h
  let ν := (noiseField (n + 2) c γ).prod (omegaLaw c)
  let g := fun (U : Field (Torus f) (SU (n + 2))) (x : Field (Torus c) (SU (n + 2)) × Ω c) =>
    fun e => x.1 e * Q (n := n) p.kernel b hb3 ho (Lc := c) (Lf := f) h U x.2 e
  have hg : Measurable (fun x : Field (Torus f) (SU (n + 2)) ×
      (Field (Torus c) (SU (n + 2)) × Ω c) => g x.1 x.2) :=
    measurable_noise_map (fun x : Field (Torus f) (SU (n + 2)) × Ω c =>
      Q (n := n) p.kernel b hb3 ho h x.1 x.2) hq
  let X := Field (Torus f) (SU (n + 2))
  let Y := Field (Torus c) (SU (n + 2))
  let rf : X → Config (G n) f := @read (Torus f) n
  let rc : Y → Config (G n) c := @read (Torus c) n
  have hrf : Continuous rf := read_cont (n := n) (L := f)
  have hrc : Continuous rc := read_cont (n := n) (L := c)
  have hpair : Measurable fun x : X × Y => (rf x.1, rc x.2) :=
    (hrf.measurable.comp measurable_fst).prodMk (hrc.measurable.comp measurable_snd)
  have hnative : Measurable fun x : Config (G n) f × Config (G n) c =>
      S.density γ x.1 x.2 := hk.meas
  have hd : Measurable fun x : X × Y => S.density γ (rf x.1) (rc x.2) := by
    let D : Config (G n) f × Config (G n) c → ℝ := fun x => S.density γ x.1 x.2
    let P : X × Y → Config (G n) f × Config (G n) c := fun x => (rf x.1, rc x.2)
    change Measurable (D ∘ P)
    have hD : Measurable D := hnative
    have hP : Measurable P := hpair
    exact hD.comp hP
  haveI := isProbabilityMeasure_haarField (n + 2) c
  haveI : IsFiniteMeasure ν := by
    let U : Field (Torus f) (SU (n + 2)) := 1
    have ht := h6 p hp b hb3 ho (Lc := c) (Lf := f) h γ U
    change ν.map (g U) = _ at ht
    have hm : Measurable (g U) :=
      hg.comp (measurable_const.prodMk measurable_id : Measurable (Prod.mk U))
    have hmap : ν.map (g U) Set.univ = ν Set.univ := by
      rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    refine ⟨?_⟩
    rw [← hmap, ht,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    obtain ⟨C, hC⟩ := hk.bound
    exact (lintegral_mono (g := fun _ => ENNReal.ofReal C)
      fun V => ENNReal.ofReal_le_ofReal (hC (rf U) (rc V))).trans_lt (by simp)
  have hw : Measurable fun U : Field (Torus f) (SU (n + 2)) => ENNReal.ofReal (F (rf U) / Z) :=
    ((hF.comp hrf).div_const Z).measurable.ennreal_ofReal
  haveI := isProbabilityMeasure_haarField (n + 2) f
  change (((haarField f).withDensity fun U => ENNReal.ofReal (F (rf U) / Z)).prod ν).map
    (fun x => g x.1 x.2) = _
  rw [mix (haarField f) (haarField c) ν g hg _ hw _ hd.ennreal_ofReal
    (fun U => h6 p hp b hb3 ho (Lc := c) (Lf := f) h γ U)]
  unfold law
  congr 1
  funext V
  exact push_weight h0e S γ hk F Z hZ hF hpos (rc V)

private theorem mass_pos {n : ℕ} {s : ℕ+} (f : Config (G n) s → ℝ)
    (hc : Continuous f) (hp : ∀ U, 0 < f U) : 0 < ∫ U, f U ∂prior (G n) s := by
  rw [integral_pos_iff_support_of_nonneg (fun U => (hp U).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hs : Function.support f = Set.univ := Set.eq_univ_of_forall fun U => (hp U).ne'
  simp [hs]

private theorem initial_law {n : ℕ} (h0d : T0d.Stmt) (h0e : T0e.Stmt) {L s : ℕ+} (h : L = s)
    (u : Rep (G n) s) (hu : u.eval = bare u.beta) :
    wilsonLaw L u.beta = law h u.eval (repMass u) := by
  subst L
  have hz : repMass u = ∫ U : Field (Torus s) (SU (n + 2)),
      Real.exp (-(u.beta * wilsonAction U)) ∂haarField s := by
    unfold repMass
    rw [← (h0e n).2 s, integral_map read_cont.measurable.aemeasurable]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simpa only [hu] using bare_eq h0d u.beta U)
    · exact (hu ▸ YM.Wilson.bare_cont u.beta).aestronglyMeasurable
  simp only [wilsonLaw, Measure.tilted, law, castField_rfl, hz, hu, bare_eq h0d]

private theorem energy_of_law {n : ℕ} {L s : ℕ+} (h : L = s) (u : Rep (G n) s)
    (hp : ∀ U, 0 < u.eval U) (hc : Continuous u.eval) :
    IsEnergy (law h u.eval (repMass u)) (repEnergyAt u h (Real.log (repMass u))) := by
  subst L
  refine ⟨?_, ?_⟩
  · exact ((hc.comp read_cont).log (fun U => (hp (read U)).ne')).neg.add continuous_const
  · unfold law
    congr 1
    funext U
    simp only [repEnergyAt, repEnergy, castField_rfl, neg_add, neg_neg, Real.exp_add,
      Real.exp_neg, Real.exp_log (hp (read U)), div_eq_mul_inv]
    rw [Real.exp_log (show 0 < repMass u from mass_pos u.eval hc hp)]

private theorem advance {n : ℕ} (h0e : T0e.Stmt) (h6 : T6c.Stmt n)
    (p : Sheet (G n)) (hp : p.kernel.penalty = 1) (b : ℕ+) (hb3 : 3 ≤ b.val)
    (ho : Odd b.val) {c f c' f' : ℕ+} (hc : c = c') (hf : f = f')
    (h : f.val = b.val * c.val) (h' : f'.val = b.val * c'.val)
    (hq : Measurable fun x : Field (Torus f) (SU (n + 2)) × Ω c =>
      Q (n := n) p.kernel b hb3 ho h x.1 x.2)
    (γ : ℝ) (F : Config (G n) f' → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (hF : Continuous F) (hpos : ∀ U, 0 ≤ F U)
    (hk : (stepData p.kernel b hb3 ho h').IsKernel γ (G n)) :
    blockLaw (N := n + 2) h (Q (n := n) p.kernel b hb3 ho h) hq γ (law hf F Z) =
      law hc ((stepData p.kernel b hb3 ho h').push γ F) Z := by
  subst c
  subst f
  exact push_law h0e h6 p hp b hb3 ho h' hq γ F Z hZ hF hpos hk

private theorem law_at_eq {n : ℕ} (s : ℕ → ℕ+) (us : ∀ i, Rep (G n) (s i))
    {i j : ℕ} (e : i = j) {L : ℕ+} (h : L = s i) :
    law h (us i).eval (repMass (us i)) =
      law (h.trans (congrArg s e)) (us j).eval (repMass (us j)) := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem run_law (n : ℕ) (h0b : T0b.Stmt) (h0d : T0d.Stmt) (h0e : T0e.Stmt)
    (h6 : T6c.Stmt n) (h8 : T8.Stmt)
    (p : Sheet (G n)) (hfirst : p.first = 4) (hpen : p.kernel.penalty = 1)
    (b : ℕ+) (hb3 : 3 ≤ b.val) (ho : Odd b.val) (F : YM.HS.PrefixFamily p b)
    (hQ : ∀ {Lc Lf : ℕ+} (h : Lf.val = b.val * Lc.val),
      Measurable fun x : Field (Torus Lf) (SU (n + 2)) × Ω Lc =>
        Q (n := n) p.kernel b hb3 ho h x.1 x.2)
    (nn v : ℕ) (L' : ℕ+) (hp : ((F.levels nn).S.period v).val = L')
    (us : ∀ i, Rep (G n) ((F.levels nn).S.side i v))
    (htop : (us nn).eval = bare (us nn).beta)
    (hrelay : ∀ i, i < nn → (∀ j, i < j → j ≤ nn →
      (us j).beta ∈ Shoot.band (F.levels nn) j) →
      (F.R nn).Relays nn i v (us i) (us (i + 1)))
    (βs : ℕ → ℝ) (hb : ∀ k, βs k = (us (nn - k)).beta) (k : ℕ)
    (hk : Defined (n + 2) b F.bar nn βs k) :
    (∀ U, 0 < (us (nn - k)).eval U) ∧ Continuous (us (nn - k)).eval ∧
      flowLaw b b.pos F.bar (Q (n := n) p.kernel b hb3 ho) hQ nn L' βs k hk =
        law (side_eq F hp) (us (nn - k)).eval (repMass (us (nn - k))) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    refine ⟨fun U => ?_, ?_, ?_⟩
    · rw [htop]; exact YM.Wilson.bare_pos _ _
    · rw [htop]; exact YM.Wilson.bare_cont _
    · rw [flowLaw, hb 0, Nat.sub_zero]
      have he : sideAt b b.pos nn L' 0 = (F.levels nn).S.side nn v := by
        simpa only [Nat.sub_zero] using side_eq F (k := 0) hp
      exact initial_law (n := n) h0d h0e he (us nn) htop
  | succ k ih =>
    obtain ⟨hpos, hcont, hlaw⟩ := ih hk.prev
    let i := nn - (k + 1)
    have hi : i < nn := by dsimp [i]; have := hk.1; omega
    have e : nn - k = i + 1 := by dsimp [i]; have := hk.1; omega
    have hs : ((F.levels nn).S.side (i + 1) v).val = b.val * ((F.levels nn).S.side i v).val := by
      have hh := sideAt_succ b b.pos L' hk.lt
      rw [side_eq F hp, side_eq F hp, e] at hh
      exact hh
    have hr := hrelay i hi (fun j hj hj' => by
      have h := hk.2 (nn - j) (by dsimp [i] at hj; have := hk.1; omega)
      rw [hseq_eq_hat h0b F (Nat.sub_le nn j), hb, Nat.sub_sub_self hj'] at h
      exact h)
    have hb' : βs k = (us (i + 1)).beta := by rw [hb, e]
    rw [e] at hpos hcont
    have hbranch := ((F.levels nn).blocks i v).branches
    obtain ⟨hpo, hco, hmass⟩ := h8 _ hbranch _ _ hpos
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    change (∀ U, 0 < (us i).eval U) ∧ Continuous (us i).eval ∧ _
    refine ⟨hr.link ▸ hpo, hr.link ▸ hco, ?_⟩
    have hZ : repMass (us i) = repMass (us (i + 1)) := by
      simpa only [repMass, hr.link] using hmass
    rw [flowLaw, hlaw, hZ, hb']
    rw [hr.link]
    let hf := side_eq F (k := k) hp
    rw [law_at_eq (fun j => (F.levels nn).S.side j v) us e hf]
    have hop := op_eq F hfirst hb3 ho hi hs
    rw [hop]
    have hk' := (F.levels nn).transition_mass i v (us (i + 1)).beta
    rw [hop] at hk'
    exact advance h0e h6 p hpen b hb3 ho (side_eq F (k := k + 1) hp)
      (hf.trans (congrArg (fun j => (F.levels nn).S.side j v) e))
      (sideAt_succ b b.pos L' hk.lt) hs (hQ _) _ _ _ (mass_pos _ hcont hpos) hcont
      (fun U => (hpos U).le) hk'

theorem proof (n : ℕ) (h0b : T0b.Stmt) (h0d : T0d.Stmt) (h0e : T0e.Stmt)
    (h6 : T6c.Stmt n) (h8 : T8.Stmt) : T9F.Stmt n := by
  intro p hfirst hpen b hb3 ho F hQ nn v L' hp us htop hrelay βs hb m hm
  obtain ⟨hpos, hcont, hlaw⟩ :=
    run_law n h0b h0d h0e h6 h8 p hfirst hpen b hb3 ho F hQ nn v L' hp us htop hrelay βs hb _ hm
  exact ⟨side_eq F hp, hpos, hcont, hlaw ▸ energy_of_law (side_eq F hp) _ hpos hcont⟩

end Bridge.T9F
