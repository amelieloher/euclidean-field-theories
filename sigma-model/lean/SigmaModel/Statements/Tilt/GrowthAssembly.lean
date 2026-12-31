module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.Growth
public import SigmaModel.Statements.Cal.Support
public import Mathlib.Analysis.PSeries

/-!
# l.tilt.growth, assembly (P2:L5434–5446, L5524–5532)
`TiltGrowth` follows from `TiltGrowthStep`, `TiltReciprocalSum` and
`CalReverseStepSupport`: the steps are iterated from the fine end towards the coarse end, a
bounded factor is left at every omitted step and at every step below the strength threshold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Tilt SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.Tilt.GrowthAsm

noncomputable section

/-! ## The local cost is bounded on every torus -/

def w1 (k : ℤ) : ℝ := ((1 + (k.natAbs : ℝ))^2)⁻¹

theorem w1_pos (k : ℤ) : 0 < w1 k := by unfold w1; positivity

theorem summable_w1 : Summable w1 := by
  have h : Summable fun n : ℕ => ((1 + (n : ℝ))^2)⁻¹ := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (one_lt_two))
    refine this.congr fun n => ?_
    push_cast; ring_nf
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa [w1] using h
  · simpa [w1] using h

def lat {R : ℕ} (z : Site R R) : ℝ := w1 z.1.valMinAbs * w1 z.2.valMinAbs

theorem sum_lat (R : ℕ) [NeZero R] : ∑ z : Site R R, lat z ≤ (∑' k, w1 k)^2 := by
  have h1 : ∑ δ : ZMod R, w1 δ.valMinAbs ≤ ∑' k, w1 k := by
    classical
    have hinj : Function.Injective (ZMod.valMinAbs : ZMod R → ℤ) := by
      intro a b h
      rw [← ZMod.coe_valMinAbs a, ← ZMod.coe_valMinAbs b, h]
    rw [← Finset.sum_image (s := Finset.univ) (f := w1) (fun a _ b _ h => hinj h)]
    exact summable_w1.sum_le_tsum _ fun k _ => (w1_pos k).le
  have h2 : ∑ z : Site R R, lat z = (∑ δ : ZMod R, w1 δ.valMinAbs)^2 := by
    unfold lat
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [h2]
  have : 0 ≤ ∑ δ : ZMod R, w1 δ.valMinAbs := Finset.sum_nonneg fun δ _ => (w1_pos _).le
  gcongr

theorem pow_le_lat {R : ℕ} (z : Site R R) (d : ℕ)
    (hd : d = z.1.valMinAbs.natAbs + z.2.valMinAbs.natAbs) : ((1 + (d : ℝ))^4)⁻¹ ≤ lat z := by
  subst hd
  unfold lat w1
  set a : ℝ := (z.1.valMinAbs.natAbs : ℝ)
  set b : ℝ := (z.2.valMinAbs.natAbs : ℝ)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  push_cast
  have h1 : (1+a)*(1+b) ≤ (1+(a+b))^2 := by nlinarith [mul_nonneg ha hb]
  calc (1+a)^2*(1+b)^2 = ((1+a)*(1+b))^2 := by ring
    _ ≤ ((1+(a+b))^2)^2 := by gcongr
    _ = _ := by ring

def costBound : ℝ := (∑' k, w1 k)^2 * (64*(∑' k, w1 k)^2)

theorem costBound_nonneg : 0 ≤ costBound := by unfold costBound; positivity

theorem sum_shift {R : ℕ} [NeZero R] (y : Site R R) (f : Site R R → ℝ) :
    ∑ z, f (y - z) = ∑ z, f z :=
  (Equiv.subLeft y).sum_comp f

theorem edgeCost_nonneg {R n : ℕ} [NeZero R] (v : Config (Site R R) n) (y : Site R R) :
    0 ≤ edgeCost v y := by
  unfold edgeCost
  exact Finset.sum_nonneg fun z _ => by positivity

theorem edgeCost_le {R n : ℕ} [NeZero R] (v : Config (Site R R) n) (y : Site R R) :
    edgeCost v y ≤ costBound := by
  have h1 : ∀ z, Grad.edgeVariation (fun x => (v x : Amb n)) z ^ 2 ≤ 64*(∑' k, w1 k)^2 := by
    intro z
    unfold Grad.edgeVariation
    rw [Real.sq_sqrt (Finset.sum_nonneg fun w _ => by split_ifs <;> positivity)]
    calc _ ≤ ∑ w : Site R R, 64 * lat (z - w) := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs with h
          · have hl := pow_le_lat (z - w) (siteDist z w) rfl
            rw [h] at hl
            have hn : ‖(v w : Amb n) - (v z : Amb n)‖ ≤ 2 := by
              have h1 : ‖(v w : Amb n)‖ = 1 := by simp
              have h2 : ‖(v z : Amb n)‖ = 1 := by simp
              linarith [norm_sub_le (v w : Amb n) (v z : Amb n)]
            have : ‖(v w : Amb n) - (v z : Amb n)‖^2 ≤ 2^2 := by gcongr
            norm_num at hl this ⊢
            linarith
          · have : 0 < lat (z - w) := mul_pos (w1_pos _) (w1_pos _)
            positivity
      _ ≤ _ := by
          rw [← Finset.mul_sum, sum_shift z lat]
          gcongr
          exact sum_lat R
  unfold edgeCost costBound
  calc _ ≤ ∑ z : Site R R, lat (y - z) * (64*(∑' k, w1 k)^2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        refine mul_le_mul ?_ (h1 z) (by positivity) (mul_pos (w1_pos _) (w1_pos _)).le
        refine le_trans ?_ (pow_le_lat (y - z) (siteDist y z) rfl)
        rw [Real.rpow_neg (by positivity)]
        apply inv_anti₀ (by positivity)
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (siteDist y z) : (0 : ℝ) ≤ _)])
          (by norm_num)
    _ ≤ _ := by
        rw [← Finset.sum_mul, sum_shift y lat]
        gcongr
        exact sum_lat R

/-! ## The reverse iteration -/

variable {s : Schedule} {hs : s.Valid}

/-- The part of the path gain read at levels below `m`. -/
def partGain (φ : ℝ → ℝ) (I : Finset (Fin s.J)) (y : ∀ i : Fin (s.J+1), s.LevelSite true i)
    (m : ℕ) (z : Cal.Run s true) : ℝ :=
  ∏ i ∈ I.filter (fun i => i.val < m), runGain (hs := hs) φ i (y i.succ) z

theorem gain_nonneg {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (v : Config g.X n) (y : g.Y) :
    0 ≤ gain g φ v y := inv_nonneg.mpr (norm_nonneg _)

theorem measurable_partGain (φ : ℝ → ℝ) (I : Finset (Fin s.J))
    (y : ∀ i : Fin (s.J+1), s.LevelSite true i) (m : ℕ) :
    Measurable (partGain (hs := hs) φ I y m) := by
  unfold partGain
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have hv : Measurable (Cal.Run.v (ref := true) (s := s) i.castSucc) := by
    unfold Cal.Run.v; fun_prop
  exact (measurable_gain (s.grid hs true i) φ (y i.succ)).comp hv

/-- Integration against the restarted run, one reverse step. -/
theorem restart_core {D : Chain s hs} (E : Cal.Reference D true) (i : Fin s.J)
    [IsMarkovKernel (E.givenV i.succ)] (V : Cal.Level s true i.succ)
    (μ : Measure (Cal.Level s true i.castSucc))
    (hrec : (E.givenV i.succ V).map (Cal.Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Cal.Run.prefix i.castSucc)) ∘ₘ μ)
    (F : Cal.Run s true → ℝ≥0∞) (hF : Measurable F)
    (hloc : ∀ z z' : Cal.Run s true, (∀ k ≤ i.castSucc, z.v k = z'.v k) → F z = F z') :
    ∫⁻ z, F z ∂E.givenV i.succ V = ∫⁻ v, ∫⁻ z, F z ∂E.givenV i.castSucc v ∂μ := by
  obtain ⟨z₀⟩ : Nonempty (Cal.Run s true) := nonempty_of_isProbabilityMeasure (E.givenV i.succ V)
  have hpre : Measurable (Cal.Run.prefix (s := s) (ref := true) i.castSucc) := by
    unfold Cal.Run.prefix; fun_prop
  let e : Cal.Prefix s true i.castSucc → Cal.Run s true := fun w =>
    ((w.1, fun k => if h : k ≤ i.castSucc then w.2 ⟨k, h⟩ else z₀.v k), z₀.2)
  have he : Measurable e := by
    refine Measurable.prodMk (Measurable.prodMk measurable_fst ?_) measurable_const
    refine Measurable.of_eval fun k => ?_
    by_cases h : k ≤ i.castSucc
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [h, dite_false]; exact measurable_const
  have hFe : ∀ z, F (e (z.prefix i.castSucc)) = F z := by
    intro z
    refine hloc _ _ fun k hk => ?_
    simp [e, Cal.Run.v, Cal.Run.prefix, hk]
  have hm : Measurable fun w => F (e w) := hF.comp he
  calc ∫⁻ z, F z ∂E.givenV i.succ V
      = ∫⁻ w, F (e w) ∂(E.givenV i.succ V).map (Cal.Run.prefix i.castSucc) := by
        rw [lintegral_map hm hpre]; simp_rw [hFe]
    _ = ∫⁻ v, ∫⁻ w, F (e w) ∂((E.givenV i.castSucc).map (Cal.Run.prefix i.castSucc)) v ∂μ := by
        rw [hrec, Measure.lintegral_bind (Kernel.aemeasurable _) hm.aemeasurable]
    _ = _ := by
        refine lintegral_congr fun v => ?_
        rw [Kernel.map_apply _ hpre, lintegral_map hm hpre]; simp_rw [hFe]

/-- The conclusion of `TiltGrowthStep` at fixed constants. -/
def StepBound (r : Cal.Rules) (lam p B₀ : ℝ) {D : Chain s hs} (E : Cal.Reference D true) : Prop :=
  ∀ i : Fin s.J, B₀ ≤ D.b i.val →
    ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      letI := s.levelNeZero hs true i.succ
      letI := s.levelNeZero hs true i.castSucc
      let g := s.grid hs true i
      ∀ x : g.X, let y := g.index x
        let F := fun v => Real.log (gain g r.φ v y) + lam*edgeCost v x
        (∫⁻ v, ENNReal.ofReal (Real.exp (p * F v)) ∂E.reverse.steps i V) ≤
          ENNReal.ofReal (Real.exp
            (p*((5/4 : ℝ)*stiffGamma r.n r.L / D.b i.val + lam*edgeCost V y)))

/-- Exponent of one level: the good bound, or a constant. -/
def expo (r : Cal.Rules) (lam B₀ : ℝ) (D : Chain s hs) (I : Finset (Fin s.J)) (i : Fin s.J) : ℝ :=
  open Classical in
  if i ∈ I ∧ B₀ ≤ D.b i.val then (5/4 : ℝ)*stiffGamma r.n r.L / D.b i.val
    else Real.log 2 + lam*costBound

theorem gain_le_two (r : Cal.Rules) {D : Chain s hs} (hD : r.ChainInput D) (i : Fin s.J)
    (v : Cal.Level s true i.castSucc) (hv : v ∈ Cal.levelSupport D r.t true i.castSucc)
    (y : (s.grid hs true i).Y) : gain (s.grid hs true i) r.φ v y ≤ 2 := by
  let := (D.steps true i).order
  have hmean := ((hD.2.2.2.2.2.2.1 true).2.2.1 i).2.2.1.2.2.2.2.2.2.2.1
  have hc : Continuous fun q : Config (s.grid hs true i).X s.n =>
        ‖(s.grid hs true i).mean r.φ q y‖ := by
    unfold Grid.mean; fun_prop
  have hcl : IsClosed {q : Config (s.grid hs true i).X s.n |
      1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := isClosed_le continuous_const hc
  have hsub : Cal.levelSupport D r.t true i.castSucc ⊆
      {q : Config (s.grid hs true i).X s.n | 1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := by
    unfold Cal.levelSupport
    refine closure_minimal ?_ hcl
    intro q hq
    refine (hmean q ?_ y).le
    by_contra hcon
    simp only [Set.mem_ofPred_eq, compactWeight] at hq
    split_ifs at hq with h
    · exact hcon h
    · exact lt_irrefl _ hq
  have h : 1/2 ≤ ‖(s.grid hs true i).mean r.φ v y‖ := hsub hv
  unfold gain
  rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h) (by norm_num)]
  simpa using h

theorem iterate (r : Cal.Rules) {D : Chain s hs} (E : Cal.Reference D true) (hE : E.Valid r)
    (hsupp : ∀ i : Fin s.J, ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      IsProbabilityMeasure (E.reverse.steps i V) ∧
        E.reverse.steps i V (Cal.levelSupport D r.t true i.castSucc)ᶜ = 0)
    (lam p B₀ : ℝ) (hlam : 0 < lam) (hp : 1 ≤ p) (hstep : StepBound r lam p B₀ E)
    (lo : ℕ) (I : Finset (Fin s.J)) (hI : ∀ i ∈ I, lo ≤ i.val)
    (y : (i : Fin (s.J+1)) → s.LevelSite true i)
    (hy : ∀ i ∈ I, (s.grid hs true i).index (y i.castSucc) = y i.succ) :
    ∀ m : ℕ, lo ≤ m → ∀ hm : m < s.J+1, ∀ V ∈ Cal.levelSupport D r.t true ⟨m, hm⟩,
      letI := s.levelNeZero hs true ⟨m, hm⟩
      ∫⁻ z, ENNReal.ofReal (partGain (hs := hs) r.φ I y m z ^ p) ∂E.givenV ⟨m, hm⟩ V ≤
        ENNReal.ofReal (Real.exp (p*(lam*edgeCost V (y ⟨m, hm⟩) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin s.J => lo ≤ i.val ∧ i.val < m),
            expo r lam B₀ D I i))) := by
  intro m hlo
  induction m, hlo using Nat.le_induction with
  | base =>
    intro hm V hV
    obtain ⟨_, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
    have := hG ⟨lo, hm⟩
    have h1 : ∀ z, partGain (hs := hs) r.φ I y lo z = 1 := by
      intro z
      unfold partGain
      rw [Finset.filter_eq_empty_iff.mpr (fun i hi => not_lt.mpr (hI i hi)), Finset.prod_empty]
    simp only [h1, Real.one_rpow, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp
    have : (Finset.univ.filter fun i : Fin s.J => lo ≤ i.val ∧ i.val < lo) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr; intro i _; omega
    rw [this, Finset.sum_empty, add_zero]
    have := s.levelNeZero hs true ⟨lo, hm⟩
    have := edgeCost_nonneg V (y ⟨lo, hm⟩)
    positivity
  | succ m hlm ih =>
    intro hm V hV
    have hmJ : m < s.J := by omega
    let i : Fin s.J := ⟨m, hmJ⟩
    have hih := ih (by omega)
    obtain ⟨_, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
    have hG1 : IsMarkovKernel (E.givenV i.succ) := hG i.succ
    have hG2 : IsMarkovKernel (E.givenV i.castSucc) := hG i.castSucc
    let μ : Measure (Cal.Level s true i.castSucc) := E.reverse.steps i V
    obtain ⟨hμp, hμs⟩ := hsupp i V hV
    have hμp' : IsProbabilityMeasure μ := hμp
    have hμs' : ∀ᵐ v ∂μ, v ∈ Cal.levelSupport D r.t true i.castSucc := hμs
    have hrec : (E.givenV i.succ V).map (Cal.Run.prefix i.castSucc) =
      ((E.givenV i.castSucc).map (Cal.Run.prefix i.castSucc)) ∘ₘ μ :=
      hE.2.2.2.2.2.1.2.2.2.2.2.1 i V hV
    classical
    let G : Cal.Level s true i.castSucc → ℝ := fun v =>
      if i ∈ I then gain (s.grid hs true i) r.φ v (y i.succ) else 1
    have hG0 : ∀ v, 0 ≤ G v := by
      intro v; simp only [G]; split_ifs
      · exact gain_nonneg _ _ _ _
      · exact zero_le_one
    have hfac : ∀ z, partGain (hs := hs) r.φ I y (m+1) z =
        G (z.v i.castSucc) * partGain (hs := hs) r.φ I y m z := by
      intro z
      unfold partGain
      by_cases hi : i ∈ I
      · have : I.filter (fun l => l.val < m+1) = insert i (I.filter fun l => l.val < m) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
            · exact Or.inr ⟨h1, h⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hi, Nat.lt_succ_self m⟩
            · exact ⟨h1, by omega⟩
        rw [this, Finset.prod_insert (by simp [i])]
        simp only [G, ite_eq_left hi]; rfl
      · have : I.filter (fun l => l.val < m+1) = I.filter fun l => l.val < m := by
          refine Finset.filter_congr fun l hl => ?_
          have : l.val ≠ m := fun h => hi (by
            have : l = i := Fin.ext h
            rwa [← this])
          omega
        rw [this]; simp only [G, ite_eq_right hi, one_mul]
    have hpart0 : ∀ k z, 0 ≤ partGain (hs := hs) r.φ I y k z := fun k z =>
      Finset.prod_nonneg fun l _ => gain_nonneg _ _ _ _
    have hmeasF : Measurable fun z => ENNReal.ofReal (partGain (hs := hs) r.φ I y (m+1) z ^ p) :=
      ((measurable_partGain r.φ I y (m+1)).pow_const p).ennreal_ofReal
    have hone := restart_core E i V μ hrec _ hmeasF (by
      intro z z' hz
      congr 2
      unfold partGain
      refine Finset.prod_congr rfl fun l hl => ?_
      have hl' : l.castSucc ≤ i.castSucc := by
        have := (Finset.mem_filter.mp hl).2
        change l.val ≤ m; omega
      unfold runGain
      rw [hz l.castSucc hl'])
    set S := ∑ l ∈ Finset.univ.filter (fun l : Fin s.J => lo ≤ l.val ∧ l.val < m),
      expo r lam B₀ D I l with hS
    have hsum : ∑ l ∈ Finset.univ.filter (fun l : Fin s.J => lo ≤ l.val ∧ l.val < m+1),
        expo r lam B₀ D I l = expo r lam B₀ D I i + S := by
      have : Finset.univ.filter (fun l : Fin s.J => lo ≤ l.val ∧ l.val < m+1) =
          insert i (Finset.univ.filter fun l : Fin s.J => lo ≤ l.val ∧ l.val < m) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
      rw [this, Finset.sum_insert (by simp [i])]
    have := s.levelNeZero hs true i.castSucc
    have := s.levelNeZero hs true i.succ
    have := s.levelNeZero hs true ⟨m+1, hm⟩
    have hinner : ∀ᵐ v ∂μ,
        ∫⁻ z, ENNReal.ofReal (partGain (hs := hs) r.φ I y (m+1) z ^ p) ∂E.givenV i.castSucc v ≤
          ENNReal.ofReal (Real.exp (p*S)) *
            ENNReal.ofReal (G v ^ p * Real.exp (p*(lam*edgeCost v (y i.castSucc)))) := by
      filter_upwards [hμs'] with v hv
      have hz : ∀ᵐ z ∂E.givenV i.castSucc v, z.v i.castSucc = v :=
        (hE.2.2.2.2.2.1.2.2.2.1 i.castSucc v hv).mono fun z h => h.1
      calc _ = ∫⁻ z, ENNReal.ofReal (G v ^ p) *
            ENNReal.ofReal (partGain (hs := hs) r.φ I y m z ^ p) ∂E.givenV i.castSucc v := by
            refine lintegral_congr_ae ?_
            filter_upwards [hz] with z hz
            rw [hfac, hz, Real.mul_rpow (hG0 v) (hpart0 m z),
              ENNReal.ofReal_mul (Real.rpow_nonneg (hG0 v) p)]
        _ = ENNReal.ofReal (G v ^ p) * _ := lintegral_const_mul _
            ((measurable_partGain r.φ I y m).pow_const p).ennreal_ofReal
        _ ≤ ENNReal.ofReal (G v ^ p) *
            ENNReal.ofReal (Real.exp (p*(lam*edgeCost v (y i.castSucc) + S))) := by
            gcongr
            exact hih v hv
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hG0 v) p),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            congr 1
            rw [mul_add, Real.exp_add]; ring
    have hlast : ∫⁻ v, ENNReal.ofReal (G v ^ p * Real.exp (p*(lam*edgeCost v (y i.castSucc)))) ∂μ ≤
        ENNReal.ofReal (Real.exp (p*(lam*edgeCost V (y i.succ) + expo r lam B₀ D I i))) := by
      have hp0 : 0 < p := by linarith
      by_cases hgood : i ∈ I ∧ B₀ ≤ D.b i.val
      · have hst := hstep i hgood.2 V hV (y i.castSucc)
        have hyi := hy i hgood.1
        simp only [hyi] at hst
        have hst' : (∫⁻ v, ENNReal.ofReal (Real.exp (p * (Real.log
            (gain (s.grid hs true i) r.φ v (y i.succ)) + lam*edgeCost v (y i.castSucc)))) ∂μ) ≤
          ENNReal.ofReal (Real.exp (p*((5/4 : ℝ)*stiffGamma r.n r.L / D.b i.val +
            lam*edgeCost V (y i.succ)))) := hst
        have he : expo r lam B₀ D I i = (5/4 : ℝ)*stiffGamma r.n r.L / D.b i.val := by
          unfold expo; rw [ite_eq_left hgood]
        rw [he, add_comm (lam*edgeCost V (y i.succ))]
        refine (lintegral_mono fun v => ?_).trans hst'
        apply ENNReal.ofReal_le_ofReal
        rw [mul_add, Real.exp_add]
        gcongr
        simp only [G, ite_eq_left hgood.1]
        set u := gain (s.grid hs true i) r.φ v (y i.succ)
        rcases (gain_nonneg (s.grid hs true i) r.φ v (y i.succ)).eq_or_lt with h | h
        · change 0 = u at h
          rw [← h, Real.zero_rpow hp0.ne']; exact (Real.exp_pos _).le
        · change 0 < u at h
          rw [Real.rpow_def_of_pos h, mul_comm]
      · have he : expo r lam B₀ D I i = Real.log 2 + lam*costBound := by
          unfold expo; rw [ite_eq_right hgood]
        have hV0 := edgeCost_nonneg V (y i.succ)
        have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
        calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (p*(Real.log 2 + lam*costBound))) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hμs'] with v hv
              apply ENNReal.ofReal_le_ofReal
              have hg2 : G v ≤ 2 := by
                simp only [G]; split_ifs
                · exact gain_le_two r hE.1 i v hv _
                · exact one_le_two
              rw [mul_add, Real.exp_add]
              have h2 : (2 : ℝ)^p = Real.exp (p*Real.log 2) := by
                rw [Real.rpow_def_of_pos two_pos, mul_comm]
              rw [← h2]
              have := edgeCost_le v (y i.castSucc)
              have := hG0 v
              gcongr
          _ = ENNReal.ofReal (Real.exp (p*(Real.log 2 + lam*costBound))) := by simp
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              rw [he]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_left (mul_nonneg hlam.le hV0)) hp0.le)
    calc _ = ∫⁻ v, _ ∂μ := hone
      _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (p*S)) *
            ENNReal.ofReal (G v ^ p * Real.exp (p*(lam*edgeCost v (y i.castSucc)))) ∂μ :=
          lintegral_mono_ae hinner
      _ = ENNReal.ofReal (Real.exp (p*S)) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (p*S)) *
          ENNReal.ofReal (Real.exp (p*(lam*edgeCost V (y i.succ) + expo r lam B₀ D I i))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsum]
          congr 2
          change _ = p*(lam*edgeCost V (y i.succ) + _)
          ring

/-! ## The sum of the exponents -/

theorem sum_expo_le (r : Cal.Rules) (lam B₀ : ℝ) (hlam : 0 < lam) (hn : 3 ≤ r.n)
    (hCL : 0 < r.CL) (D : Chain s hs) (hbpos : ∀ i : ℕ, i ≤ s.J → 0 < D.b i)
    (hclock : ∀ i : ℕ, i ≤ s.J → (s.H + (s.J-i : ℕ))/r.CL ≤ D.b i) (hH : 0 ≤ s.H)
    (I : Finset (Fin s.J)) (lo hi : Fin (s.J+1))
    (hI : ∀ i ∈ I, lo.val ≤ i.val ∧ i.val < hi.val) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin s.J => lo.val ≤ i.val ∧ i.val < hi.val),
      expo r lam B₀ D I i ≤
    (5/4 : ℝ)*(stiffGamma r.n r.L * ∑ i ∈ Finset.Ico lo.val hi.val, (D.b i)⁻¹) +
      (Real.log 2 + lam*costBound)*((hi.val-lo.val-I.card : ℕ) + (⌈r.CL*B₀⌉₊ : ℝ)) := by
  classical
  set M := Real.log 2 + lam*costBound with hM
  have hM0 : 0 ≤ M := by
    have := costBound_nonneg
    have := Real.log_nonneg (one_le_two)
    positivity
  have hγ : 0 ≤ stiffGamma r.n r.L := by
    unfold stiffGamma
    have h1 : (3 : ℝ) ≤ r.n := by exact_mod_cast hn
    have h2 : 0 ≤ Real.log r.L := Real.log_natCast_nonneg _
    have : 0 ≤ (r.n : ℝ) - 2 := by linarith
    positivity
  set T := Finset.univ.filter (fun i : Fin s.J => lo.val ≤ i.val ∧ i.val < hi.val) with hT
  have hle : ∀ i ∈ T, expo r lam B₀ D I i ≤ (5/4 : ℝ)*(stiffGamma r.n r.L * (D.b i.val)⁻¹) +
      (M*(if i ∈ I then 0 else 1) + M*(if D.b i.val < B₀ then 1 else 0)) := by
    intro i _
    have hb := hbpos i.val i.isLt.le
    have h0 : 0 ≤ (5/4 : ℝ)*(stiffGamma r.n r.L * (D.b i.val)⁻¹) := by positivity
    unfold expo
    by_cases h1 : i ∈ I <;> by_cases h2 : B₀ ≤ D.b i.val
    · simp only [h1, h2, not_lt.mpr h2, and_self, ite_true, ite_false]
      apply le_of_eq; ring
    · simp only [h1, h2, not_le.mp h2, and_false, ite_true, ite_false]
      linarith
    · simp only [h1, h2, not_lt.mpr h2, false_and, ite_false]
      linarith
    · simp only [h1, h2, not_le.mp h2, false_and, ite_true, ite_false]
      linarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  have e1 : ∑ i ∈ T, (D.b i.val)⁻¹ = ∑ i ∈ Finset.Ico lo.val hi.val, (D.b i)⁻¹ := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk
      have := Finset.mem_Ico.mp hk
      have h2 := hi.isLt
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩, rfl⟩
    · intro i _; rfl
  have hTcard : T.card = hi.val - lo.val := by
    rw [← Nat.card_Ico]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro k hk
      have := Finset.mem_Ico.mp hk
      have h2 := hi.isLt
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩, rfl⟩
  have hIT : I ⊆ T := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI i hi⟩
  have e2 : ∑ i ∈ T, (if i ∈ I then (0 : ℝ) else 1) = (hi.val-lo.val-I.card : ℕ) := by
    have h1 : ∑ i ∈ T, (if i ∈ I then (0 : ℝ) else 1) = ((T \ I).card : ℝ) := by
      rw [Finset.sdiff_eq_filter, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ I <;> simp [h]
    rw [h1, Finset.card_sdiff_of_subset hIT, hTcard]
  have e3 : ∑ i ∈ T, (if D.b i.val < B₀ then (1 : ℝ) else 0) ≤ (⌈r.CL*B₀⌉₊ : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (T.filter fun i => D.b i.val < B₀).card ≤ (Finset.range ⌈r.CL*B₀⌉₊).card := by
      refine Finset.card_le_card_of_injOn (fun i => s.J - i.val - 1) ?_ ?_
      · intro i hi
        have hb := (Finset.mem_filter.mp hi).2
        have hc := hclock i.val i.isLt.le
        have h3 : ((s.J - i.val : ℕ) : ℝ) < r.CL*B₀ := by
          have h4 := (div_le_iff₀ hCL).mp (hc.trans hb.le)
          have h5 := (div_lt_iff₀ hCL).mp (hc.trans_lt hb)
          linarith
        have h6 : s.J - i.val < ⌈r.CL*B₀⌉₊ := Nat.lt_ceil.mpr h3
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        change s.J - i.val - 1 < _
        omega
      · intro i _ j _ h
        have h1 := i.isLt
        have h2 := j.isLt
        simp only at h
        exact Fin.ext (by omega)
    rw [Finset.card_range] at this
    exact_mod_cast this
  rw [e1, e2]
  gcongr

/-- `TiltGrowth` follows from its parts and the support statement of Cal. -/
theorem _root_.SigmaModel.tiltGrowth_of_step (h1 : TiltGrowthStep.Stmt)
    (h2 : TiltReciprocalSum.Stmt)
    (h3 : CalReverseStepSupport.Stmt) : TiltGrowth.Stmt := by
  refine Tilt.forLargeRules_mono (fun r hv h1 => ?_) h1
  obtain ⟨lam, H₁, hlam, hH₁, g1⟩ := h1
  obtain ⟨H₂, hH₂, g3⟩ := h3 r hv
  clear h3
  have hL2 : 2 ≤ r.L := by
    have : 10 ≤ r.L := hv.2.1
    omega
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
    v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, _⟩ := id hv
  obtain ⟨C', hC', h2⟩ := h2 r.n r.L v1 hL2 r.CL r.C₁ r.cρ r.ρ v15 v28 v29 v30 v31
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun p hp => ?_⟩
  obtain ⟨B₀, hB₀, g1⟩ := g1 p hp
  set M := Real.log 2 + lam*costBound with hM
  have hM0 : 0 ≤ M := by
    have := costBound_nonneg
    have := Real.log_nonneg (one_le_two)
    positivity
  set N₀ : ℝ := (⌈r.CL*B₀⌉₊ : ℝ) with hN₀
  let K := lam*costBound + (5/4)*C' + M*N₀ + M
  have hK : 0 ≤ K := by
    have := costBound_nonneg
    positivity
  refine ⟨Real.exp K, Real.one_le_exp hK, ?_⟩
  intro s hs D hH E hE lo hi hlohi I hI y hy μ hμp hμs
  have hCI := hE.1
  have hck := hCI.2.2.2.2.2.2.2.2.2.1
  have hH1 : 1 ≤ s.H := (hH₁.trans (le_max_left _ _)).trans hH
  have hb1 : ∀ i : ℕ, i ≤ s.J → 1 ≤ D.b i := fun i hi => hH1.trans (hck.2.2.1 i hi)
  have hsupp : ∀ i : Fin s.J, ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      IsProbabilityMeasure (E.reverse.steps i V) ∧
        E.reverse.steps i V (Cal.levelSupport D r.t true i.castSucc)ᶜ = 0 := by
    intro i V hV
    have := (g3 s hs D ((le_max_right _ _).trans hH) hCI true i).1 V hV
    rw [hE.2.2.2.2.1.2.1 i V hV]
    exact this
  have hstep : StepBound r lam p B₀ E := fun i hi V hV x =>
    g1 s hs D ((le_max_left _ _).trans hH) E hE i hi V hV x
  have hp0 : 0 < p := by linarith
  have hiter := iterate r E hE hsupp lam p B₀ hlam hp hstep lo.val I (fun i hi => (hI i hi).1) y hy
    hi.val hlohi.le hi.isLt
  set Se := ∑ i ∈ Finset.univ.filter (fun i : Fin s.J => lo.val ≤ i.val ∧ i.val < hi.val),
    expo r lam B₀ D I i with hSe
  have := s.levelNeZero hs true hi
  have hint : ∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z) ^ p ∂(E.restart hi μ) ≤
      ENNReal.ofReal (Real.exp (p*(lam*costBound + Se))) := by
    have hpath : ∀ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z) ^ p =
        ENNReal.ofReal (partGain (hs := hs) r.φ I y hi.val z ^ p) := by
      intro z
      have h0 : pathGain (hs := hs) r.φ I y z = partGain (hs := hs) r.φ I y hi.val z := by
        unfold pathGain partGain
        rw [Finset.filter_true_of_mem fun i hi => (hI i hi).2]
      have h00 : 0 ≤ partGain (hs := hs) r.φ I y hi.val z :=
        Finset.prod_nonneg fun l _ => gain_nonneg _ _ _ _
      rw [h0, ENNReal.ofReal_rpow_of_nonneg h00 hp0.le]
    simp_rw [hpath]
    have hmeas : Measurable fun z => ENNReal.ofReal (partGain (hs := hs) r.φ I y hi.val z ^ p) :=
      ((measurable_partGain r.φ I y hi.val).pow_const p).ennreal_ofReal
    unfold Cal.Reference.restart
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hmeas.aemeasurable]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (p*(lam*costBound + Se))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hμs] with V hV
          refine (hiter V hV).trans (ENNReal.ofReal_le_ofReal ?_)
          have := edgeCost_le V (y hi)
          gcongr
      _ = _ := by simp
  have hIcard : I.card ≤ hi.val - lo.val := by
    rw [← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn (fun i : Fin s.J => i.val) ?_ ?_
    · intro i hi; exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr (hI i hi))
    · intro i _ j _ h; exact Fin.ext h
  have hsum := sum_expo_le r lam B₀ hlam v1 v15 D
    (fun i hi => lt_of_lt_of_le one_pos (hb1 i hi)) (fun i hi => (hck.2.2.2.2.1 i hi).2.1)
    (by linarith) I lo hi hI
  have hrec := (abs_le.mp (h2 s hs D hCI.1 hCI.2.1 hck lo hi hlohi.le)).2
  have hblo := hb1 lo.val (Nat.lt_succ_iff.mp lo.isLt)
  have hbhi := hb1 hi.val (Nat.lt_succ_iff.mp hi.isLt)
  have hC'' : C'/D.b hi.val ≤ C' := div_le_self hC'.le hbhi
  set k := hi.val-lo.val-I.card with hk
  have hkk : 1+hi.val-lo.val-I.card = 1+k := by
    have : lo.val < hi.val := hlohi
    omega
  have hratio : 0 < D.b lo.val/D.b hi.val := by positivity
  have hfinal : lam*costBound + Se ≤
      K*(1+k) + (5/4)*Real.log (D.b lo.val/D.b hi.val) := by
    have e1 : (5/4 : ℝ)*(stiffGamma r.n r.L * ∑ i ∈ Finset.Ico lo.val hi.val, (D.b i)⁻¹) ≤
        (5/4)*(Real.log (D.b lo.val/D.b hi.val) + C') := by
      have : stiffGamma r.n r.L * ∑ i ∈ Finset.Ico lo.val hi.val, (D.b i)⁻¹ ≤
        Real.log (D.b lo.val/D.b hi.val) + C' := by linarith
      linarith
    have e2 : M*(k : ℝ) ≤ K*k := by
      have h0 : 0 ≤ lam*costBound + (5/4)*C' + M*N₀ := by
        have := costBound_nonneg
        positivity
      have : M ≤ K := by simp only [K]; linarith
      gcongr
    have e3 : Se ≤ (5/4)*(Real.log (D.b lo.val/D.b hi.val) + C') + M*((k : ℝ) + N₀) := by
      linarith [hsum]
    have e4 : K*(1+k) = lam*costBound + (5/4)*C' + M*N₀ + M + K*k := by simp only [K]; ring
    have e5 : M*((k : ℝ) + N₀) = M*k + M*N₀ := by ring
    rw [e4]
    rw [e5] at e3
    clear * - e2 e3 hM0
    linarith
  calc _ ≤ (ENNReal.ofReal (Real.exp (p*(lam*costBound + Se))))^(1/p) := by gcongr
    _ = ENNReal.ofReal (Real.exp (lam*costBound + Se)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
        congr 2
        field_simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hkk]
        calc Real.exp (lam*costBound + Se) ≤
            Real.exp (K*(1+k) + (5/4)*Real.log (D.b lo.val/D.b hi.val)) :=
        Real.exp_le_exp.mpr hfinal
          _ = _ := by
            rw [Real.exp_add, Real.rpow_def_of_pos hratio, ← Real.exp_nat_mul]
            congr 2
            · push_cast; ring
            · ring

end
end SigmaModel.Tilt.GrowthAsm
