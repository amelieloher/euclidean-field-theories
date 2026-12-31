module

public import YMFlow.M1.Proofs.Kcompare.Thresh
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Lemmas
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Torus.Torus01

/-!
# Kcompare, helper: the event (Step 1 of the note)

For `α = β_m` large and any centre `o` of the coarse torus: `R_Y = ⌈(log α)^6⌉`,
`t = β_{m+1}^{-1/2}(log β_{m+1})²`, `𝒰 = {|V(p)| ≤ t for the plaquettes of the cube}`, `g` the tree
gauge of the cube. This is a setting of Definition 6.6 with `D = 10` (`exists_event`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Kcompare

open MeasureTheory YMFlow
open scoped ENNReal

section Path

variable {R : Type} [CommRing R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G]

end Path

variable {N : ℕ}

theorem measurable_hol {L : ℕ+} (p : Plaq (Torus L)) :
    Measurable (fun U : Field (Torus L) (SU N) => hol U p) := by
  unfold hol
  fun_prop

/-- The event `𝒰`: `|U(p)| ≤ t` for the plaquettes of the cube. -/
def evU {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (t : ℝ) : Set (Field (Torus L) (SU N)) :=
  {U | ∀ p : Plaq (Torus L), PlaqWithin (InCubeT o R) p → absSU (hol U p) ≤ t}

theorem measurableSet_evU {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (t : ℝ) :
    MeasurableSet (evU (N := N) o R t) := by
  simp only [evU, Set.setOf_forall]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    measurableSet_le (Lib.Gaussian.measurable_absSU.comp (measurable_hol p)) measurable_const

theorem card_box (R : ℕ) : (Lib.Torus.cubeN R).card = (2 * R + 1) ^ 4 := by
  simp only [Lib.Torus.cubeN, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fin]
  congr 1
  omega

theorem compl_evU_subset {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (t : ℝ) :
    (evU (N := N) o R t)ᶜ ⊆ ⋃ z ∈ Lib.Torus.cubeN R, ⋃ ij : {ij : Dir × Dir // ij.1 < ij.2},
      {U | t < absSU (hol U (o + proj L z, ij))} := by
  intro U hU
  simp only [evU, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hU
  obtain ⟨p, hp, ht⟩ := hU
  obtain ⟨z, hz, hpz⟩ := (hp 0).1
  have hp1 : (p.links 0).1 = p.1 := rfl
  rw [hp1] at hpz
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨z, ?_, p.2, ?_⟩
  · simp only [Lib.Torus.cubeN, Fintype.mem_piFinset, Finset.mem_Icc]
    intro α
    exact abs_le.1 (hz α)
  · have : p = (o + proj L z, p.2) := by
      obtain ⟨x, ij⟩ := p
      simp only at hpz
      rw [hpz]
    rw [← this]; exact ht

/-- The union bound over the plaquettes of the cube. -/
theorem law_compl_evU_le {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) (o : Pt (Torus L)) (R : ℕ)
    (t b : ℝ) (hb : ∀ p : Plaq (Torus L), μ {U | t < absSU (hol U p)} ≤ ENNReal.ofReal b) :
    μ (evU o R t)ᶜ ≤ ENNReal.ofReal (16 * (2 * R + 1 : ℝ) ^ 4 * b) := by
  refine (measure_mono (compl_evU_subset o R t)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ z ∈ Lib.Torus.cubeN R, μ (⋃ ij : {ij : Dir × Dir // ij.1 < ij.2},
      {U | t < absSU (hol U (o + proj L z, ij))}) ≤ 16 * ENNReal.ofReal b := by
    intro z _
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ij _ => hb _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    have : Fintype.card {ij : Dir × Dir // ij.1 < ij.2} ≤ 16 := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp
    exact_mod_cast this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_box]
  by_cases hb0 : b < 0
  · rw [ENNReal.ofReal_of_nonpos hb0.le]; simp
  push Not at hb0
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp]
  rw [show ((((2 * R + 1) ^ 4 : ℕ)) : ℝ≥0∞) = ENNReal.ofReal ((2 * R + 1 : ℝ) ^ 4) by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
  ring_nf
  rfl

variable {ε : ℝ} {K : Construction N ε}

theorem t_le_two {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβlo : α / 2 ≤ β) (hβlt : β < α)
    (hlβ : 0 ≤ Real.log β) :
    β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2 ≤ 2 * α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2 := by
  have hr1 : β ^ (-(1 / 2 : ℝ)) ≤ (α / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hβlo (by norm_num)
  have h2pos : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hp : 0 ≤ α ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hα0.le _
  have hr2 : (α / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 * α ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hα0.le (by norm_num), div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2pos (by positivity : (0 : ℝ) ≤ 2 * α ^ (-(1 / 2 : ℝ)))
    linarith
  have hl2 : Real.log β ^ 2 ≤ Real.log α ^ 2 :=
    pow_le_pow_left₀ hlβ (Real.log_le_log hβ0 hβlt.le) 2
  calc β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2 ≤ (2 * α ^ (-(1 / 2 : ℝ))) * Real.log α ^ 2 :=
        mul_le_mul (hr1.trans hr2) hl2 (sq_nonneg _) (by positivity)
    _ = 2 * α ^ (-(1 / 2 : ℝ)) * Real.log α ^ 2 := by ring

theorem RY_facts {x : ℝ} (hx5 : 5 ≤ x) :
    1 ≤ ⌈x ^ 6⌉₊ ∧ x ^ 6 ≤ (⌈x ^ 6⌉₊ : ℝ) ∧ 2 * (⌈x ^ 6⌉₊ : ℝ) + 1 ≤ x ^ 10 ∧
      (⌈x ^ 6⌉₊ : ℝ) ≤ 2 * x ^ 6 := by
  have hRY1 : x ^ 6 ≤ (⌈x ^ 6⌉₊ : ℝ) := Nat.le_ceil _
  have hRY2 : (⌈x ^ 6⌉₊ : ℝ) < x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx6 : 1 ≤ x ^ 6 := one_le_pow₀ (by linarith)
  have hx4 : (625 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hx5 4
    norm_num at this; linarith
  refine ⟨?_, hRY1, ?_, by linarith⟩
  · have : (1 : ℝ) ≤ (⌈x ^ 6⌉₊ : ℝ) := hx6.trans hRY1
    exact_mod_cast this
  · have hx10 : x ^ 10 = x ^ 6 * x ^ 4 := by ring
    rw [hx10]
    have : x ^ 6 * 625 ≤ x ^ 6 * x ^ 4 := mul_le_mul_of_nonneg_left hx4 (by positivity)
    linarith

theorem link_bounds {A R t a x c₁ : ℝ} (hab : A ≤ 3 * R * t) (hR6 : R ≤ 2 * x ^ 6)
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * a * x ^ 2) (hp : 0 ≤ a) (hx5 : 5 ≤ x)
    (h4 : 12 * a * x ^ 8 < c₁) :
    A < c₁ ∧ Real.pi / 2 * A ≤ a * (x ^ 8 * x ^ 2) := by
  have h3Rt : 3 * R * t ≤ 12 * a * x ^ 8 := by
    calc 3 * R * t ≤ 3 * (2 * x ^ 6) * (2 * a * x ^ 2) := by gcongr
      _ = 12 * a * x ^ 8 := by ring
  refine ⟨lt_of_le_of_lt (hab.trans h3Rt) h4, ?_⟩
  have hpi : Real.pi / 2 * 12 ≤ x ^ 2 := by
    have := Real.pi_le_four
    have : (25 : ℝ) ≤ x ^ 2 := by nlinarith
    linarith
  have hx8 : 0 ≤ a * x ^ 8 := by
    have : 0 ≤ x := by linarith
    positivity
  calc Real.pi / 2 * A ≤ Real.pi / 2 * (12 * a * x ^ 8) := by
        gcongr; exact hab.trans h3Rt
    _ = a * x ^ 8 * (Real.pi / 2 * 12) := by ring
    _ ≤ a * x ^ 8 * x ^ 2 := mul_le_mul_of_nonneg_left hpi hx8
    _ = a * (x ^ 8 * x ^ 2) := by ring

theorem prob_half {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (h : μ sᶜ ≤ ENNReal.ofReal (1 / 2)) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-x) ≤ (μ s).toReal := by
  have e1 : μ s = 1 - μ sᶜ := by
    rw [prob_compl_eq_one_sub hs, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  have e2 : (μ s).toReal = 1 - (μ sᶜ).toReal := by
    rw [e1, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have e3 : (μ sᶜ).toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have e4 : Real.exp (-x) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp x
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [e2]; linarith

/-- **Step 1**: the event, a setting of Definition 6.6 with `D = 10` and any centre. -/
theorem exists_event (hN : 2 ≤ N) (hTail : Tail.Stmt N ε K) (hTG : TreeGauge.Stmt N)
    (hDA : Data.PartA N ε K) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (χ₀ : ℝ → ℝ) :
    ∃ A₀ : ℝ, 3 ≤ A₀ ∧ ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)), A₀ ≤ F.βs m →
      ∀ o : Pt (Torus (F.side (m + 1))), ∃ S : EventSetting F m hm1 c₁ χ₀ 10, S.o = o := by
  obtain ⟨cT, CT, hcT, hT⟩ := hTail
  obtain ⟨hA1, cD, AD, hcD, hAD3, hA2⟩ := hDA
  obtain ⟨Xs, hXs⟩ := Lib.SUChart.lie_unit hN
  obtain ⟨A1, hA13, h1⟩ := t_le_tau K.c_pos
  obtain ⟨A2, hA23, h2⟩ := log10_lt_exp hcD
  obtain ⟨A3, hA34, h3⟩ := tail_small hcT (le_max_right CT 0)
  obtain ⟨A4, hA43, h4⟩ := small_link hc₁.1
  refine ⟨max (max (max A1 A2) (max A3 A4)) (max AD (max (2 * A1) (Real.exp 5))),
    le_trans hA13 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun F m hm1 hα o => ?_⟩
  set α := F.βs m with hαdef
  set β := F.βs (m + 1) with hβdef
  have hαA1 : A1 ≤ α := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hα
  have hαA2 : A2 ≤ α := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hα
  have hαA3 : A3 ≤ α := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hα
  have hαA4 : A4 ≤ α := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hα
  have hαAD : AD ≤ α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα
  have hα2A1 : 2 * A1 ≤ α := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hα
  have hαe5 : Real.exp 5 ≤ α := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hα
  have hα3 : 3 ≤ α := hA13.trans hαA1
  have hα0 : 0 < α := by linarith
  obtain ⟨-, hside, hβlo⟩ := hA2 F m hm1 hαAD
  have hβlt : β < α := (hA1 F m hm1).2
  have hβA1 : A1 ≤ β := by linarith
  have hβ3 : 3 ≤ β := hA13.trans hβA1
  have hβ0 : 0 < β := by linarith
  set τ' := F.tau (m + 1) hm1 with hτ'
  have hτ := (F.adm (m + 1) hm1).tau_bounds.1
  set t : ℝ := β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2 with ht
  have htτ : t ≤ τ' := h1 β τ' hβA1 hτ
  have hlβ : 0 < Real.log β := Real.log_pos (by linarith)
  have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hβ0 _) (by positivity)
  set x := Real.log α with hx
  have hx5 : 5 ≤ x := by
    rw [hx, ← Real.log_exp 5]; exact Real.log_le_log (Real.exp_pos _) hαe5
  obtain ⟨hRYpos, hRY1, hRYhi, hR6⟩ := RY_facts hx5
  set RY : ℕ := ⌈x ^ 6⌉₊ with hRY
  have hside' : 2 * x ^ 10 < ((F.side (m + 1) : ℕ) : ℝ) := (h2 α hαA2).trans_le hside
  have hRYside : 2 * RY + 1 < (F.side (m + 1) : ℕ) := by
    have : ((2 * RY + 1 : ℕ) : ℝ) < ((F.side (m + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h4RY : 4 * RY < (F.side (m + 1) : ℕ) := by
    have : ((4 * RY : ℕ) : ℝ) < ((F.side (m + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨-, -, -, -, hgauge⟩ := hTG.2.1 (F.side (m + 1)) o RY hRYpos h4RY
  -- the probability of the event
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  have hmin : min (t ^ 2) (τ' * t) = t ^ 2 := min_eq_left (by nlinarith)
  have htsq : cT * β * t ^ 2 = cT * Real.log β ^ 4 := by
    have : (β ^ (-(1 / 2 : ℝ))) ^ 2 * β = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, ← Real.rpow_add_one hβ0.ne']; norm_num
    rw [ht]
    calc cT * β * (β ^ (-(1 / 2 : ℝ)) * Real.log β ^ 2) ^ 2
        = cT * Real.log β ^ 4 * ((β ^ (-(1 / 2 : ℝ))) ^ 2 * β) := by ring
      _ = cT * Real.log β ^ 4 := by rw [this, mul_one]
  have hβC : β ^ CT ≤ α ^ (max CT 0) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
      (Real.rpow_le_rpow hβ0.le hβlt.le (le_max_right _ _))
  have hb : ∀ p : Plaq (Torus (F.side (m + 1))), F.law (m + 1) hm1 {U | t < absSU (hol U p)} ≤
      ENNReal.ofReal (β ^ CT * Real.exp (-(cT * Real.log β ^ 4))) := by
    intro p
    have := hT F (m + 1) hm1 p t ht0
    rwa [hmin, htsq] at this
  have hcompl := law_compl_evU_le (F.law (m + 1) hm1) o RY t _ hb
  have hhalf : 16 * (2 * RY + 1 : ℝ) ^ 4 * (β ^ CT * Real.exp (-(cT * Real.log β ^ 4))) ≤ 1 / 2 := by
    refine le_trans ?_ (h3 α β hαA3 hβlo)
    have hp4 : (2 * RY + 1 : ℝ) ^ 4 ≤ x ^ 40 := by
      calc (2 * RY + 1 : ℝ) ^ 4 ≤ (x ^ 10) ^ 4 := pow_le_pow_left₀ (by positivity) hRYhi 4
        _ = x ^ 40 := by ring
    have hE : 0 ≤ Real.exp (-(cT * Real.log β ^ 4)) := (Real.exp_pos _).le
    calc 16 * (2 * RY + 1 : ℝ) ^ 4 * (β ^ CT * Real.exp (-(cT * Real.log β ^ 4)))
        = 16 * (2 * RY + 1 : ℝ) ^ 4 * β ^ CT * Real.exp (-(cT * Real.log β ^ 4)) := by ring
      _ ≤ 16 * x ^ 40 * α ^ (max CT 0) * Real.exp (-(cT * Real.log β ^ 4)) := by
        gcongr
  have hcompl' : F.law (m + 1) hm1 (evU o RY t)ᶜ ≤ ENNReal.ofReal (1 / 2) :=
    hcompl.trans (ENNReal.ofReal_le_ofReal hhalf)
  have hprob : Real.exp (-(x ^ 10)) ≤ (F.law (m + 1) hm1 (evU o RY t)).toReal :=
    prob_half _ (measurableSet_evU o RY t) hcompl' (one_le_pow₀ (by linarith))
  -- the bounds on the links of the cube
  have hev : ∀ V ∈ evU (N := N) o RY t, ∀ e, LinkOfCubeT o RY e →
      absSU (gaugeAct (torusTreeGauge o RY V) V e) < c₁ ∧
        ‖logSU (gaugeAct (torusTreeGauge o RY V) V e)‖ ≤ α ^ (-(1 / 2 : ℝ)) * x ^ (10 : ℝ) := by
    intro V hV e he
    have hab := (hgauge V t hV).1 e he
    have ht2 : t ≤ 2 * α ^ (-(1 / 2 : ℝ)) * x ^ 2 := t_le_two hα0 hβ0 hβlo hβlt hlβ.le
    obtain ⟨habs, hlog⟩ := link_bounds hab hR6 ht0.le ht2
      (Real.rpow_nonneg hα0.le _) hx5 (h4 α hαA4)
    refine ⟨habs, ?_⟩
    have hx10r : x ^ (10 : ℝ) = x ^ 8 * x ^ 2 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hx10r]
    exact (((hc₁.2.2.1) _ habs).2.2).trans hlog
  have hx10e : x ^ (10 : ℝ) = x ^ (10 : ℕ) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨{ six_le_D := by norm_num
            o := o
            RY := RY
            RY_pos := hRYpos
            RY_lo := by linarith
            RY_hi := by rw [hx10e]; exact hRYhi
            RY_side := hRYside
            𝒰 := evU o RY t
            𝒰_meas := measurableSet_evU o RY t
            g := fun V => torusTreeGauge o RY V
            g_meas := Lib.Graphs.measurable_treeGauge o RY
            prob := by rw [hx10e]; exact hprob
            event := hev
            Xstar := Xs
            Xstar_norm := hXs }, rfl⟩

end YMFlow.M1.Kcompare
