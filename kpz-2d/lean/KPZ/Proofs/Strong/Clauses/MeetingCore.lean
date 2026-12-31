module

public import KPZ.Statements.Strong.Clauses.Meeting
public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec11.Existence
import KPZ.Proofs.Sec11.Meeting.Spatial
import KPZ.Proofs.Sec11.Level
import KPZ.Proofs.Sec11.Window.Laws
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Paper 2, Lemma 9.4 (a meeting interval), with the level in `[z₀, z₀⁸]`: the argument

A copy of the proof of Lemma 11.10 of the original paper
(`strong_limit_meeting_interval_positive_probability_holds_of`, `Proofs/Sec11/Meeting.lean`, with
its private lemmas), which takes the level `z ∈ [z₀, z₀⁸]` of
Lemma 9.3 (`l.level`). The only change is the last step: the range `[z₀, z₀⁸]` is kept, instead of
being widened to `[z₀, z₀^C]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.Strong

open MeetingProof

private theorem polynomial_tail_small {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (k : ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ Real.exp (-c * z) / c →
      z ^ k * p ^ a ≤ 1 / 8 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (a*c)
    (mul_pos ha hc)).const_mul ((1/c) ^ a)
  rw [mul_zero] at ht
  have he := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with z hz hz₁ p hp hp'
  calc
    _ ≤ z ^ k * (Real.exp (-c * z) / c) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp hp' ha.le) (by positivity)
    _ = (1 / c) ^ a * (z ^ k * Real.exp (-(a*c)*z)) := by
      rw [show Real.exp (-c*z) / c = (1/c) * Real.exp (-c*z) by ring,
        Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul,
        show -c*z*a = -(a*c)*z by ring]
      ring
    _ ≤ _ := hz.le

private theorem window_exception_small {c D : ℝ} (Dpos : 0 < D) :
    ∀ᶠ z : ℝ in atTop, ∀ p : ℝ, Real.exp (-z ^ 2 / c) ≤ p →
      D * Real.exp (-z ^ (3 : ℕ)) ≤ p ^ 2 / 16 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 1 zero_lt_one).const_mul D
  rw [mul_zero] at ht
  have he := ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [he, eventually_ge_atTop (2/c + 1), eventually_ge_atTop (1 : ℝ)]
    with z hz hz' hz₁ p hp
  have hD : D * Real.exp (-z) ≤ 1/16 := by simpa using hz.le
  have hpow : z + 2 * z ^ 2 / c ≤ z ^ (3 : ℕ) := by
    have hh := mul_le_mul_of_nonneg_right hz' (sq_nonneg z)
    have hzz := mul_le_mul_of_nonneg_right hz₁ (by linarith : 0 ≤ z)
    linarith only [show (2/c + 1) * z^2 = 2*z^2/c + z^2 by ring, hh, hzz]
  calc
    _ ≤ D * Real.exp (-z + 2 * (-z^2/c)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        rw [show -z + 2 * (-z^2/c) = -(z + 2*z^2/c) by ring]
        exact neg_le_neg hpow)) Dpos.le
    _ = (D * Real.exp (-z)) * (Real.exp (-z^2/c)) ^ 2 := by
      rw [Real.exp_add, ← Real.exp_nat_mul]
      norm_num
      ring
    _ ≤ (1 / 16) * p ^ 2 :=
      mul_le_mul hD (pow_le_pow_left₀ (Real.exp_nonneg _) hp 2) (by positivity) (by norm_num)
    _ = _ := by ring

private theorem measurable_envelope {Ω : Type} [MeasurableSpace Ω] {L : Ω → Landscape}
    (hL : Measurable L) (α ζ z : ℝ) :
    MeasurableSet {ω | ∀ x y, gain (L ω) x y ≤ (1 + ζ)*z + (1 + ‖x‖ + ‖y‖)^α} := by
  have hc : IsClosed {K : Landscape | ∀ x y, gain K x y ≤ (1 + ζ)*z + (1 + ‖x‖ + ‖y‖)^α} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_le ((continuous_eval_const _).add continuous_const) continuous_const
  exact hL hc.measurableSet

private theorem meeting_set {Ω : Type} (L : Ω → Landscape) (α ζ z : ℝ) :
    {ω | IsMeetingInterval (L ω) 0 α ζ z} =
      ({ω | z ≤ gain (L ω) 0 0} ∩
        {ω | ∀ x y, gain (L ω) x y ≤ (1 + ζ)*z + (1 + ‖x‖ + ‖y‖)^α}) ∩
      {ω | ∃ X Y : Path, IsOptimalPath (L ω) 0 1 zero_lt_one X ∧
        IsOptimalPath (L ω) 0 1 zero_lt_one Y ∧
        (∀ u ∈ ({0, 1} : Set ℝ), ‖X u‖ ≤ z^4 ∧ ‖Y u‖ ≤ z^4) ∧
        ¬ PathsMeetIn (Icc 0 1) X Y ∧
        (99/100 : ℝ)*z ≤ gain (L ω) (X 0) (X 1) ∧
        (99/100 : ℝ)*z ≤ gain (L ω) (Y 0) (Y 1)}ᶜ := by
  classical
  ext ω
  simp only [IsMeetingInterval, zero_add, mem_ofPred_eq, mem_inter_iff,
    mem_compl_iff, not_exists, not_and, gain]
  constructor
  · rintro ⟨_, hA, hB, hC⟩
    exact ⟨⟨hA,hB⟩, fun X Y hX hY he hn hGX hGY => hn (hC X Y hX hY he hGX hGY)⟩
  · rintro ⟨⟨hA,hB⟩, hC⟩
    exact ⟨zero_lt_one,hA,hB, fun X Y hX hY he hGX hGY =>
      not_not.mp fun hn => hC X Y hX hY he hn hGX hGY⟩

private theorem half_measure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A E F : Set Ω} {p : ℝ} (hp : 0 ≤ p)
    (hA : P A = ENNReal.ofReal p)
    (hE : P Eᶜ ≤ ENNReal.ofReal (p/4)) (hF : P F ≤ ENNReal.ofReal (p/4)) :
    ENNReal.ofReal (p/2) ≤ P ((A ∩ E) ∩ Fᶜ) := by
  have hsub : A ⊆ ((A ∩ E) ∩ Fᶜ) ∪ (Eᶜ ∪ F) := by
    classical
    intro ω hω
    by_cases he : ω ∈ E
    · by_cases hf : ω ∈ F
      · exact Or.inr (Or.inr hf)
      · exact Or.inl ⟨⟨hω,he⟩,hf⟩
    · exact Or.inr (Or.inl he)
  have hh := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add_right ((measure_union_le _ _).trans (add_le_add hE hF)) _))
  rw [hA, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show p / 4 + p / 4 = p / 2 by ring] at hh
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top P _, ENNReal.ofReal_ne_top⟩) hh
  rw [ENNReal.toReal_ofReal hp, ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ p / 2)] at hr
  have hreal : p / 2 ≤ (P ((A ∩ E) ∩ Fᶜ)).toReal := by linarith only [hr]
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal (measure_ne_top P _))

/-- Lemma 9.4 of paper 2 (growth-bound form) with the disjoint-crossing, window, moment and
simultaneous composition inputs. -/
public theorem meetingIntervalGrowth_of
    (h1 : strong_limit_disjoint_path_probability_le_sq.Stmt)
    (h2 : strong_limit_window_bounds.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_max_composition_all_times.Stmt) :
    MeetingIntervalGrowth.Stmt := by
  classical
  intro η Cw δ cStar G α ζ hw hg hα hζ hζ'
  let β := min (α/2) (δ/(2+2*cStar))
  have hδ := hg.1
  have hcStar : 0 < cStar := hg.1.trans_le hg.2.1
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβα : β ≤ α/2 := min_le_left _ _
  have hab : 0 < α - β := by linarith
  obtain ⟨c,hc,hc₁,htail⟩ := origin_tail_bounds h3 h4 hw hg
  obtain ⟨D,d,hD,hd,hwindow⟩ := unit_window h2 hw hg hβ (min_le_right _ _)
  obtain ⟨C₀,hC₀,hlevel⟩ := exists_level_of_quadratic_lower_exponential_upper_holds c hc hc₁
  let a := 3 / d
  let r := max 5 (a / (α - β))
  let m := max (r + 5) ((a + 1 + r) * D / (δ / 6))
  let k := 4 * (1 + r + m)
  have hr : 5 ≤ r := le_max_left _ _
  have hm : r + 5 ≤ m := le_max_left _ _
  obtain ⟨C₁,hC₁⟩ := eventually_atTop.1
    ((polynomial_tail_small hc (show 0 < ζ/8 by positivity) k).and
      ((polynomial_tail_small hc (show 0 < (1/4:ℝ) by norm_num) k).and
        (window_exception_small (c := c) hD)))
  let C := max 8 (max C₀ (max C₁ (max 500 (4 / ζ))))
  have hC8 : 8 ≤ C := le_max_left _ _
  have hC : max C₀ (max C₁ (max 500 (4 / ζ))) ≤ C := le_max_right _ _
  refine ⟨C, by linarith, fun z₀ hz₀ => ⟨Real.exp (-z₀^(16:ℕ)/c)/2, by positivity, ?_⟩⟩
  intro Ω _ P _ Z hZ
  let L : Ω → Landscape := fun ω => (Z ω).1
  let p := originTail P L
  have hp := htail Ω P Z hZ
  obtain ⟨z,⟨hzz₀,hzz₈⟩,hlo,hup⟩ := hlevel ζ p hζ hζ' hp z₀
    ((le_max_left _ _).trans (hC.trans hz₀))
  have hzC := hz₀.trans hzz₀
  have hz₅ : 500 ≤ z := ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hC))).trans hzC
  have hzζ : 4 / ζ ≤ z := ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hC))).trans hzC
  have hz₁ : 1 ≤ z := by linarith
  have hz : 0 < z := by linarith
  obtain ⟨⟨hp0,hp1⟩,hpl,hpu⟩ := hp z hz₁
  change 0 < p z at hp0
  change p z ≤ 1 at hp1
  obtain ⟨ha', hb', he'⟩ := hC₁ z (((le_max_left _ _).trans ((le_max_right _ _).trans hC)).trans hzC)
  let R := z ^ r
  let v := z ^ a
  let τ := z ^ (-m)
  have hR : 1 ≤ R := Real.one_le_rpow hz₁ (by linarith)
  have hv : 1 ≤ v := Real.one_le_rpow hz₁ (by positivity)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hz _
  have hτR : τ ≤ 1 / (16 * R) := by
    apply (le_div_iff₀ (show 0 < 16 * R by positivity)).2
    have he : τ * R = z ^ (r-m) := by dsimp [τ,R]; rw [← Real.rpow_add hz]; congr 1; ring
    rw [show τ * (16 * R) = 16 * (τ * R) by ring, he]
    have h := Real.rpow_le_rpow_of_exponent_le hz₁ (show r-m ≤ -5 by linarith)
    rw [Real.rpow_neg hz.le, Real.rpow_ofNat] at h
    have h16 : (16 : ℝ) ≤ z ^ 5 := (show (16:ℝ) ≤ 500^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hz₅ _)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans ((mul_inv_le_iff₀ (by positivity)).2 (by simpa using h16))
  have hmod : (v * (2 * R)) ^ D * τ ^ (δ/6) ≤ 1 := by
    have hbase : v * (2*R) ≤ z ^ (a+1+r) := by
      rw [Real.rpow_add hz, Real.rpow_add hz, Real.rpow_one]
      dsimp only [v,R]
      have h₂ : (2 : ℝ) ≤ z := by linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hbase hD.le)
      (by positivity)).trans ?_
    rw [← Real.rpow_mul hz.le, show τ = z^(-m) from rfl, ← Real.rpow_mul hz.le,
      ← Real.rpow_add hz]
    have hm' := (div_le_iff₀ (show 0 < δ/6 by positivity)).1
      (show (a+1+r)*D/(δ/6) ≤ m from le_max_right _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hz₁
      (show (a+1+r)*D + -m*(δ/6) ≤ 0 by linarith only [hm'])).trans_eq (Real.rpow_zero z)
  have hmesh : (20 * R / τ) ^ 4 ≤ z ^ k := by
    have hh : 20 * R / τ ≤ z ^ (1+r+m) := by
      rw [div_eq_mul_inv, show τ = z^(-m) from rfl, Real.rpow_neg hz.le, inv_inv,
        Real.rpow_add hz, Real.rpow_add hz, Real.rpow_one]
      have h₂ : (20 : ℝ) ≤ z := by linarith
      gcongr
    exact (pow_le_pow_left₀ (by positivity) hh 4).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num [k, mul_comm])
  have hR₄ : z ^ 4 + 1 ≤ R := by
    have h5 : z^4+1 ≤ z^5 := by
      calc
        _ ≤ z^4+z^4 := add_le_add_right (one_le_pow₀ hz₁) _
        _ ≤ _ := by
          rw [show z^5 = z^4*z by ring, ← mul_two]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hz.le 4)
    exact h5.trans (by simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz₁ hr)
  obtain ⟨U,hU,hUt,hUW⟩ := hwindow Ω P Z hZ
  have hBad : P {ω | v < U ω} ≤ ENNReal.ofReal (p z ^ 2 / 16) := by
    refine (hUt v hv).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show v ^ d = z ^ (3 : ℕ) by
      dsimp only [v,a]
      rw [← Real.rpow_mul hz.le, div_mul_cancel₀ _ hd.ne', Real.rpow_ofNat]]
    exact he' (p z) hpl
  have hDisk (u : ℝ) :
      P {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ u+2 ≤ gain (L ω) x y} ≤
        ENNReal.ofReal (p z ^ 2 / 16 + z ^ k * p u) := by
    refine (disk_tail hw P hZ hUW hU hδ hD hR hτ hτR hmod u).trans ?_
    have hn : 0 ≤ z ^ k * p u := mul_nonneg (Real.rpow_nonneg hz.le _) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add (by positivity) hn]
    exact add_le_add hBad (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmesh ENNReal.toReal_nonneg))
  let E := {ω | ∀ x y, gain (L ω) x y ≤ (1+ζ)*z+(1+‖x‖+‖y‖)^α}
  have hE : P Eᶜ ≤ ENNReal.ofReal (p z / 4) := by
    have hsub : Eᶜ ≤ᵐ[P] {ω | v < U ω} ∪
        {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ (1+ζ/2)*z+2 ≤ gain (L ω) x y} := by
      filter_upwards [hUW] with ω hwin hω
      by_cases hv' : v < U ω
      · exact Or.inl hv'
      · right
        change ¬ ∀ x y, gain (L ω) x y ≤ _ at hω
        push Not at hω
        obtain ⟨x,y,hxy⟩ := hω
        let b := 1 + ‖x‖ + ‖y‖
        change (1+ζ)*z + b^α < gain (L ω) x y at hxy
        have hb : 1 ≤ b := by dsimp [b]; linarith [norm_nonneg x, norm_nonneg y]
        have hbr : b < R := by
          by_contra! hbr
          have hrα : a ≤ r * (α-β) := (div_le_iff₀ hab).1 (le_max_right _ _)
          have hvr : v ≤ b ^ (α-β) := by
            refine (Real.rpow_le_rpow_of_exponent_le hz₁ hrα).trans ?_
            rw [Real.rpow_mul hz.le]
            exact Real.rpow_le_rpow (by positivity) hbr hab.le
          have hbd : gain (L ω) x y ≤ b ^ α := by
            calc
              _ ≤ U ω * b ^ β := (le_abs_self _).trans (hwin.1 x y)
              _ ≤ b ^ (α-β) * b ^ β :=
                mul_le_mul_of_nonneg_right ((le_of_not_gt hv').trans hvr) (by positivity)
              _ = _ := by rw [← Real.rpow_add (by positivity)]; ring_nf
          have hpos : 0 ≤ (1+ζ)*z := by positivity
          linarith only [hxy,hbd,hpos]
        have hζz := (div_le_iff₀ hζ).1 hzζ
        refine ⟨x,y,?_,?_,?_⟩
        · dsimp [b] at hbr
          linarith [norm_nonneg y]
        · dsimp [b] at hbr
          linarith [norm_nonneg x]
        · have hbα : 0 ≤ b ^ α := Real.rpow_nonneg (zero_le_one.trans hb) _
          linarith only [hxy,hζz,hbα]
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
      ((add_le_add hBad (hDisk _)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by
      exact add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hz.le _) ENNReal.toReal_nonneg))]
    apply ENNReal.ofReal_le_ofReal
    have hmul : z ^ k * p ((1+ζ/2)*z) ≤ p z / 8 := by
      refine (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hz.le _)).trans ?_
      rw [Real.rpow_add hp0, Real.rpow_one, mul_left_comm]
      nlinarith only [mul_le_mul_of_nonneg_left (ha' _ hp0.le hpu) hp0.le]
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hp1 hp0.le]
  let F := {ω | ∃ X Y : Path, IsOptimalPath (L ω) 0 1 zero_lt_one X ∧
        IsOptimalPath (L ω) 0 1 zero_lt_one Y ∧
        (∀ u ∈ ({0, 1} : Set ℝ), ‖X u‖ ≤ z^4 ∧ ‖Y u‖ ≤ z^4) ∧
        ¬ PathsMeetIn (Icc 0 1) X Y ∧
        (99/100 : ℝ)*z ≤ gain (L ω) (X 0) (X 1) ∧
        (99/100 : ℝ)*z ≤ gain (L ω) (Y 0) (Y 1)}
  let S := {ω | (((197/200 : ℝ)*z : ℝ) : EReal) ≤
    ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < z^4+1 ∧ ‖y‖ < z^4+1), (gain (L ω) x y : EReal)}
  have hdis : NullMeasurableSet F P ∧ P F ≤ P S ^ 2 := by
    exact h1 η Cw hw Ω P Z hZ (z^4) ((99/100)*z) ((197/200)*z)
      (one_le_pow₀ hz₁) (by linarith)
  have hS : P S ≤ ENNReal.ofReal ((p z) ^ (1/2:ℝ) / 2) := by
    have hsub : S ⊆ {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ (49/50)*z+2 ≤ gain (L ω) x y} := by
      intro ω hω
      change ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ (49/50)*z+2 ≤ gain (L ω) x y
      by_contra! h
      have hub : (⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < z^4+1 ∧ ‖y‖ < z^4+1),
          (gain (L ω) x y : EReal)) ≤ (((49/50 : ℝ)*z+2 : ℝ) : EReal) := by
        refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => EReal.coe_le_coe_iff.mpr ?_
        exact (h x y (hxy.1.le.trans hR₄) (hxy.2.le.trans hR₄)).le
      exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith : (49/50:ℝ)*z+2 < (197/200)*z)))
        (hω.trans hub)
    refine (measure_mono hsub).trans ((hDisk _).trans (ENNReal.ofReal_le_ofReal ?_))
    have hsmall : z^k * p ((49/50)*z) ≤ (p z) ^ (1/2:ℝ) / 8 := by
      refine (mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hz.le _)).trans ?_
      rw [show (3/4:ℝ) = 1/2+1/4 by norm_num, Real.rpow_add hp0, mul_left_comm]
      nlinarith only [mul_le_mul_of_nonneg_left (hb' _ hp0.le hpu) (Real.rpow_nonneg hp0.le (1/2:ℝ))]
    have hpow : (p z)^2 ≤ (p z)^(1/2:ℝ) := by
      rw [← Real.rpow_ofNat (p z) 2]
      exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by norm_num)
    nlinarith only [hsmall,hpow,Real.rpow_nonneg hp0.le (1/2:ℝ)]
  have hF : P F ≤ ENNReal.ofReal (p z / 4) := by
    refine hdis.2.trans ((pow_le_pow_left' hS 2).trans_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity), div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp0.le]
    norm_num
  have hz₀₁ : 1 ≤ z₀ := by linarith
  refine ⟨z, ⟨hzz₀, hzz₈⟩, ?_, ?_⟩
  · rw [meeting_set]
    exact ((measurableSet_le measurable_const
      ((WindowProof.measurable_gain_eval 0 1 zero_lt_one 0 0).comp hZ.choose_spec.2.1.fst)).inter
        (measurable_envelope hZ.choose_spec.2.1.fst α ζ z)).nullMeasurableSet.inter hdis.1.compl
  · rw [meeting_set]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (half_measure P hp0.le
      (ofReal_originTail P L z).symm hE hF)
    have hsq : z ^ 2 ≤ z₀ ^ (16:ℕ) := (pow_le_pow_left₀ hz.le hzz₈ 2).trans_eq (by rw [← pow_mul])
    refine div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr ?_).trans hpl) (by norm_num)
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) hc.le

end KPZ.Strong
