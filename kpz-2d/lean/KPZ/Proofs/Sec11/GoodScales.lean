module

public import KPZ.Statements.Sec11.Meetings
public import KPZ.Statements.Sec11.Units
public import KPZ.Statements.Sec11.Existence
import KPZ.Proofs.Sec11.GoodScales.Blocks
import KPZ.Proofs.Sec11.GoodScales.Composition
import KPZ.Proofs.Sec11.GoodScales.Counting
import KPZ.Proofs.Sec11.GoodScales.Events
import KPZ.Proofs.Sec11.GoodScales.Intervals
import KPZ.Proofs.Sec11.Optimal.Meeting
import KPZ.Proofs.Foundations.PathEvents.Independence
import KPZ.Statements.Sec11.LimitInstances

/-! Good scales (Lemma 11.12). The probability estimate counts independent local tests and
charges failures beyond the test interval to the distant windows that cause them. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZ

open GoodScalesProof

private theorem translated_size {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Landscape × LimitHeight} (hZ : Measurable Z) {τ : ℝ}
    (h : P.map (translateLimit τ 0 ∘ Z) = P.map Z) (r : ℝ) (hr : 0 < r) :
    limitSize P (fun ω => (translateLimit τ 0 (Z ω)).1) r hr =
      limitSize P (fun ω => (Z ω).1) r hr := by
  let f := fun w : Landscape × LimitHeight => landscapeValue w.1 0 r hr 0 0
  have hf : Measurable f := by unfold f landscapeValue; fun_prop
  unfold limitSize
  congr 1
  change Var[f ∘ (translateLimit τ 0 ∘ Z); P] = Var[f ∘ Z; P]
  rw [← variance_map hf.aemeasurable ((measurable_translate τ).comp hZ).aemeasurable,
    h, variance_map hf.aemeasurable hZ.aemeasurable]

private theorem multiply_test_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M D : Set Ω) (E : ℕ → Set Ω)
    (hD : P (M ∩ D) = P M * P D)
    (hE : ∀ j, P (M ∩ E j) = P M * P (E j))
    (hDsmall : P D ≤ 1/8) (hEsmall : (∑' j, P (E j)) ≤ 1/2) :
    P M * (1/4) ≤ P (M ∩ (D ∪ ⋃ j, E j)ᶜ) := by
  let T := M ∩ (D ∪ ⋃ j, E j)ᶜ
  have hcover : M ⊆ T ∪ ((M ∩ D) ∪ ⋃ j, M ∩ E j) := by
    intro ω hω
    by_cases h : ω ∈ D ∪ ⋃ j, E j
    · right
      rcases h with h | h
      · exact Or.inl ⟨hω,h⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨j,hω,hj⟩)
    · exact Or.inl ⟨hω,h⟩
  have hbad : P ((M ∩ D) ∪ ⋃ j, M ∩ E j) ≤ P M * (3/4) := by
    refine (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)) |>.trans ?_
    simp only [hD, hE, ENNReal.tsum_mul_left, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((add_le_add hDsmall hEsmall).trans ?_) zero_le
    have hn : (1/8 : ℝ≥0) + 1/2 ≤ 3/4 := NNReal.coe_le_coe.mp (by norm_num [NNReal.coe_div])
    simpa only [ENNReal.coe_add, ENNReal.coe_div (show (8 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hn
  have h34 : (3/4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hh := (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P _,
    ENNReal.mul_ne_top (measure_ne_top P _) h34⟩) hh
  have hh'' : (P M).toReal * (1/4) ≤ (P T).toReal := by
    simp only [ENNReal.toReal_add (measure_ne_top P _) (ENNReal.mul_ne_top (measure_ne_top P _) h34),
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hh'
    linarith
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top P _) (by finiteness))
    (measure_ne_top P _)).1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hh''

public theorem strong_limit_no_good_scale_tail_holds_of
    (h1 : strong_limit_meeting_interval_positive_probability.Stmt)
    (h2 : strong_limit_window_bounds.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_exists_and_fixed_time_properties.Stmt) :
    strong_limit_no_good_scale_tail.Stmt := by
  classical
  intro η Cw δ cStar G hw hgrowth
  have hδ := hgrowth.1
  have hδc := hgrowth.2.1
  have hc := hgrowth.2.2.1
  have hc0 := hδ.le.trans hδc
  let α := δ / (4 + 4*cStar)
  let κ := δ / 4
  have hα : 0 < α := by dsimp [α]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hα' : α ≤ δ / (2 + 2*cStar) := by
    dsimp [α]
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  have hα1 : α ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨C,_,_,hC,_,hunit⟩ := h3 η Cw δ cStar G hw hgrowth
  obtain ⟨B,b,hB,hb,hwindow⟩ := h2 η Cw δ cStar G α hw hgrowth hα hα'
  obtain ⟨V,hV,hthreshold⟩ := choose_threshold hB hb hκ
  let D := blockConstant C δ cStar * V
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_blockConstant hC hδ hc0) hV
  obtain ⟨K,hK,hthrough⟩ := isGoodScaleAt_of_meeting_interval_of_block_bounds_holds δ cStar D hδ hδc hc hD
  let ζ := min (1/100 : ℝ) (1/(200*K))
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  obtain ⟨A,hA,hmeet⟩ := h1 η Cw δ cStar G α ζ hw hgrowth hα hζ (min_le_left _ _)
  let z₀ := max A K
  obtain ⟨p₀,hp₀,hmeeting⟩ := hmeet z₀ (le_max_left _ _)
  let p := min p₀ 1 / 4
  have hp : 0 < p := div_pos (lt_min hp₀ zero_lt_one) (by norm_num)
  have hp1 : p ≤ 1 := by dsimp [p]; linarith [min_le_right p₀ 1]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2 * (2⁻¹ : ℝ)^k ≤ p / 8 := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).eventually (eventually_lt_nhds (show 0 < p/16 by positivity))
    obtain ⟨j,hj⟩ := hh.exists
    exact ⟨j, by linarith⟩
  let gap := 2*k+1
  have hgap : 0 < gap := by dsimp [gap]; omega
  let c := p / (8 * gap)
  refine ⟨2 * Real.exp (p/8), c, by positivity, by positivity, ?_⟩
  intro Ω _ P _ Z₀ hZ₀ τ r₀ hr₀ i₀ m _hm
  dsimp only
  let r := fun j : ℕ => (8 : ℝ)^j * r₀
  let hr := fun j : ℕ => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 8) j) hr₀
  let bad := {ω | ∀ i ∈ Ico i₀ (i₀+m),
    ¬ IsGoodScaleAt (Z₀ ω).1 τ (r i) (limitSize P (fun ω' => (Z₀ ω').1) (r i) (hr i))}
  change NullMeasurableSet bad P ∧ P bad ≤ _
  have hZ₀m := hZ₀.choose_spec.2.1
  refine ⟨?_, ?_⟩
  · have he : bad = ⋂ i ∈ Ico i₀ (i₀+m), {ω |
        ¬ IsGoodScaleAt (Z₀ ω).1 τ (r i) (limitSize P (fun ω' => (Z₀ ω').1) (r i) (hr i))} := by
      ext ω
      simp only [bad, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact NullMeasurableSet.biInter (Set.to_countable _) fun i _ =>
      notGood_nullMeasurable P hZ₀m.fst _ _ _
  let fixed := (h4 η Cw hw).2
  obtain ⟨_,_,_,_,_,htr₀,_⟩ := fixed Ω P Z₀ hZ₀
  let Z := translateLimit τ 0 ∘ Z₀
  have hZ := translate_strongLimit hZ₀ τ (htr₀ τ 0)
  have hZm : Measurable Z := (measurable_translate τ).comp hZ₀m
  obtain ⟨_,_,_,hind,_,_,_⟩ := fixed Ω P Z hZ
  let q := fun i => limitSize P (fun ω => (Z ω).1) (r i) (hr i)
  let F := fun i ω => rescaleLimit (r i) (q i) (hr i) (Z ω)
  obtain ⟨hres,_,hratio,_,_,_⟩ := hunit Ω P Z hZ
  have hq (i : ℕ) : 0 < q i := (hres (r i) (hr i)).2.1
  have hF (i : ℕ) : IsStrongLimit η Cw P (F i) := (hres (r i) (hr i)).2.2.2
  have hquot (i j : ℕ) (hij : i ≤ j) :
      C⁻¹ * ((8 : ℝ) ^ ((j : ℤ)-i)) ^ δ ≤ q j / q i ∧
        q j / q i ≤ C * ((8 : ℝ) ^ ((j : ℤ)-i)) ^ cStar := by
    have he : r j / r i = (8 : ℝ) ^ ((j : ℤ) - i) := by
      dsimp [r]
      rw [zpow_sub₀ (by norm_num : (8 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
      field_simp
    simpa only [q, ← he] using hratio (r j) (r i) (hr i)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hr₀.le)
  have getWindow (Y : Ω → Landscape × LimitHeight) (hY : IsStrongLimit η Cw P Y)
      (a b : ℝ) (hlen : b-a ≤ 8) :=
    hwindow Ω P Y hY (Icc a b) ordConnected_Icc (fun s hs t ht => by linarith [hs.1,ht.2])
  obtain ⟨U₀,hU₀m,hU₀1,hU₀t,hU₀w⟩ := getWindow (F 0) (hF 0) (-1) 0 (by norm_num)
  choose U hUm hU1 hUt hUw using fun i => getWindow (F i) (hF i) (-8) (-1) (by norm_num)
  choose U' hU'm hU'1 hU't hU'w using fun i => getWindow (F i) (hF i) (-8) (-2) (by norm_num)
  let full : ℕ → Ω → ℝ := fun j => Nat.casesOn j U₀ U
  have hfull1 (j : ℕ) : ∀ ω, 1 ≤ full j ω := by cases j; exact hU₀1; exact hU1 _
  have hfullt (j : ℕ) (x : ℝ) (hx : 1 ≤ x) : P {ω | x < full j ω} ≤
      ENNReal.ofReal (B * Real.exp (-(x^b))) := by cases j; exact hU₀t x hx; exact hUt _ x hx
  let L := fun ω => (Z ω).1
  let mid := fun i => Icc (-8*r i) (-2*r i)
  let meet := fun i => Icc (-2*r i) (-r i)
  have hfullm (j : ℕ) : Measurable[landscapeSigma L (block r₀ j)] (full j) := by
    cases j with
    | zero =>
      have h := sigma_rescale Z (q := q 0) (hr 0) (I := Icc (-1 : ℝ) 0) (J := block r₀ 0)
        (fun u hu => by simpa only [r, pow_zero, one_mul] using ordinates_in_base hr₀ hu)
      exact hU₀m.mono h le_rfl
    | succ i =>
      exact (hUm i).mono (sigma_rescale Z (q := q i) (hr i)
        (fun _ hu => ordinates_in_block hr₀ hu)) le_rfl
  have hU'mid (i : ℕ) : Measurable[landscapeSigma L (mid i)] (U' i) := by
    refine (hU'm i).mono (sigma_rescale Z (q := q i) (hr i) ?_) le_rfl
    intro u hu
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hu.1 (hr i).le],
      by linarith [mul_le_mul_of_nonneg_left hu.2 (hr i).le]⟩
  have hfullMeas (j : ℕ) : Measurable (full j) := (hfullm j).mono (sigma_le hZm.fst _) le_rfl
  have hfullInd : iIndepFun full P := by
    apply iIndepFun_iff_finset.mpr
    intro S
    apply (iIndepFun_iff_iIndep _ _ _).mpr
    have hh := finite_fields hind (fun j : S => block r₀ j) (fun j => block_ordConnected r₀ j)
      (fun i j hij => block_disjoint hr₀.le (Subtype.val_injective.ne hij))
    exact iIndep_of_iIndep_of_le hh fun j => (hfullm j).comap_le
  let φ := threshold V κ
  have htfull (j d : ℕ) : P {ω | φ d < full j ω} ≤
      ENNReal.ofReal ((1/8 : ℝ) * Real.exp (-4*d)) :=
    (hfullt j _ (hthreshold d).1).trans (ENNReal.ofReal_le_ofReal (hthreshold d).2)
  have hmidTail (i : ℕ) : P {ω | V < U' i ω} ≤ 1/8 := by
    have hh := (hthreshold 0).2
    rw [threshold_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hh
    have h := (hU't i V hV).trans (ENNReal.ofReal_le_ofReal hh)
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using h
  let J := fun i ω => translateLimit (-2) 0 (F i ω)
  have hJ (i : ℕ) : IsStrongLimit η Cw P (J i) :=
    translate_strongLimit (hF i) (-2) (((fixed Ω P (F i) (hF i)).2.2.2.2.2.1) (-2) 0)
  choose z hz _hzNull hzProb using fun i => hmeeting Ω P (J i) (hJ i)
  have hJm (i : ℕ) : Measurable (fun ω => (J i ω).1) := (hJ i).choose_spec.2.1.fst
  choose M hMm hMrep using fun i => meeting_rep P (hJm i) α ζ (z i)
  have hMmeet (i : ℕ) : MeasurableSet[landscapeSigma L (meet i)] (M i) := by
    have ht := sigma_translate (F i) (-2) (I := Icc 0 1) (J := Icc (-2) (-1))
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hs := sigma_rescale Z (q := q i) (hr i) (I := Icc (-2) (-1)) (J := meet i)
      (fun u hu => ⟨by linarith [mul_le_mul_of_nonneg_left hu.1 (hr i).le],
        by linarith [mul_le_mul_of_nonneg_left hu.2 (hr i).le]⟩)
    exact (ht.trans hs) _ (hMm i)
  have hMprob (i : ℕ) : ENNReal.ofReal p₀ ≤ P (M i) :=
    (hzProb i).trans_eq (measure_congr (hMrep i))
  let Dbad := fun i => {ω | V < U' i ω}
  let E := fun i j => if j ≠ i+1 ∧ Nat.dist (i+1) j ≤ k then {ω | φ (Nat.dist (i+1) j) < full j ω} else ∅
  let test := fun i => M i ∩ (Dbad i ∪ ⋃ j, E i j)ᶜ
  have hDmeas (i : ℕ) : MeasurableSet[landscapeSigma L (mid i)] (Dbad i) := by
    let : MeasurableSpace Ω := landscapeSigma L (mid i)
    exact measurableSet_lt measurable_const (hU'mid i)
  have hEmeas (i j : ℕ) : MeasurableSet[landscapeSigma L (block r₀ j)] (E i j) := by
    let : MeasurableSpace Ω := landscapeSigma L (block r₀ j)
    unfold E
    split
    · exact measurableSet_lt measurable_const (hfullm j)
    · exact MeasurableSet.empty
  have htestLocal (i : ℕ) : MeasurableSet[landscapeSigma L (groupBlock r₀ (i+1) k)] (test i) := by
    obtain ⟨hm,hu,_,_⟩ := meeting_slabs hr₀ i
    have hsub := block_subset_group hr₀.le (show Nat.dist (i+1) (i+1) ≤ k by simp)
    let : MeasurableSpace Ω := landscapeSigma L (groupBlock r₀ (i+1) k)
    refine ((GoodScalesProof.sigma_mono (hm.trans hsub)) _ (hMmeet i)).inter
      (((GoodScalesProof.sigma_mono (hu.trans hsub)) _ (hDmeas i)).union (.iUnion fun j => ?_)).compl
    by_cases hj : j ≠ i+1 ∧ Nat.dist (i+1) j ≤ k
    · exact (GoodScalesProof.sigma_mono (block_subset_group hr₀.le hj.2)) _ (hEmeas i j)
    · simp [E, hj]
  have htestProb (i : ℕ) : ENNReal.ofReal p ≤ P (test i) := by
    obtain ⟨_,_,hd,hdis⟩ := meeting_slabs hr₀ i
    have hEsmall : (∑' j, P (E i j)) ≤ 1/2 := by
      calc
        _ ≤ ∑' j, (1/8 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)^(Nat.dist (i+1) j) := by
          apply ENNReal.tsum_le_tsum
          intro j
          unfold E
          split
          · exact (htfull j _).trans (tail_le_geometric _)
          · simp
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          refine (mul_le_mul_of_nonneg_left (tsum_dist_le (i+1) _) zero_le).trans ?_
          rw [ENNReal.tsum_geometric_two]
          have hn : (1/8 : ℝ≥0) * (2*2) ≤ 1/2 := NNReal.coe_le_coe.mp (by norm_num [NNReal.coe_div])
          simpa only [ENNReal.coe_mul, ENNReal.coe_div (show (8 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat] using
            ENNReal.coe_le_coe.mpr hn
    have h := multiply_test_probability (P := P) (M i) (Dbad i) (E i)
      ((Indep_iff _ _ _).1 (two_fields hind ordConnected_Icc ordConnected_Icc hd) _ _ (hMmeet i) (hDmeas i))
      (fun j => by
        by_cases hj : j = i+1
        · simp [E, hj]
        · exact (Indep_iff _ _ _).1 (two_fields hind ordConnected_Icc (block_ordConnected r₀ j) (hdis j hj))
            _ _ (hMmeet i) (hEmeas i j)) (hmidTail i) hEsmall
    refine (le_trans ?_ h)
    have hm : ENNReal.ofReal (min p₀ 1) ≤ P (M i) :=
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hMprob i)
    rw [show p = min p₀ 1 * (1/4) by dsimp [p]; ring, ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1/4),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_right hm zero_le
  have anyComp (Y : Ω → Landscape × LimitHeight) (hY : IsStrongLimit η Cw P Y) :
      ∀ᵐ ω ∂P, ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t),
        HasMaxCompositionAt (Y ω).1 s u t hsu hut := by
    apply ae_composition (η := η) (Cw := Cw) (δ := δ) (α := α) hδ hα1 (fixed Ω P Y hY).2.1
    · intro r hr
      have hh := (hunit Ω P Y hY).1 r hr
      exact ⟨hh.2.1, hh.2.2.2⟩
    · intro F hF
      obtain ⟨U,_,hU,_,h⟩ := getWindow F hF (-1) 1 (by norm_num)
      exact ⟨U,hU,h.mono fun _ hw => hw.1⟩
  have hgoodAE : ∀ᵐ ω ∂P, ∀ i, ω ∈ test i →
      (∀ j, j ≠ i+1 → full j ω ≤ φ (Nat.dist (i+1) j)) →
      IsGoodScaleAt (Z₀ ω).1 τ (r i) (limitSize P (fun ω' => (Z₀ ω').1) (r i) (hr i)) := by
    filter_upwards [ae_all_iff.mpr (fun i => anyComp (F i) (hF i)), ae_all_iff.mpr hUw,
      hU₀w, ae_all_iff.mpr hU'w, ae_all_iff.mpr hMrep] with ω hcomp hwide hbase hmidwin hm
    intro i hi hsmall
    have hmeet_i : IsMeetingInterval (F i ω).1 (-2) α ζ (z i) :=
      meeting_of_translated (-2) α ζ (z i) (F i ω) (Eq.mpr (hm i) hi.1)
    have hu' : U' i ω ≤ V := le_of_not_gt (fun h => hi.2 (Or.inl h))
    have hg : IsGoodScaleAt (F i ω).1 0 1 1 :=
      hthrough _ i ζ (z i) hζ (min_le_right _ _) ((le_max_right _ _).trans (hz i).1)
        (hcomp i) hmeet_i
        (window_to_blocks hr₀ hδ hδc hc hC hV q hq hquot (Z ω) i
          (fun j => full j ω) (U' i ω) (fun j => hfull1 j ω) (hU'1 i ω)
          (by simpa only [φ, threshold, κ] using hsmall) hu' (fun j => (hwide j).1) hbase.1 (hmidwin i).1)
    have hqeq := translated_size hZ₀m (htr₀ τ 0) (r i) (hr i)
    rw [← hqeq]
    exact good_of_good_translated τ (r i) (q i) (Z₀ ω)
      (good_of_good_in_units (hr i) (hq i) (Z ω) hg)
  let n := m/gap
  let idx := fun i : Fin n => i₀ + (i : ℕ)*gap
  let pos := fun i : Fin n => idx i+1
  have hposOrd : StrictMono pos := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hgap) _) _
  have hsep {i j : Fin n} (hij : i < j) : pos i + (2*k+1) ≤ pos j := by
    have h := Nat.mul_le_mul_right gap (Nat.succ_le_of_lt (show (i : ℕ) < j from hij))
    simp only [Nat.succ_mul] at h
    dsimp [pos,idx,gap] at *
    omega
  have hgroup : iIndep (fun i : Fin n => landscapeSigma L (groupBlock r₀ (pos i) k)) P :=
    hind n _ (fun i => group_ordConnected r₀ (pos i) k) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact group_disjoint hr₀.le (hsep h)
      · exact (group_disjoint hr₀.le (hsep h)).symm)
  have htests : iIndepSet (fun i : Fin n => test (idx i)) P :=
    Foundations.indepSetOfAEEq Ω P _ _ hgroup _ (fun i => ⟨_, htestLocal (idx i), Filter.EventuallyEq.rfl⟩)
  have hidx (i : Fin n) : idx i ∈ Ico i₀ (i₀ + m) := by
    have h : (i : ℕ) * gap < m := (Nat.mul_lt_mul_of_pos_right i.isLt hgap).trans_le (Nat.div_mul_le_self m gap)
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h _⟩
  have hbadAE : ∀ᵐ ω ∂P, ω ∈ bad → ∀ i : Fin n, ω ∈ test (idx i) →
      ∃ j, k < Nat.dist (pos i) j ∧ φ (Nat.dist (pos i) j) < full j ω := by
    filter_upwards [hgoodAE] with ω hh
    intro hω i hi
    apply Classical.byContradiction
    intro hfail
    have hsmall (j : ℕ) (hj : j ≠ idx i+1) : full j ω ≤ φ (Nat.dist (idx i+1) j) := by
      by_cases hj' : Nat.dist (idx i+1) j ≤ k
      · exact le_of_not_gt fun h => hi.2 (Or.inr (mem_iUnion.mpr ⟨j, by
          simpa only [E, ite_eq_left (And.intro hj hj'), mem_ofPred_eq] using h⟩))
      · exact le_of_not_gt (fun h => hfail ⟨j, lt_of_not_ge hj', h⟩)
    exact hω (idx i) (hidx i) (hh (idx i) hi hsmall)
  have hprob := test_tail hposOrd.injective full hfullMeas hfullInd htfull
    (fun i : Fin n => test (idx i)) (fun i => (sigma_le hZm.fst _) _ (htestLocal (idx i)))
    htests hp.le hp1 hk (fun i => htestProb (idx i)) bad hbadAE
  refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hmg : (m : ℝ) < (gap : ℝ) * ((n : ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hgap
  have hg0 : 0 < (gap : ℝ) := by exact_mod_cast hgap
  have he : (m : ℝ) / gap ≤ (n : ℝ)+1 := (div_le_iff₀ hg0).2 (by linarith [hmg])
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ p/8 by positivity)
  dsimp [c]
  linarith only [hh, show p / (8 * (gap : ℝ)) * m = (p/8) * (m / gap) by ring]

end KPZ
