module

public import KPZ.Proofs.Sec11.Kernels.Modulus
public import KPZ.Proofs.Sec11.Kernels.CutMeas

/-! Uniform convergence in probability of the max-plus composition error. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

@[expose] public noncomputable def cutError (W : KernelScale Cw) (η : Mollifier)
    (M s u t : ℝ) (ω : W.Ω) : ℝ≥0∞ :=
  ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < M ∧ ‖y‖ < M),
    ENNReal.ofReal |W.landscape η s t x y ω - cutMaximum W η s u t x y ω|

private theorem modulus_test {f g : Plane → Plane → ℝ} {M τ e : ℝ}
    (he : 0 ≤ e) (h : kernelModulus M τ f g ≤ ENNReal.ofReal e)
    {x y x' y' : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) (hx' : ‖x'‖ < M) (hy' : ‖y'‖ < M)
    (hxy : ‖x - x'‖ + ‖y - y'‖ ≤ τ) : |f x y - g x' y'| ≤ e := by
  apply (ENNReal.ofReal_le_ofReal_iff he).1
  refine le_trans ?_ h
  unfold kernelModulus
  refine le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le x' (le_iSup_of_le y' ?_)))
  have hh : ‖x‖ < M ∧ ‖y‖ < M ∧ ‖x'‖ < M ∧ ‖y'‖ < M ∧
      ‖x - x'‖ + ‖y - y'‖ ≤ τ := ⟨hx, hy, hx', hy', hxy⟩
  exact le_iSup_of_le hh le_rfl

private theorem error_from_grid (W : KernelScale Cw) {M Q s u t τ e : ℝ} {ω : W.Ω}
    (hT : 1 ≤ W.T) (hmesh : 8 * W.T⁻¹ ≤ 1) (hτ : 8 * W.T⁻¹ ≤ τ)
    (hQ : M + 1 ≤ Q) (he : 0 ≤ e)
    (hconf : ∀ x y : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 →
      IsAttainedMax (fun z => W.landscape η s u x z ω + W.landscape η u t z y ω)
        (cutMaximum W η s u t x y ω) ∧
      ∀ z, W.landscape η s u x z ω + W.landscape η u t z y ω =
        cutMaximum W η s u t x y ω → ‖z‖ < Q)
    (hg : ∀ x y : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → OnGrid W.T (M + 1) x y →
      |W.landscape η s t x y ω - cutMaximum W η s u t x y ω| ≤ e)
    (hmod : ∀ a b : ℝ, ((a, b) = (s, u) ∨ (a, b) = (u, t) ∨ (a, b) = (s, t)) →
      kernelModulus Q τ (fun x y => W.landscape η a b x y ω)
        (fun x y => W.landscape η a b x y ω) ≤ ENNReal.ofReal e) :
    cutError W η M s u t ω ≤ ENNReal.ofReal (4 * e) := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨w, hw⟩ := endpointCoordinates_surjective (x, y)
  let xy := gridEndpoints W.T (floorCoords W.T⁻¹ w)
  have hx : ‖(endpointCoordinates w).1‖ < M := by rw [hw]; exact hxy.1
  have hy : ‖(endpointCoordinates w).2‖ < M := by rw [hw]; exact hxy.2
  obtain ⟨hgrid, hx', hy', hdist⟩ := round_base hT hmesh hx hy
  change ‖xy.1 - (endpointCoordinates w).1‖ + ‖xy.2 - (endpointCoordinates w).2‖ ≤ _ at hdist
  rw [hw, norm_sub_rev xy.1 x, norm_sub_rev xy.2 y] at hdist
  have hdist' := hdist.trans hτ
  have hx1 := hxy.1.trans (lt_add_one M)
  have hy1 := hxy.2.trans (lt_add_one M)
  obtain ⟨⟨hF, z, hz⟩, hcz⟩ := hconf x y hx1 hy1
  obtain ⟨⟨hF', z', hz'⟩, hcz'⟩ := hconf xy.1 xy.2 hx' hy'
  have hb (v : Plane) (hv : ‖v‖ < Q) :
      |(W.landscape η s u x v ω + W.landscape η u t v y ω) -
        (W.landscape η s u xy.1 v ω + W.landscape η u t v xy.2 ω)| ≤ 2 * e := by
    have h₁ := modulus_test he (hmod s u (Or.inl rfl)) (hx1.trans_le hQ) hv
      (hx'.trans_le hQ) hv (by rw [sub_self, norm_zero, add_zero]; linarith [norm_nonneg (y - xy.2)])
    have h₂ := modulus_test he (hmod u t (Or.inr (Or.inl rfl))) hv (hy1.trans_le hQ)
      hv (hy'.trans_le hQ) (by rw [sub_self, norm_zero, zero_add]; linarith [norm_nonneg (x - xy.1)])
    calc
      _ = |(W.landscape η s u x v ω - W.landscape η s u xy.1 v ω) +
          (W.landscape η u t v y ω - W.landscape η u t v xy.2 ω)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hmax : |cutMaximum W η s u t x y ω - cutMaximum W η s u t xy.1 xy.2 ω| ≤ 2 * e := by
    have hh := abs_le.1 (hb z (hcz z hz))
    have hh' := abs_le.1 (hb z' (hcz' z' hz'))
    have hl := hF z'
    have hr := hF' z
    dsimp only at hz hz' hl hr
    exact abs_le.2 ⟨by linarith only [hh'.1, hl, hz'], by linarith only [hh.2, hr, hz]⟩
  have h₁ := modulus_test he (hmod s t (Or.inr (Or.inr rfl))) (hx1.trans_le hQ) (hy1.trans_le hQ)
    (hx'.trans_le hQ) (hy'.trans_le hQ) hdist'
  have h₂ := hg xy.1 xy.2 hx' hy' hgrid
  have h₃ := abs_sub_le (W.landscape η s t x y ω) (W.landscape η s t xy.1 xy.2 ω)
    (cutMaximum W η s u t x y ω)
  have h₄ := abs_sub_le (W.landscape η s t xy.1 xy.2 ω) (cutMaximum W η s u t xy.1 xy.2 ω)
    (cutMaximum W η s u t x y ω)
  rw [abs_sub_comm (cutMaximum W η s u t xy.1 xy.2 ω) (cutMaximum W η s u t x y ω)] at h₄
  linarith only [h₁, h₂, h₃, h₄, hmax]

private theorem positive_real_below {e : ℝ≥0∞} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ e := by
  by_cases h : e = ∞
  · exact ⟨1, one_pos, h ▸ le_top⟩
  · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' h, (ENNReal.ofReal_toReal h).le⟩

open Classical in
private theorem radius_bounded {S : ℕ → KernelScale Cw} {V : (n : ℕ) → (S n).Ω → ℝ≥0∞}
    {B c : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ n in atTop, Measurable (V n) ∧ eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B) :
    let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
    IsBoundedInProbability (fun n => (S n).P) N := by
  classical
  let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
  have hm (n : ℕ) : Measurable (N n) := by
    by_cases h : Measurable (V n)
    · simp only [N, ite_eq_left h]
      exact ((ENNReal.measurable_toReal.comp h).const_mul c).const_add 1
    · simpa only [N, ite_eq_right h] using (measurable_const (a := (0 : ℝ)))
  refine ⟨fun n => (hm n).aemeasurable, ?_⟩
  have hRT : Tendsto (fun R : ℝ => (R - 1) / c) atTop atTop := by
    simpa only [sub_eq_add_neg, div_eq_mul_inv, id_eq] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).atTop_mul_const (inv_pos.2 hc)
  refine tendsto_const_nhds.squeeze' ((tail_majorant_tendsto B).comp hRT)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hV] with n hn
  refine (measure_mono ?_).trans (tail_one hn.1 (div_pos (sub_pos.2 hR) hc) hn.2)
  intro ω hω
  change R < N n ω at hω
  rw [show N n ω = 1 + c * (V n ω).toReal by simp only [N, ite_eq_left hn.1]] at hω
  have hh : (R - 1) / c < (V n ω).toReal := (div_lt_iff₀ hc).2 (by linarith)
  change ENNReal.ofReal ((R - 1) / c) < V n ω
  by_cases hf : V n ω = ∞
  · rw [hf]
    exact ENNReal.ofReal_lt_top
  · exact (ENNReal.ofReal_lt_ofReal_iff ((div_pos (sub_pos.2 hR) hc).trans hh)).2 hh |>.trans_eq
      (ENNReal.ofReal_toReal hf)

private theorem choose_modulus_scale {q C Q ε e k : ℝ} (hq : 0 < q)
    (hC : 0 < C) (hQ : 1 ≤ Q) (hε : 0 < ε) (he : 0 < e) (hk : 0 < k) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε / 2 ∧ C * Q ^ 2 * τ ^ q / e ≤ k / 8 := by
  let g := k / 8 * e / (C * Q ^ 2)
  have hg : 0 < g := by dsimp [g]; positivity
  let τ := min (ε / 2) (g ^ q⁻¹)
  have hτ : 0 < τ := lt_min (half_pos hε) (Real.rpow_pos_of_pos hg _)
  have hp : τ ^ q ≤ g := by
    refine (Real.rpow_le_rpow hτ.le (min_le_right _ _) hq.le).trans_eq ?_
    rw [← Real.rpow_mul hg.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  refine ⟨τ, hτ, min_le_left _ _, ?_⟩
  apply (div_le_iff₀ he).2
  calc
    _ ≤ C * Q ^ 2 * g := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by dsimp [g]; field_simp [hC.ne', (zero_lt_one.trans_le hQ).ne']

/-- The cut clause, including a jointly valid confinement radius on the endpoint box. -/
public theorem cut_limit (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S)
    {M s u t : ℝ} (hM : 1 ≤ M) (hs : s < u) (ht : u < t) :
    ∃ N : (n : ℕ) → (S n).Ω → ℝ,
      IsBoundedInProbability (fun n => (S n).P) N ∧
      (∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, 0 ≤ N n ω ∧
        ∀ x y : Plane, ‖x‖ < M → ‖y‖ < M →
          IsAttainedMax (fun z => (S n).landscape η s u x z ω + (S n).landscape η u t z y ω)
            (cutMaximum (S n) η s u t x y ω) ∧
          ∀ z, (S n).landscape η s u x z ω + (S n).landscape η u t z y ω =
            cutMaximum (S n) η s u t x y ω → ‖z‖ < M + N n ω) ∧
      ErrorsTendToZero (fun n => (S n).P) (fun n => cutError (S n) η M s u t) := by
  classical
  let D := max 1 (t - s)
  let ε := min (min 1 (min (u - s) (t - u))) (1 / D)
  let α := δ / (2 + 2 * cStar)
  let β := 3 * δ / 4
  let q := δ / 4
  have hts : 0 < t - s := sub_pos.2 (hs.trans ht)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD := zero_lt_one.trans_le hD1
  have hε : 0 < ε := lt_min (lt_min one_pos (lt_min (sub_pos.2 hs) (sub_pos.2 ht))) (one_div_pos.2 hD)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεs : ε ≤ u - s := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεt : ε ≤ t - u := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεD : D ≤ 1 / ε := by
    apply (le_div_iff₀ hε).2
    simpa only [mul_comm] using (le_div_iff₀ hD).1 (show ε ≤ 1 / D from min_le_right _ _)
  have hα : α ≤ 1 := by
    have hc : 0 ≤ cStar := hg.1.le.trans hg.2.1
    exact (div_le_iff₀ (by positivity)).2 (by linarith [hg.2.1])
  have hβ : 0 ≤ β := by dsimp [β]; linarith [hg.1]
  have hβ' : β ≤ 1 := by dsimp [β]; linarith [hg.2.1, hg.2.2.1]
  have hq : 0 < q := by dsimp [q]; linarith [hg.1]
  let I : Finset (ℝ × ℝ) := {(s, u), (u, t)}
  have hI₁ : (s, u) ∈ I := Finset.mem_insert_self _ _
  have hI₂ : (u, t) ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hIs : u - s ≤ D := by linarith [le_max_right 1 (t - s)]
  have hIt : t - u ≤ D := by linarith [le_max_right 1 (t - s)]
  have hI (w : ℝ × ℝ) (hw : w ∈ I) : 0 < w.2 - w.1 ∧ w.2 - w.1 ≤ 1 / ε := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨sub_pos.2 hs, hIs.trans hεD⟩
    · rw [Finset.mem_singleton.1 hw]
      exact ⟨sub_pos.2 ht, hIt.trans hεD⟩
  obtain ⟨C, hC, henv⟩ := envelope_bound hbox hCw hg (p := 1) le_rfl hε hε1
  let B := 1 + I.card * C
  let V := fun n => gainEnvelope (S n) η α β I
  have hV : ∀ᶠ n in atTop, Measurable (V n) ∧ eLpNorm (V n) 1 (S n).P ≤ ENNReal.ofReal B := by
    simpa only [ENNReal.ofReal_one] using henv S hS I hI
  have hfinite : ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, V n ω ≠ ∞ :=
    hV.mono fun _ hn => ae_finite_enorm one_ne_zero ENNReal.one_ne_top (hn.2.trans_lt ENNReal.ofReal_lt_top)
  have hlong (n : ℕ) (ω : (S n).Ω) (hf : V n ω ≠ ∞) :
      weightedGain α (fun x z => (S n).gain η s u x z ω) ≤ ENNReal.ofReal (D * (V n ω).toReal) ∧
      weightedGain α (fun z y => (S n).gain η u t z y ω) ≤ ENNReal.ofReal (D * (V n ω).toReal) := by
    have hh (a b : ℝ) (hab : (a, b) ∈ I) (ha : a < b) (hb : b - a ≤ D) :=
      (gain_le_real_envelope (S n) η hab ha ω hf).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (duration_weight hβ hβ' (sub_pos.2 ha) hD1 hb) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)))
    exact ⟨hh s u hI₁ hs hIs, hh u t hI₂ ht hIt⟩
  let c := 20 * (t - s) * M * D
  have hc : 0 < c := by dsimp [c]; positivity
  let N := fun n ω => if Measurable (V n) then 1 + c * (V n ω).toReal else 0
  refine ⟨N, radius_bounded hc hV, ?_, ?_⟩
  · filter_upwards [hV, hfinite, hS.1.eventually_ge_atTop 1, eventually_admissible S hS hs,
      eventually_admissible S hS ht] with n hn hf hT hsu hut
    filter_upwards [hf] with ω hw
    have hT' := zero_lt_one.trans_le hT
    have hN : N n ω = 1 + c * (V n ω).toReal := by simp only [N, ite_eq_left hn.1]
    refine ⟨hN ▸ zero_le_one.trans (le_add_of_nonneg_right (mul_nonneg hc.le ENNReal.toReal_nonneg)), ?_⟩
    intro x y hx hy
    obtain ⟨ha, hb, _⟩ := cut_laplace (S n) hT' hsu hut hM (mul_nonneg hD.le ENNReal.toReal_nonneg)
      hα (hlong n ω hw).1 (hlong n ω hw).2 hx hy
    refine ⟨ha, fun z hz => (hb z hz).trans_le ?_⟩
    rw [hN]
    dsimp [c]
    apply le_of_eq
    ring
  · constructor
    · filter_upwards [hfinite, hS.1.eventually_ge_atTop 1, eventually_admissible S hS hs,
        eventually_admissible S hS ht] with n hf hT hsu hut
      apply cutError_aemeasurable (S n) (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hT) hsu hut
      filter_upwards [hf] with ω hw x y
      let R := 1 + max ‖x‖ ‖y‖
      have hR : 1 ≤ R := le_add_of_nonneg_right (le_trans (norm_nonneg x) (le_max_left _ _))
      have hx : ‖x‖ < R := (le_max_left _ _).trans_lt (by dsimp [R]; linarith)
      have hy : ‖y‖ < R := (le_max_right _ _).trans_lt (by dsimp [R]; linarith)
      exact (cut_laplace (S n) (zero_lt_one.trans_le hT) hsu hut hR
        (mul_nonneg hD.le ENNReal.toReal_nonneg) hα (hlong n ω hw).1 (hlong n ω hw).2 hx hy).1
    · intro level hlevel
      obtain ⟨e, he, heL⟩ := positive_real_below hlevel
      let d := e / 4
      have hd : 0 < d := by dsimp [d]; positivity
      obtain ⟨Cmod, hCmod, hmod⟩ := modulus_bound hbox hCw hg (p := 1) le_rfl hε hε1
      refine ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.2 ?_
      intro k hk
      obtain ⟨r, hr, hrk⟩ := positive_real_below hk
      let j := r / 8
      have hj : 0 < j := by dsimp [j]; positivity
      obtain ⟨R, hR, hR'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((tail_majorant_tendsto B).eventually_lt_const (ENNReal.ofReal_pos.2 hj))).exists
      let Q := M + 1 + (1 + 20 * (t - s) * (M + 1) * (D * R))
      have hQ : M + 1 ≤ Q := le_add_of_nonneg_right (by positivity)
      have hQ1 : 1 ≤ Q := le_trans (by linarith) hQ
      obtain ⟨τ, hτ, hτε, hτb⟩ := choose_modulus_scale hq hCmod hQ1 hε hd hr
      have hdP : ENNReal.ofReal (Cmod * Q ^ 2 * τ ^ q) / ENNReal.ofReal d ≤ ENNReal.ofReal j :=
        (ENNReal.ofReal_div_of_pos hd).symm.le.trans (ENNReal.ofReal_le_ofReal hτb)
      have ht₁ := hmod S hS Q s u s u τ hQ1 hεs (hIs.trans hεD) (by simpa using hτ.le) hτε
      have ht₂ := hmod S hS Q u t u t τ hQ1 hεt (hIt.trans hεD) (by simpa using hτ.le) hτε
      have ht₃ := hmod S hS Q s t s t τ hQ1 (by linarith) ((le_max_right _ _).trans hεD)
        (by simpa using hτ.le) hτε
      filter_upwards [hV, ht₁, ht₂, ht₃, hS.1.eventually_ge_atTop 1,
        eventually_inv_small hS (by norm_num : (0 : ℝ) < 1 / 8),
        eventually_inv_small hS (show 0 < τ / 8 by positivity),
        eventually_admissible S hS hs, eventually_admissible S hS ht,
        grid_cut_good hg hS (show 1 ≤ M + 1 by linarith) hs ht hd (mul_pos hD hR).le hα,
        (badCutGrid_tendsto hCw hg hS (show 1 ≤ M + 1 by linarith) hs ht (half_pos hd)).eventually_lt_const
          (ENNReal.ofReal_pos.2 hj)] with n hn h₁ h₂ h₃ hT hmesh hmesh' hsu hut hgrid hprob
      let W := S n
      let E := {ω | ENNReal.ofReal R < V n ω}
      let A := badCutGrid W η (M + 1) s u t (d / 2)
      let m (a b : ℝ) (ω : W.Ω) := kernelModulus Q τ (fun x y => W.landscape η a b x y ω)
        (fun x y => W.landscape η a b x y ω)
      let T₁ := {ω | ENNReal.ofReal d < m s u ω}
      let T₂ := {ω | ENNReal.ofReal d < m u t ω}
      let T₃ := {ω | ENNReal.ofReal d < m s t ω}
      have hE := (tail_one hn.1 hR hn.2).trans hR'.le
      have hme (a b : ℝ) (h : W.T * a + 2 ≤ W.T * b)
          (hb : eLpNorm (m a b) 1 W.P ≤ ENNReal.ofReal (Cmod * Q ^ 2 * τ ^ q)) :
          W.P {ω | ENNReal.ofReal d < m a b ω} ≤ ENNReal.ofReal j :=
        (tail_one (measurable_modulus (η := η) W (zero_lt_one.trans_le hQ1) hτ.le h h) hd hb).trans hdP
      have hm₁ := hme s u hsu (by simpa only [ENNReal.ofReal_one] using h₁.2)
      have hm₂ := hme u t hut (by simpa only [ENNReal.ofReal_one] using h₂.2)
      have hm₃ := hme s t (by linarith) (by simpa only [ENNReal.ofReal_one] using h₃.2)
      have hcover : {ω | level < cutError W η M s u t ω} ⊆ E ∪ A ∪ T₁ ∪ T₂ ∪ T₃ := by
        intro ω hω
        by_contra! hbad
        have hbad₁ : ω ∉ E := fun h => hbad (Or.inl (Or.inl (Or.inl (Or.inl h))))
        have hbad₂ : ω ∉ A := fun h => hbad (Or.inl (Or.inl (Or.inl (Or.inr h))))
        have hbad₃ : ω ∉ T₁ := fun h => hbad (Or.inl (Or.inl (Or.inr h)))
        have hbad₄ : ω ∉ T₂ := fun h => hbad (Or.inl (Or.inr h))
        have hbad₅ : ω ∉ T₃ := fun h => hbad (Or.inr h)
        have hV' : V n ω ≤ ENNReal.ofReal R := le_of_not_gt hbad₁
        have hf : V n ω ≠ ∞ := (hV'.trans_lt ENNReal.ofReal_lt_top).ne
        have hR'' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV').trans_eq (ENNReal.toReal_ofReal hR.le)
        have hL := hlong n ω hf
        have hLR := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR'' hD.le)
        have hb₁ := hL.1.trans hLR
        have hb₂ := hL.2.trans hLR
        have hconf (x y : Plane) (hx : ‖x‖ < M + 1) (hy : ‖y‖ < M + 1) :=
          cut_laplace W (zero_lt_one.trans_le hT) hsu hut (show 1 ≤ M + 1 by linarith)
            (mul_pos hD hR).le hα hb₁ hb₂ hx hy
        have hgood (x y : Plane) (hx : ‖x‖ < M + 1) (hy : ‖y‖ < M + 1)
            (hxy : OnGrid W.T (M + 1) x y) :
            |W.landscape η s t x y ω - cutMaximum W η s u t x y ω| ≤ d := by
          obtain ⟨i, hi, heq⟩ := hxy
          have hh := hgrid ω hbad₂ hb₁ hb₂ i hi
          dsimp only at hh
          rw [heq] at hh
          simpa only [cutMaximum] using hh hx hy
        have hm₀ : 8 * W.T⁻¹ ≤ 1 := by linarith only [hmesh]
        have hm₀' : 8 * W.T⁻¹ ≤ τ := by linarith only [hmesh']
        have hgm (a b : ℝ) (h : (a, b) = (s, u) ∨ (a, b) = (u, t) ∨ (a, b) = (s, t)) :
            m a b ω ≤ ENNReal.ofReal d := by
          rcases h with h | h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact le_of_not_gt hbad₃
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact le_of_not_gt hbad₄
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact le_of_not_gt hbad₅
        have hgood' := error_from_grid (η := η) W (M := M) (Q := Q) (s := s) (u := u) (t := t)
          (ω := ω) hT hm₀ hm₀' hQ hd.le
          (fun x y hx hy => ⟨(hconf x y hx hy).1, (hconf x y hx hy).2.1⟩) hgood hgm
        have hh : 4 * d = e := by dsimp [d]; ring
        rw [hh] at hgood'
        exact (not_lt_of_ge (hgood'.trans heL)) hω
      calc
        _ ≤ ((((W.P E + W.P A) + W.P T₁) + W.P T₂) + W.P T₃) :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl))
        _ ≤ (((ENNReal.ofReal j + ENNReal.ofReal j) + ENNReal.ofReal j) + ENNReal.ofReal j) + ENNReal.ofReal j :=
          add_le_add (add_le_add (add_le_add (add_le_add hE hprob.le) hm₁) hm₂) hm₃
        _ ≤ k := by
          rw [← ENNReal.ofReal_add hj.le hj.le, ← ENNReal.ofReal_add (by positivity) hj.le,
            ← ENNReal.ofReal_add (by positivity) hj.le, ← ENNReal.ofReal_add (by positivity) hj.le]
          exact (ENNReal.ofReal_le_ofReal (by dsimp [j]; linarith)).trans hrk

end KPZ.KernelEstimates
