module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Proofs.Compact.Force.Prediction
public import SigmaModel.Proofs.Compact.Force.Geometry
import SigmaModel.Proofs.Stiff.FrameFieldDifference.OrderZero
import SigmaModel.Proofs.Stiff.FrameFieldDifference.Jets
import SigmaModel.Proofs.Stiff.FrameFieldDifference.Difference

/-!
# The predictions, the matched frames and their derivatives at two fields
Target `FrameFieldDifference.Stmt`, P2:L2684–2688. The rate is `a/16`. Order zero: a changed spin
differs by at most `4τ` times the length of a path back to agreement, summed by the prediction
tail. The derivatives: the sizes by rescaled parameters, the differences by the same rescaling and
the composition on a ball. When the changed set reaches the block of the site, the sizes suffice.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.FrameFieldDifference

variable {g : Grid} {d : ℕ}

/-- Near a unit field with a nondegenerate prediction, the normalized extension of the prediction
is the smoothed prediction. -/
private theorem pred_eventually (D : ConditionalData g d) (V : Config g.Y (d+1)) (x : g.X)
    (h : 1 / 2 ≤ ‖∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))‖) :
    normalizedExtension (fun V' => D.pred V' x) =ᶠ[nhds fun Y => (V Y : Amb (d+1))]
      softPred (g.P D.φ D.incoming.K x) := by
  set p := g.P D.φ D.incoming.K x with hp
  set w : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw
  have hunit (Y : g.Y) : ‖w Y‖ = 1 := by simp [hw]
  have h1 : ∀ᶠ w' in nhds w, ∀ Y, 1 / 4 < ‖w' Y‖ := by
    refine Filter.eventually_all.2 fun Y => ?_
    have hc : ContinuousAt (fun w' : g.Y → Amb (d+1) => ‖w' Y‖) w :=
      (continuous_apply Y).norm.continuousAt
    have h0 : 1 / 4 < ‖w Y‖ := by rw [hunit]; norm_num
    exact hc.eventually (lt_mem_nhds h0)
  have h2 : ∀ᶠ w' in nhds w, 1 / 4 < ‖softSum p w'‖ := by
    have hc : ContinuousAt (fun w' => ‖softSum (n := d+1) p w'‖) w :=
      ((softSum_contDiff (k := 0) p).continuous).norm.continuousAt
    have h0 : 1 / 4 < ‖softSum p w‖ := by
      rw [softSum_unit p hunit]
      exact lt_of_lt_of_le (by norm_num) h
    exact hc.eventually (lt_mem_nhds h0)
  filter_upwards [h1, h2] with w' h1 h2
  have h0 (Y : g.Y) : w' Y ≠ 0 :=
    norm_pos_iff.1 (lt_trans (by norm_num) (h1 Y))
  have hs : softSum p w' = ∑ Y, p Y • hat (w' Y) := by
    rw [softSum_eq]
    exact Finset.sum_congr rfl fun Y _ => by rw [softHat_eq (h1 Y).le]
  rw [softPred_eq, softHat_eq h2.le, hs, normalizedExtension, dite_eq_left h0]
  rfl

/-- The derivative of the prediction in terms of the smoothed prediction. -/
private theorem jet_pred (D : ConditionalData g d) (V : Config g.Y (d+1)) (x : g.X)
    (h : 1 / 2 ≤ ‖∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))‖) {m : ℕ}
    (I : Fin m → g.Y) (v : Fin m → Amb (d+1)) :
    jet (fun V' => D.pred V' x) V I v =
      iteratedFDeriv ℝ m (softPred (g.P D.φ D.incoming.K x))
        (fun Y => (V Y : Amb (d+1))) (fun j => Pi.single (I j) (v j)) := by
  unfold jet
  rw [((pred_eventually D V x h).iteratedFDeriv ℝ m).eq_of_nhds]

/-- The derivative of the local frame in terms of the smoothed transport. -/
private theorem jet_frame (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) (u : Amb d) (hT : ‖D.pred V x‖ = 1)
    (h : 1 / 2 ≤ ‖∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))‖) {m : ℕ}
    (I : Fin m → g.Y) (v : Fin m → Amb (d+1)) :
    jet (fun V' => D.localFrame V E V' x u) V I v =
      iteratedFDeriv ℝ m (fun w' => softTransport
          (D.pred V x, E x u, softPred (g.P D.φ D.incoming.K x) w'))
        (fun Y => (V Y : Amb (d+1))) (fun j => Pi.single (I j) (v j)) := by
  set p := g.P D.φ D.incoming.K x with hp
  set w : g.Y → Amb (d+1) := fun Y => (V Y : Amb (d+1)) with hw
  have hunit (Y : g.Y) : ‖w Y‖ = 1 := by simp [hw]
  have hbase : softPred p w = D.pred V x := by
    rw [softPred_eq, softSum_unit p hunit, softHat_eq (le_trans (by norm_num) h)]
    rfl
  have hin : ∀ᶠ w' in nhds w, 0 < inner ℝ (D.pred V x) (softPred p w') := by
    have hc : ContinuousAt (fun w' => inner ℝ (D.pred V x) (softPred (n := d+1) p w')) w :=
      (continuous_const.inner (softPred_contDiff (k := 0) p).continuous).continuousAt
    have h0 : 0 < inner ℝ (D.pred V x) (softPred p w) := by
      rw [hbase, real_inner_self_eq_norm_sq, hT]
      norm_num
    exact hc.eventually (lt_mem_nhds h0)
  have hext : normalizedExtension (fun V' => D.localFrame V E V' x u) =ᶠ[nhds w]
      fun w' => softTransport (D.pred V x, E x u, softPred p w') := by
    have hpred := pred_eventually D V x h
    have h0 : ∀ᶠ w' in nhds w, ∀ Y, w' Y ≠ 0 := by
      refine Filter.eventually_all.2 fun Y => ?_
      exact (continuous_apply Y).continuousAt.eventually_ne
        (norm_pos_iff.1 (by rw [hunit]; norm_num))
    filter_upwards [hin, hpred, h0] with w' hin hpred h0
    rw [softTransport_eq hin.le, ← hpred]
    simp only [normalizedExtension, dite_eq_left h0]
    rfl
  unfold jet
  rw [(hext.iteratedFDeriv ℝ m).eq_of_nhds]

private theorem changedDist_nonneg (V V' : Config g.Y (d+1)) (Y : g.Y) :
    0 ≤ changedDist V V' Y :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

private theorem changedDist_le (V V' : Config g.Y (d+1)) (Y Z : g.Y) (h : V Z ≠ V' Z) :
    changedDist V V' Y ≤ siteDist Y Z := by
  refine ciInf_le (f := fun Z : {Z // V Z ≠ V' Z} => (siteDist Y Z.1 : ℝ)) ⟨0, ?_⟩ ⟨Z, h⟩
  rintro _ ⟨_, rfl⟩
  exact Nat.cast_nonneg _

/-- The order zero facts at one field. -/
private theorem field_facts (D : ConditionalData g d) {a B M τ : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) (x : g.X)
    (hp : ∀ Y, |g.P D.φ D.incoming.K x Y| ≤ B * Real.exp (-a * siteDist (g.index x) Y))
    (hM : ∑ Y, (siteDist (g.index x) Y : ℝ) * Real.exp (-a * siteDist (g.index x) Y) ≤ M)
    (hsmall : 2 * τ * B * M ≤ 1 / 2) (V : Config g.Y (d+1)) (hV : V ∈ chart (2 * τ)) :
    (∀ Y, ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤ siteDist (g.index x) Y * (2 * τ)) ∧
      1 / 2 ≤ ‖∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))‖ ∧
      ‖∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))‖ ≤ 2 := by
  have hpath (Y : g.Y) :
      ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤ siteDist (g.index x) Y * (2 * τ) := by
    rw [mul_comm]
    exact CompactForce.chord_dist (fun e => (hV e).le) (g.index x) Y
  have h := norm_sum_sub_anchor_le hB hτ (hrow x) hp (fun Y => (V Y : Amb (d+1)))
    (g.index x) hpath hM
  have h1 : ‖(V (g.index x) : Amb (d+1))‖ = 1 := by simp
  have h2 := h.trans hsmall
  have h3 := abs_le.1 ((abs_norm_sub_norm_le
    (∑ Y, g.P D.φ D.incoming.K x Y • (V Y : Amb (d+1))) (V (g.index x) : Amb (d+1))).trans h2)
  rw [h1] at h3
  exact ⟨hpath, by linarith [h3.1], by linarith [h3.2]⟩

/-- P2:L2684–2688. -/
theorem proof : FrameFieldDifference.Stmt := by
  intro d _ c B a _ hB ha
  refine ⟨a / 16, by positivity, 10, le_rfl, fun L _ => ?_⟩
  obtain ⟨M, hM, hmom⟩ := CompactForce.radial_moment (a / 4) (by positivity) 1
  have hsize (m : Fin 9) := jet_size (d+1) m (Nat.le_of_lt_succ m.isLt) (M := M) ha.le hB.le
  choose Cs hCs hs using hsize
  have hdiff (m : Fin 9) := jet_difference (d+1) m (Nat.le_of_lt_succ m.isLt) (M := M)
    (K := 2) ha.le hB.le hM.le zero_le_two
  choose Cd hCd hd using hdiff
  have hCs0 : 0 ≤ ∑ m, Cs m := Finset.sum_nonneg fun m _ => (hCs m).le
  have hCd0 : 0 ≤ ∑ m, Cd m := Finset.sum_nonneg fun m _ => (hCd m).le
  have hBM : 0 ≤ B * M := by positivity
  set C := 2 * (∑ m, Cs m) + (∑ m, Cd m) + 32 * B * M + 1 with hC
  set τ₀ := min (1 / 2) (1 / (16 * B * M + 1)) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨C, τ₀, by linarith, hτ₀0, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro g _ _ D _ hτ hτle hprec V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hmatch x r
  obtain ⟨_, _, _, _, hrow, hpred⟩ := hprec
  set τ := D.tests.τ with hτdef
  set i := g.index x with hi
  set p := g.P D.φ D.incoming.K x with hpdef
  have hsmall : 16 * τ * B * M ≤ 1 := by
    have h := hτle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hp (Y : g.Y) : |p Y| ≤ B * Real.exp (-a * siteDist i Y) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg g.L) (abs_nonneg _))).trans
      (hpred x Y 0)
  have hmom' : ∑ Y, (1 + (siteDist i Y : ℝ)) * Real.exp (-(a / 4) * siteDist i Y) ≤ M := by
    simpa only [pow_one] using hmom g.coarse i
  have hmono (s : ℝ) (hs : a / 4 ≤ s) (Y : g.Y) :
      Real.exp (-s * siteDist i Y) ≤ Real.exp (-(a / 4) * siteDist i Y) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (siteDist i Y))
    linarith
  have hsum0 : ∑ Y, Real.exp (-(a / 4) * siteDist i Y) ≤ M := by
    refine (Finset.sum_le_sum fun Y _ => ?_).trans hmom'
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hsum1 (s : ℝ) (hs : a / 4 ≤ s) :
      ∑ Y, (siteDist i Y : ℝ) * Real.exp (-s * siteDist i Y) ≤ M := by
    refine (Finset.sum_le_sum fun Y _ => ?_).trans hmom'
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hmono s hs Y) (Real.exp_nonneg _)
      (by positivity)
  have hfield := field_facts D (a := a) (M := M) hB.le hτ.le hrow x hp
    (hsum1 a (by linarith)) (by linarith)
  obtain ⟨hpath₀, hlow₀, hup₀⟩ := hfield V₀ hV₀
  obtain ⟨hpath₁, hlow₁, hup₁⟩ := hfield V₁ hV₁
  have hr0 : 0 ≤ r := changedDist_nonneg V₀ V₁ i
  have hrY (Y : g.Y) (h : (V₀ Y : Amb (d+1)) ≠ V₁ Y) : r ≤ siteDist i Y :=
    changedDist_le V₀ V₁ i Y fun e => h (by rw [e])
  have hT₀ : ‖D.pred V₀ x‖ = 1 := (hE₀ x).1
  have hT₁ : ‖D.pred V₁ x‖ = 1 := (hE₁ x).1
  have hnorm (E : Frame d g.X) (V : Config g.Y (d+1)) (hE : Stiff.IsFrame (D.pred V) E)
      (u : Amb d) : ‖E x u‖ = ‖u‖ := by
    obtain ⟨e, he⟩ := (hE x).2.1
    rw [he]
    exact e.norm_map u
  -- order zero at a positive distance
  have hzero (hr : 0 < r) :
      ‖D.pred V₁ x - D.pred V₀ x‖ ≤ 16 * τ * B * M * Real.exp (-(a / 2) * r) ∧
        ∀ u : Amb d, ‖E₁ x u - E₀ x u‖ ≤
          32 * τ * B * M * Real.exp (-(a / 2) * r) * ‖u‖ := by
    have hanchor : (V₀ i : Amb (d+1)) = V₁ i := by
      by_contra h
      have := hrY i h
      have h0 : siteDist i i = 0 := by simp [siteDist]
      rw [h0, Nat.cast_zero] at this
      linarith
    have hsumdiff := norm_sum_sub_sum_le ha.le hB.le hτ.le hp
      (fun Y => (V₀ Y : Amb (d+1))) (fun Y => (V₁ Y : Amb (d+1))) i hanchor hpath₀ hpath₁
      hrY (hsum1 (a / 2) (by linarith))
    have hne : (∑ Y, p Y • (V₁ Y : Amb (d+1))) ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hlow₁)
    have hT : ‖D.pred V₁ x - D.pred V₀ x‖ ≤ 16 * τ * B * M * Real.exp (-(a / 2) * r) :=
      (norm_hat_sub_hat_le hne hlow₀).trans
        ((mul_le_mul_of_nonneg_left hsumdiff (by norm_num)).trans_eq (by ring))
    refine ⟨hT, fun u => ?_⟩
    have hle : ‖D.pred V₁ x - D.pred V₀ x‖ ≤ 1 := by
      refine hT.trans ((mul_le_of_le_one_right (by positivity) ?_).trans hsmall)
      rw [Real.exp_le_one_iff]
      have := mul_nonneg ha.le hr0
      linarith
    have hin : 0 ≤ inner ℝ (D.pred V₀ x) (D.pred V₁ x) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [norm_sub_sq_real, hT₀, hT₁, real_inner_comm] at h
      linarith
    have htr := norm_transport_sub_le (v := E₀ x u) hT₀ hT₁ ((hE₀ x).2.2 u) hin
    rw [← hmatch x (lt_of_lt_of_le (by norm_num) hin) u, hnorm E₀ V₀ hE₀ u] at htr
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hT zero_le_two).trans_eq (by ring)
  have hdecay : Real.exp (-(a / 2) * r) ≤ Real.exp (-(a / 16) * r) := by
    rw [Real.exp_le_exp]
    have := mul_nonneg ha.le hr0
    linarith
  have hBMτ : 0 ≤ τ * (B * M) := mul_nonneg hτ.le hBM
  have hC32 : 32 * τ * B * M ≤ C * τ := by
    have h : 32 * B * M ≤ C := by linarith
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h hτ.le)
  constructor
  · intro hr
    obtain ⟨h1, h2⟩ := hzero hr
    constructor
    · refine h1.trans (mul_le_mul ?_ hdecay (Real.exp_nonneg _) ?_)
      · exact le_trans (by linarith) hC32
      · exact mul_nonneg (by linarith) hτ.le
    · intro u
      refine (h2 u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul hC32 hdecay (Real.exp_nonneg _) (mul_nonneg (by linarith) hτ.le)
  · intro m hm1 hm8 I v hv near
    set k : Fin 9 := ⟨m, Nat.lt_succ_of_le hm8⟩ with hk
    have hCsk : Cs k ≤ ∑ m, Cs m :=
      Finset.single_le_sum (fun m _ => (hCs m).le) (Finset.mem_univ k)
    have hCdk : Cd k ≤ ∑ m, Cd m :=
      Finset.single_le_sum (fun m _ => (hCd m).le) (Finset.mem_univ k)
    have hCsC : Cs k ≤ C := by linarith
    have h2CsC : Cs k + Cs k ≤ C := by linarith
    have hCdC : Cd k ≤ C := by linarith
    have hsz (V : Config g.Y (d+1)) (hup : ‖∑ Y, p Y • (V Y : Amb (d+1))‖ ≤ 2)
        (T w : Amb (d+1)) (hT : ‖T‖ ≤ 1) (hw : ‖w‖ ≤ 1) :=
      hs k g.Y p (fun Y => siteDist i Y) hp hsum0 (fun Y => (V Y : Amb (d+1)))
        (fun Y => by simp) hup T w hT hw I v hv
    have hdf (hr : 0 < r) (T₀ T₁ w₀ w₁ : Amb (d+1)) (hT₀' : ‖T₀‖ ≤ 1) (hT₁' : ‖T₁‖ ≤ 1)
        (hw₀ : ‖w₀‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
        (hT : ‖T₁ - T₀‖ ≤ 2 * Real.exp (-(a / 4) * r))
        (hw : ‖w₁ - w₀‖ ≤ 2 * Real.exp (-(a / 4) * r)) :=
      hd k g.Y p (fun Y => siteDist i Y) hp hsum0 (fun Y => (V₀ Y : Amb (d+1)))
        (fun Y => (V₁ Y : Amb (d+1))) (fun Y => by simp) (fun Y => by simp) hup₀ hup₁ r hr0
        hrY T₀ T₁ w₀ w₁ hT₀' hT₁' hw₀ hw₁ hT hw I v hv
    -- the two sizes give the difference when the fields differ at the block of the site
    have htriv {X Y : Amb (d+1)} (hr : ¬ 0 < r)
        (hX : ‖X‖ ≤ Cs k * Real.exp (-(a / 16) * near))
        (hY : ‖Y‖ ≤ Cs k * Real.exp (-(a / 16) * near)) :
        ‖X - Y‖ ≤ C * Real.exp (-(a / 16) * (r + near)) := by
      rw [le_antisymm (not_lt.1 hr) hr0, zero_add]
      refine (norm_sub_le _ _).trans ((add_le_add hX hY).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h2CsC (Real.exp_nonneg _)
    have hle2 : Real.exp (-(a / 2) * r) ≤ Real.exp (-(a / 4) * r) := by
      rw [Real.exp_le_exp]
      have := mul_nonneg ha.le hr0
      linarith
    have h0 : ‖(0 : Amb (d+1))‖ ≤ 1 := by simp
    have hpsize (V : Config g.Y (d+1))
        (hlow : 1 / 2 ≤ ‖∑ Y, p Y • (V Y : Amb (d+1))‖)
        (hup : ‖∑ Y, p Y • (V Y : Amb (d+1))‖ ≤ 2) :
        ‖jet (fun V' => D.pred V' x) V I v‖ ≤ Cs k * Real.exp (-(a / 16) * near) := by
      rw [jet_pred D V x hlow]
      exact (hsz V hup 0 0 h0 h0).1
    constructor
    · constructor
      · exact (hpsize V₁ hlow₁ hup₁).trans
          (mul_le_mul_of_nonneg_right hCsC (Real.exp_nonneg _))
      by_cases hr : 0 < r
      · have hT : ‖D.pred V₁ x - D.pred V₀ x‖ ≤ 2 * Real.exp (-(a / 4) * r) :=
          (hzero hr).1.trans (mul_le_mul (hsmall.trans one_le_two) hle2 (Real.exp_nonneg _)
            zero_le_two)
        rw [jet_pred D V₁ x hlow₁, jet_pred D V₀ x hlow₀]
        refine (hdf hr (D.pred V₀ x) (D.pred V₁ x) 0 0 hT₀.le hT₁.le h0 h0 hT ?_).1.trans
          (mul_le_mul_of_nonneg_right hCdC (Real.exp_nonneg _))
        rw [sub_self, norm_zero]
        positivity
      · exact htriv hr (hpsize V₁ hlow₁ hup₁) (hpsize V₀ hlow₀ hup₀)
    · intro u hu
      have hfsize (V : Config g.Y (d+1)) (E : Frame d g.X)
          (hE : Stiff.IsFrame (D.pred V) E)
          (hlow : 1 / 2 ≤ ‖∑ Y, p Y • (V Y : Amb (d+1))‖)
          (hup : ‖∑ Y, p Y • (V Y : Amb (d+1))‖ ≤ 2) :
          ‖jet (fun V' => D.localFrame V E V' x u) V I v‖ ≤
            Cs k * Real.exp (-(a / 16) * near) := by
        rw [jet_frame D V E x u (hE x).1 hlow]
        exact (hsz V hup (D.pred V x) (E x u) (hE x).1.le ((hnorm E V hE u).trans_le hu)).2
      constructor
      · exact (hfsize V₁ E₁ hE₁ hlow₁ hup₁).trans
          (mul_le_mul_of_nonneg_right hCsC (Real.exp_nonneg _))
      by_cases hr : 0 < r
      · have hT : ‖D.pred V₁ x - D.pred V₀ x‖ ≤ 2 * Real.exp (-(a / 4) * r) :=
          (hzero hr).1.trans (mul_le_mul (hsmall.trans one_le_two) hle2 (Real.exp_nonneg _)
            zero_le_two)
        have hw : ‖E₁ x u - E₀ x u‖ ≤ 2 * Real.exp (-(a / 4) * r) := by
          refine ((hzero hr).2 u).trans ?_
          refine (mul_le_of_le_one_right (mul_nonneg ?_ (Real.exp_nonneg _)) hu).trans
            (mul_le_mul (by linarith) hle2 (Real.exp_nonneg _) zero_le_two)
          linarith
        rw [jet_frame D V₁ E₁ x u hT₁ hlow₁, jet_frame D V₀ E₀ x u hT₀ hlow₀]
        exact (hdf hr (D.pred V₀ x) (D.pred V₁ x) (E₀ x u) (E₁ x u) hT₀.le hT₁.le
          ((hnorm E₀ V₀ hE₀ u).trans_le hu) ((hnorm E₁ V₁ hE₁ u).trans_le hu) hT hw).2.trans
          (mul_le_mul_of_nonneg_right hCdC (Real.exp_nonneg _))
      · exact htriv hr (hfsize V₁ E₁ hE₁ hlow₁ hup₁) (hfsize V₀ E₀ hE₀ hlow₀ hup₀)

end SigmaModel.FrameFieldDifference
