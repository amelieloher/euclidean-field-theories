module

public import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame
public import SigmaModel.Proofs.Stiff.RegularSize.PredictionDifference
public import SigmaModel.Proofs.Stiff.RegularSize.RotationField
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-! # The conditional read in the highest derivative of RegularSizeEstimate
(P2:L2659–2663). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

private theorem conditional_prediction_differentiable {g : Grid} {d : ℕ}
    (D : ConditionalData g d) (V : Config g.Y (d+1)) (x : g.X)
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    DifferentiableAt ℝ (normalizedExtension (fun V' => D.pred V' x))
      (fun Y => (V Y : Amb (d+1))) := by
  let p : g.Y → Amb (d+1) := fun Y => V Y
  let S (u : g.Y → Amb (d+1)) := ∑ Y, g.P D.φ D.incoming.K x Y • hat (u Y)
  have hn (Y : g.Y) : p Y ≠ 0 := norm_ne_zero_iff.mp (by simp [p])
  have hnear : ∀ᶠ u in nhds p, ∀ Y, u Y ≠ 0 := by
    rw [Filter.eventually_all]
    intro Y
    exact (continuous_apply Y).continuousAt.eventually_ne (hn Y)
  have he : normalizedExtension (fun V' => D.pred V' x) =ᶠ[nhds p] (hat ∘ S) := by
    filter_upwards [hnear] with u hu
    rw [normalizedExtension, dite_eq_left hu]
    rfl
  have hS : S p = g.predict D.φ D.incoming.K V x := by simp [S, p, Grid.predict, hat]
  have hdS : DifferentiableAt ℝ S p := by
    apply DifferentiableAt.fun_sum
    intro Y _
    let L : (g.Y → Amb (d+1)) →L[ℝ] Amb (d+1) := ContinuousLinearMap.proj Y
    exact (((CompactMinimumComparison.hat_smooth (hn Y)).differentiableAt (by simp)).comp
      p L.differentiableAt).const_smul (g.P D.φ D.incoming.K x Y)
  exact (((CompactMinimumComparison.hat_smooth (hS.symm ▸ hp)).differentiableAt (by simp)).comp
    p hdS).congr_of_eventuallyEq he

/-- The first observation jet of the read uses only the prediction jet, with
an explicit correction from height and transporting the frame. -/
theorem conditional_read_first_jet {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (z : EuclidCoords g.X d) (x : g.X) (Y : g.Y) (v : Amb (d+1))
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
    let T := D.pred V x
    let J := jet (fun V' => D.pred V' x) V ![Y] ![v]
    jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![Y] ![v] =
      Real.sqrt (1-‖u‖^2) • J - inner ℝ J (E x u) • T := by
  intro u T J
  let p : g.Y → Amb (d+1) := fun Y => V Y
  let S := normalizedExtension (fun V' => D.pred V' x)
  let R := normalizedExtension (fun V' => D.q V' (D.localFrame V E V') z x)
  let w : g.Y → Amb (d+1) := Pi.single Y v
  have hT : ‖T‖ = 1 := (hE x).1
  have ht : S p = T := CompactMinimumComparison.normalizedExtension_coe _ _
  have hs : DifferentiableAt ℝ S p := conditional_prediction_differentiable D V x hp
  have hj : fderiv ℝ S p w = J := by
    unfold J jet
    rw [iteratedFDeriv_one_apply]
    rfl
  have hn (Z : g.Y) : p Z ≠ 0 := norm_ne_zero_iff.mp (by simp [p])
  have hnear : ∀ᶠ a in nhds p, ∀ Z, a Z ≠ 0 := by
    rw [Filter.eventually_all]
    intro Z
    exact (continuous_apply Z).continuousAt.eventually_ne (hn Z)
  let G (a : g.Y → Amb (d+1)) :=
    Real.sqrt (1-‖u‖^2) • S a + transport T (S a) (E x u)
  have he : R =ᶠ[nhds p] G := by
    filter_upwards [hnear] with a ha
    dsimp only [R, G, S]
    rw [normalizedExtension, dite_eq_left ha, normalizedExtension, dite_eq_left ha]
    rfl
  have hden : 1 + inner ℝ T (S p) ≠ 0 := by
    rw [ht, real_inner_self_eq_norm_sq, hT]
    norm_num
  have hG : DifferentiableAt ℝ G p := by
    have hi : DifferentiableAt ℝ (fun a => inner ℝ (S a) (E x u)) p :=
      hs.inner ℝ (differentiableAt_const _)
    have hi' : DifferentiableAt ℝ (fun a => 1 + inner ℝ T (S a)) p :=
      (differentiableAt_const _).fun_add ((differentiableAt_const T).inner ℝ hs)
    have hsum : DifferentiableAt ℝ (fun a => T + S a) p :=
      (differentiableAt_const T).fun_add hs
    have hquot : DifferentiableAt ℝ (fun a => inner ℝ (S a) (E x u) /
        (1 + inner ℝ T (S a))) p := by
      simp only [div_eq_mul_inv]
      exact hi.fun_mul (hi'.inv hden)
    have hd := hquot.fun_smul hsum
    have ht' : DifferentiableAt ℝ (fun a => transport T (S a) (E x u)) p :=
      (differentiableAt_const (E x u)).fun_sub hd
    exact (hs.const_smul (Real.sqrt (1-‖u‖^2))).fun_add ht'
  have hpath : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id 0).smul_const w)
  have hp0 : p + (0 : ℝ) • w = p := by simp
  have hSa : HasFDerivAt S (fderiv ℝ S p) (p + (0 : ℝ) • w) := by
    rw [hp0]
    exact hs.hasFDerivAt
  have hS' : HasDerivAt (fun t : ℝ => S (p + t • w)) J 0 := by
    rw [← hj]
    exact hSa.comp_hasDerivAt 0 hpath
  have hGa : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • w) := by
    rw [hp0]
    exact hG.hasFDerivAt
  have hG' := hGa.comp_hasDerivAt 0 hpath
  have hS0 : S (p + (0 : ℝ) • w) = T := by rw [hp0, ht]
  have hG'' := hasDerivAt_spinAt_transport (z := u) hS' hS0 hT ((hE x).2.2 u)
  unfold jet
  rw [iteratedFDeriv_one_apply]
  change fderiv ℝ R p w = _
  rw [he.fderiv_eq]
  exact hG'.unique hG''

private theorem prediction_jet_tangent {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (x : g.X) (Y : g.Y) (v : Amb (d+1))
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    inner ℝ (D.pred V x) (jet (fun V' => D.pred V' x) V ![Y] ![v]) = 0 := by
  let p : g.Y → Amb (d+1) := fun Y => V Y
  let S := normalizedExtension (fun V' => D.pred V' x)
  let P (u : g.Y → Amb (d+1)) := ∑ Y, g.P D.φ D.incoming.K x Y • hat (u Y)
  have hP : DifferentiableAt ℝ P p := by
    apply DifferentiableAt.fun_sum
    intro Z _
    let L : (g.Y → Amb (d+1)) →L[ℝ] Amb (d+1) := ContinuousLinearMap.proj Z
    have hn : p Z ≠ 0 := norm_ne_zero_iff.mp (by simp [p])
    exact (((CompactMinimumComparison.hat_smooth hn).differentiableAt (by simp)).comp
      p L.differentiableAt).const_smul (g.P D.φ D.incoming.K x Z)
  have hPp : P p = g.predict D.φ D.incoming.K V x := by simp [P, p, Grid.predict, hat]
  have hPnear := hP.continuousAt.eventually_ne (hPp.symm ▸ hp)
  have hn (Z : g.Y) : p Z ≠ 0 := norm_ne_zero_iff.mp (by simp [p])
  have hnear : ∀ᶠ u in nhds p, ∀ Z, u Z ≠ 0 := by
    rw [Filter.eventually_all]
    intro Z
    exact (continuous_apply Z).continuousAt.eventually_ne (hn Z)
  have hnorm : (fun u => ‖S u‖^2) =ᶠ[nhds p] (fun _ => (1 : ℝ)) := by
    filter_upwards [hnear, hPnear] with u hu hPu
    have he : S u = hat (P u) := by
      dsimp only [S]
      rw [normalizedExtension, dite_eq_left hu]
      rfl
    rw [he, hat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPu), one_pow]
  have hs : DifferentiableAt ℝ S p := conditional_prediction_differentiable D V x hp
  have hd := hs.hasFDerivAt.norm_sq
  have hzero : (2 : ℝ) * inner ℝ (S p) (fderiv ℝ S p (Pi.single Y v)) = 0 := by
    have he := DFunLike.congr_fun (hd.fderiv.symm.trans hnorm.fderiv_eq)
      (Pi.single Y v)
    simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat] using he
  have ht : S p = D.pred V x := CompactMinimumComparison.normalizedExtension_coe _ _
  unfold jet
  rw [iteratedFDeriv_one_apply]
  change inner ℝ (D.pred V x) (fderiv ℝ S p (Pi.single Y v)) = 0
  rw [← ht]
  linarith

/-- The read jet is tangent at the read itself, so the rotation chosen at an
anchor site reproduces that site's derivative exactly. -/
theorem conditional_read_jet_tangent {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (hE : Stiff.IsFrame (D.pred V) E)
    (z : EuclidCoords g.X d) (x : g.X) (Y : g.Y) (v : Amb (d+1))
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    inner ℝ (jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![Y] ![v]) (D.q V E z x) =
      0 := by
  rw [conditional_read_first_jet D V E hE z x Y v hp]
  let T := D.pred V x
  let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
  let α := Real.sqrt (1 - ‖u‖^2)
  let J := jet (fun V' => D.pred V' x) V ![Y] ![v]
  change inner ℝ (α • J - inner ℝ J (E x u) • T) (α • T + E x u) = 0
  have ht : inner ℝ J T = 0 := by rw [real_inner_comm]; exact prediction_jet_tangent D V x Y v hp
  have he : inner ℝ T (E x u) = 0 := (hE x).2.2 u
  have hs : inner ℝ T T = 1 := by rw [real_inner_self_eq_norm_sq, (hE x).1, one_pow]
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ht, he, hs]
  ring


private theorem cut_norm_and_frame {g : Grid} {d : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (z : EuclidCoords g.X d) (x : g.X) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ ≤ 1) :
    let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
    ‖E x u‖ = ‖u‖ ∧ ‖u‖ ≤ D.tests.τ/16 ∧ ‖u‖ ≤ 1 := by
  intro u
  obtain ⟨e, he⟩ := (hE x).2.1
  have h := norm_cutCoord_le_upper D.trunc hτ (euclidSite z x)
  exact ⟨by rw [he]; exact e.norm_map u, h, by linarith⟩

/-- The cut and frame errors of the read and its first observation derivative
are bounded uniformly over all Euclidean coordinates. -/
theorem conditional_read_errors {g : Grid} {d : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (z : EuclidCoords g.X d) (x : g.X) (Y : g.Y) (v : Amb (d+1))
    (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ ≤ 1)
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) :
    let J₀ := jet (fun V' => D.pred V' x) V ![Y] ![v]
    let J := jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![Y] ![v]
    ‖D.q V E z x‖ = 1 ∧ ‖D.q V E z x - D.pred V x‖ ≤ D.tests.τ/8 ∧
      ‖J - J₀‖ ≤ (D.tests.τ/8) * ‖J₀‖ := by
  intro J₀ J
  let u := cutCoord D.trunc D.tests.τ (euclidSite z x)
  obtain ⟨he, hc, hc₁⟩ := cut_norm_and_frame D hE z x hτ hτ'
  have hT : ‖D.pred V x‖ = 1 := (hE x).1
  refine ⟨norm_spinAt_eq_one hT he ((hE x).2.2 u) hc₁, ?_, ?_⟩
  · exact (norm_spinAt_sub_prediction hT he hc₁).trans (by linarith)
  · dsimp only [J]
    rw [conditional_read_first_jet D V E hE z x Y v hp]
    exact (norm_spinAt_derivative_sub_prediction hT he hc₁).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))


/-- The first conditional read jet after subtraction of the rotation fixed at the
anchor. The two constants are uniform in the side, cut profiles and strength. -/
theorem conditional_read_rotation_difference (d : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid) (D : ConditionalData g d), g.Legal →
      (∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) →
      g.PredictionBound D.φ D.incoming.K a B →
      0 < D.tests.τ → D.tests.τ ≤ 1 → D.tests.τ ≤ (g.L : ℝ)⁻¹ →
      ∀ V : Config g.Y (d+1), (∀ e, chord V e ≤ D.tests.τ) →
      (∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) →
      ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E → ∀ z : EuclidCoords g.X d,
      ∀ x y Y (v : Amb (d+1)), ‖v‖ ≤ 1 →
        let q := D.q V E z
        let J x := jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![Y] ![v]
        ‖J x‖ ≤ C * Real.exp (-a * siteDist (g.index x) Y) ∧
        ‖J y - tangentGenerator (q x) (J x) (q y)‖ ≤
          C * ((siteDist x y : ℝ) / g.L) *
            Real.exp (a * siteDist x y / g.L - a * siteDist (g.index x) Y) := by
  obtain ⟨A, hA, hpred⟩ := normalized_prediction_jet_difference (d+1) ha hB
  let C := 2*A + A*(2 + Real.exp (2*a)) + 4*A*(A+1)
  have hC₁ : 2*A ≤ C := by
    have h₁ : 0 ≤ A*(2 + Real.exp (2*a)) := by positivity
    have h₂ : 0 ≤ 4*A*(A+1) := by positivity
    dsimp [C]; linarith
  refine ⟨C, lt_of_lt_of_le (by positivity) hC₁, ?_⟩
  intro g D hg hrow hP hτ hτ₁ hτL V hV hp E hE z x y Y v hv
  dsimp only
  let q := D.q V E z
  let J (x : g.X) := jet (fun V' => D.q V' (D.localFrame V E V') z x) V ![Y] ![v]
  let J₀ (x : g.X) := jet (fun V' => D.pred V' x) V ![Y] ![v]
  let W (x : g.X) := Real.exp (-a * siteDist (g.index x) Y)
  let L := (g.L : ℝ)
  let r := (siteDist x y : ℝ) / L
  let G := Real.exp (a*r - a*siteDist (g.index x) Y)
  have hL : 0 < L := by
    dsimp only [L]
    exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hnear (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 3/4).trans_le (hp x)))
  have reader (x : g.X) := conditional_read_errors D hE z x Y v hτ hτ₁ (hnear x)
  obtain ⟨hTd, hJ⟩ := hpred g hg D.φ D.incoming.K hrow hP hτ.le hτ₁ V hV hp
  have hJ₀ (x : g.X) : ‖J₀ x‖ ≤ A * W x := (hJ x x Y v hv).1
  have hread₁ : ‖J x‖ ≤ (2*A) * W x := by
    have h : ‖J x‖ ≤ ‖J x - J₀ x‖ + ‖J₀ x‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (J x) (J₀ x) 0
    have herr : ‖J x - J₀ x‖ ≤ (D.tests.τ/8) * ‖J₀ x‖ := (reader x).2.2
    have hsmall : (D.tests.τ/8) * ‖J₀ x‖ ≤ ‖J₀ x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hb := hJ₀ x
    linarith
  change ‖J x‖ ≤ C*W x ∧ ‖J y - tangentGenerator (q x) (J x) (q y)‖ ≤ C*r*_
  refine ⟨hread₁.trans (mul_le_mul_of_nonneg_right hC₁ (Real.exp_nonneg _)), ?_⟩
  have ht : inner ℝ (J x) (q x) = 0 :=
    conditional_read_jet_tangent D V E hE z x Y v (hnear x)
  by_cases hxy : x = y
  · subst y
    rw [tangentGenerator_apply (reader x).1 ht, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by dsimp [r]; positivity)) (Real.exp_nonneg _)
  · have hxy' : 1 ≤ siteDist x y := by
      exact Nat.one_le_iff_ne_zero.mpr
        (fun h => hxy ((Bg.PathGeometry.dist_zero_iff x y).mp h))
    have hr : D.tests.τ ≤ r := by
      refine hτL.trans ?_
      have h' : (1 : ℝ) ≤ siteDist x y := by exact_mod_cast hxy'
      simpa [r, one_div] using div_le_div_of_nonneg_right h' hL.le
    have hrn : 0 ≤ r := hτ.le.trans hr
    have hG : W x ≤ G := Real.exp_le_exp.mpr (by linarith [mul_nonneg ha.le hrn])
    have hshift : W y ≤ Real.exp (2*a)*G := by
      rw [show Real.exp (2*a) * G = Real.exp (2*a + a*r - a*siteDist (g.index x) Y) by
        dsimp only [G]
        rw [← Real.exp_add]
        congr 1
        ring]
      apply Real.exp_le_exp.mpr
      have h := fine_distance_weight_shift hg ha.le x y Y le_rfl
      dsimp only [r, L]
      convert h using 1
      ring
    have hJd : ‖J₀ y - J₀ x‖ ≤ A*r*G := (hJ x y Y v hv).2.trans_eq (by
      dsimp only [r, G, L]
      ring_nf)
    have herr (u : g.X) : ‖J u - J₀ u‖ ≤ r * (A*W u) :=
      (reader u).2.2.trans (mul_le_mul (by linarith) (hJ₀ u) (norm_nonneg _) hrn)
    have hdiff : ‖J y - J x‖ ≤ A*(2 + Real.exp (2*a))*r*G := by
      have hb := norm_sub_le_norm_sub_add_norm_sub (J y) (J₀ y) (J x)
      have hb' := norm_sub_le_norm_sub_add_norm_sub (J₀ y) (J₀ x) (J x)
      rw [norm_sub_rev (J₀ x) (J x)] at hb'
      have hx := (herr x).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hG hA.le) hrn)
      have hy := (herr y).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hshift hA.le) hrn)
      linarith
    have hqd : ‖q y - q x‖ ≤ (A+1)*r := by
      have href := hTd x y
      have href' : A * D.tests.τ / L * siteDist x y ≤ A*r := by
        rw [show A * D.tests.τ / L * siteDist x y = A*r*D.tests.τ by
          dsimp only [r]; ring]
        exact mul_le_of_le_one_right (by positivity) hτ₁
      have hy : ‖q y - D.pred V y‖ ≤ D.tests.τ/8 := (reader y).2.1
      have hx : ‖q x - D.pred V x‖ ≤ D.tests.τ/8 := (reader x).2.1
      have hb := norm_sub_le_norm_sub_add_norm_sub (q y) (D.pred V y) (q x)
      have hb' := norm_sub_le_norm_sub_add_norm_sub (D.pred V y) (D.pred V x) (q x)
      rw [norm_sub_rev (D.pred V x) (q x)] at hb'
      have ht' : ‖D.pred V y - D.pred V x‖ ≤ A*r := href.trans href'
      linarith
    refine (tangent_velocity_subtraction (reader x).1 ht (q y) (J y)).trans ?_
    have hn : ‖J x‖ ≤ 2*A*G := hread₁.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : 0 ≤ (2 : ℝ)))
      hqd (norm_nonneg _) (by positivity)
    have hg' : Real.exp (a * siteDist x y / g.L - a * siteDist (g.index x) Y) = G := by
      dsimp only [G, r, L]
      ring_nf
    rw [hg']
    change ‖J y - J x‖ + 2 * ‖J x‖ * ‖q y - q x‖ ≤ C*r*G
    dsimp [C]
    have hnn : 0 ≤ 2*A*r*G := by positivity
    linarith


end SigmaModel.RegularSizeEstimate
