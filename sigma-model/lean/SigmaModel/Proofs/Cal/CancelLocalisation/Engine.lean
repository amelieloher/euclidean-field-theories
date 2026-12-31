module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Core
public import SigmaModel.Proofs.Cal.CancelLocalisation.Exponent
public import SigmaModel.Proofs.Model.Norm.HarmonicNorm
public import SigmaModel.Proofs.Compact.Margins.Grid

/-! # The derivative of a pinned integral along the coarse line

For `CalCancelFirstDerivative` (P2:L4904–4912): the pinned law of a test which reads only the
free spins is the normalized integral against the smooth weight, and its derivative is bounded by
a polynomial in the patch.  Also the derivative of the subtracted harmonic. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology ENNReal

variable {g : Grid} {d : ℕ} {F : Frozen g (d + 1)} {B : Finset g.Y}
  {V' w : g.Y → Amb (d + 1)} {I : Set ℝ} {N : ℕ}

/-- The centres move at most at the speed of the coarse field. -/
theorem norm_deriv_centre_le (hF : F.Smooth) (J : Jets g d F) (L : GoodLine F V' w I)
    (h0 : (0 : ℝ) ∈ I) (hV' : ∀ Y, ‖V' Y‖ = 1) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ Y, ‖w Y‖ ≤ H) {E : ℝ}
    (hE : ∀ o : g.Y, ∑ y, Real.exp (-J.α * siteDist o y) ≤ E) (x : g.X) :
    ‖deriv (fun s => centre F V' w s x) 0‖ ≤ J.A * E * H := by
  have hline0 : line V' w 0 = V' := by
    funext Y
    rw [line, zero_smul, add_zero]
  have hVne : ∀ Y, V' Y ≠ 0 := fun Y => by
    rw [← norm_pos_iff, hV']
    exact one_pos
  set V : Config g.Y (d + 1) := units V' hVne with hV
  have hVc : (fun Y => (V Y : Amb (d + 1))) = V' := funext fun Y => hat_of_unit (hV' Y)
  have hVL : units (line V' w 0) (L.ne 0 h0) = V := by
    funext Y
    exact Subtype.ext (congrArg hat (congrFun hline0 Y))
  have hchart : V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1))) := hVL ▸ (L.good 0 h0).1
  set f : (g.Y → Amb (d + 1)) → Amb (d + 1) :=
    normalizedExtension (fun W => (F.S W x : Amb (d + 1))) with hf
  have hmem : V' ∈ ambientChart (chart (4 * F.t.τ) : Set (Config g.Y (d + 1))) :=
    (mem_ambientChart_iff hVne).2 hchart
  have hfd : DifferentiableAt ℝ f V' :=
    ((hF.S x).contDiffAt ((isOpen_ambientChart_chart _).mem_nhds hmem)).differentiableAt
      one_ne_zero
  have hyl : HasDerivAt (fun τ => line V' w τ) w 0 := by
    refine hasDerivAt_pi.2 fun Y => ?_
    unfold line
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (V' Y)
  have h1 : HasDerivAt (fun s => centre F V' w s x) (fderiv ℝ f V' w) 0 := by
    have h2 : HasFDerivAt f (fderiv ℝ f V') (line V' w 0) := by
      rw [hline0]
      exact hfd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 hyl
  rw [h1.deriv]
  have hE0 : 0 ≤ E := le_trans (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hE (g.index x))
  have hslot : ∀ Y, ‖fderiv ℝ f V' (Pi.single Y (w Y))‖
      ≤ J.A * Real.exp (-J.α * siteDist (g.index x) Y) * H := by
    intro Y
    have hC : 0 ≤ J.A * Real.exp (-J.α * siteDist (g.index x) Y) :=
      mul_nonneg J.A_nonneg (Real.exp_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hH Y) hC)
    by_cases hw0 : w Y = 0
    · rw [hw0, Pi.single_zero, map_zero, norm_zero, mul_zero]
    have hn : 0 < ‖w Y‖ := norm_pos_iff.2 hw0
    have e : w Y = ‖w Y‖ • hat (w Y) := by
      rw [hat, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h3 := J.centre V hchart x Y (hat (w Y)) (norm_hat hw0).le
    rw [jet_one, hVc] at h3
    conv_lhs => rw [e]
    rw [Pi.single_smul, map_smul, norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 hn.le
  have hdec : fderiv ℝ f V' w = ∑ Y, fderiv ℝ f V' (Pi.single Y (w Y)) := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [hdec]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Y _ => hslot Y).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE _) J.A_nonneg) hH0

/-- The observation cost splits into the blocks of the patch and the others, which only read
the fixed fine spins. -/
private theorem Wzero_split {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (q q₀ : Config g.X n)
    (V : Config g.Y n) (B : Finset g.Y) (h : ∀ x ∉ freeSites g B, q x = q₀ x) :
    g.Wzero φ q V = (∑ Y ∈ B, g.noiseChord φ q V Y ^ 2 / 2)
      + ∑ Y ∈ Finset.univ \ B, g.noiseChord φ q₀ V Y ^ 2 / 2 := by
  unfold Grid.Wzero
  rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hm : g.mean φ q Y = g.mean φ q₀ Y := by
    unfold Grid.mean
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ freeSites g B
    · have h1 : g.index x ∈ B := (Finset.mem_filter.1 hx).2
      have h2 : g.Q φ Y x = 0 := CompactMargins.Q_zero_of_outside g φ Y x fun h' =>
        (Finset.mem_sdiff.1 hY).2 (h' ▸ h1)
      rw [h2, zero_smul, zero_smul]
    · rw [h x hx]
  unfold Grid.noiseChord
  rw [hm]

/-- The residual penalty only reads the free sites. -/
private theorem Dres_patch {g : Grid} {n : ℕ} (t : Tests) (q q₀ : Config g.X n)
    (B : Finset g.Y) (h : ∀ x ∉ freeSites g B, q x = q₀ x) :
    t.Dres q q₀ = t.ζ * ∑ x : freeSites g B,
      penaltyAt t (t.kpen * t.δ) (residualChord q q₀ x.1 ^ 2 / 2) := by
  unfold Tests.Dres
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (freeSites g B)),
    ← Finset.sum_coe_sort (freeSites g B)]
  · exact Finset.sum_congr rfl fun x _ => B_eq_penaltyAt _ _ _
  · intro x _ hx
    have h0 : residualChord q q₀ x = 0 := by
      rw [residualChord, h x hx, sub_self, norm_zero]
    rw [B_eq_penaltyAt, h0]
    norm_num [penaltyAt]

private theorem exp_shift {b U U₀ S₁ S₂ o ζ Z Z₀ : ℝ} (hZ : 0 < Z) (hZ₀ : 0 < Z₀) :
    Real.exp (-b * (U + (S₁ + o) + ζ * S₂)) * Z
      = Real.exp (-b * (U₀ + o)) * Z₀
        * Real.exp (-b * (U - U₀ + S₁ + ζ * S₂) + Real.log Z - Real.log Z₀) := by
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hZ, Real.exp_log hZ₀]
  have h1 : Real.exp (-b * (U + (S₁ + o) + ζ * S₂))
      = Real.exp (-b * (U₀ + o)) * Real.exp (-b * (U - U₀ + S₁ + ζ * S₂)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h1]
  field_simp

private theorem logZ_coe (p : Config g.X (d + 1)) (y : g.Y → Amb (d + 1))
    (V : Config g.Y (d + 1)) (hy : ∀ Y, y Y ≠ 0) (hV : units y hy = V) :
    logZ F (fun x => (p x : Amb (d + 1))) y = Real.log (F.Z (p, V)) := by
  have hne : ∀ z, (Sum.elim (fun x => (p x : Amb (d + 1))) y :
      g.X ⊕ g.Y → Amb (d + 1)) z ≠ 0 := by
    rintro (x | Y)
    · exact coe_nonzero p x
    · exact hy Y
  have e1 : splitState (units _ hne) = (p, V) := by
    refine Prod.ext (funext fun x => ?_) (hV ▸ funext fun Y => rfl)
    exact congrFun (units_coe p) x
  unfold logZ
  rw [normalizedExtension_units _ hne, e1]

/-- The pinned density is a positive multiple of the smooth weight. -/
theorem pinnedWeight_eq (hF : F.Smooth) (L : GoodLine F V' w I) {s : ℝ} (hs : s ∈ I) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Config (freeSites g B) (d + 1),
      pinnedWeight B F.φ F.t F.b F.U F.S F.Z (units (line V' w s) (L.ne s hs))
          (fun x => F.S (units (line V' w s) (L.ne s hs)) x.val) u
        = c * ww F B V' w (s, fun x => (u x : Amb (d + 1))) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, units (line V' w s) (L.ne s hs) = V := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, F.S V = q₀ := ⟨_, rfl⟩
  have hgood : F.Good V := hV ▸ L.good s hs
  have hVc : ∀ Y, (V Y : Amb (d + 1)) = hat (line V' w s Y) := fun Y => by
    rw [← hV]
    rfl
  have hcen : ∀ x, centre F V' w s x = (q₀ x : Amb (d + 1)) := fun x => by
    rw [centre_eq L hs x, hV, hq₀]
  rw [hV]
  have hq₀c : q₀ ∈ (chart F.t.τ : Set (Config g.X (d + 1))) := by
    refine hgood.2 _ fun x => ?_
    rw [hq₀, residualChord, sub_self, norm_zero]
    exact mul_nonneg zero_le_two hF.σ_pos.le
  have hZ₀ : 0 < F.Z (q₀, V) := hF.Zpos _ ⟨hq₀c, hgood.1⟩
  obtain ⟨out, hout⟩ : ∃ o : ℝ,
      ∑ Y ∈ Finset.univ \ B, g.noiseChord F.φ q₀ V Y ^ 2 / 2 = o := ⟨_, rfl⟩
  refine ⟨Real.exp (-F.b * (F.U q₀ + out)) * F.Z (q₀, V),
    mul_pos (Real.exp_pos _) hZ₀, fun u => ?_⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Free g B → Amb (d + 1), (fun x => (u x : Amb (d + 1))) = u' :=
    ⟨_, rfl⟩
  rw [hu']
  have hu1 : ∀ x, ‖u' x‖ = 1 := fun x => by
    rw [← hu']
    exact norm_eq_of_mem_sphere (u x)
  obtain ⟨q, hq⟩ : ∃ q : Config g.X (d + 1),
      pinnedFill B u (fun x => F.S V x.val) = q := ⟨_, rfl⟩
  have hfree : ∀ x (hx : x ∈ freeSites g B), (q x : Amb (d + 1)) = u' ⟨x, hx⟩ := by
    intro x hx
    rw [← hq, ← hu']
    unfold pinnedFill
    rw [dite_eq_left hx]
  have hfix : ∀ x ∉ freeSites g B, q x = q₀ x := by
    intro x hx
    rw [← hq, ← hq₀]
    unfold pinnedFill
    rw [dite_eq_right hx]
  have hfill : fill F B V' w (s, u') = fun x => (q x : Amb (d + 1)) := by
    funext x
    unfold fill
    split_ifs with h
    · exact (hfree x h).symm
    · rw [hfix x h]
      exact hcen x
  have hin : Inside F B V' w (s, u') ↔ q ∈ (chart F.t.τ : Set (Config g.X (d + 1))) := by
    unfold Inside
    rw [hfill, mem_ambientChart_iff (coe_nonzero q), units_coe]
  have hpw : pinnedWeight B F.φ F.t F.b F.U F.S F.Z V (fun x => F.S V x.val) u
      = if q ∈ (chart F.t.τ : Set (Config g.X (d + 1))) then
          Real.exp (-F.b * (F.U q + g.Wzero F.φ q V + F.t.Dres q (F.S V))) * F.Z (q, V) *
            ∏ x ∈ freeSites g B, F.t.ξ (residualChord q (F.S V) x)
        else 0 := by
    rw [← hq]
    unfold pinnedWeight
    rfl
  rw [hpw, hq₀]
  unfold ww
  by_cases h : q ∈ (chart F.t.τ : Set (Config g.X (d + 1)))
  swap
  · rw [ite_eq_right h, ite_eq_right (hin.not.2 h), mul_zero]
  rw [ite_eq_left h, ite_eq_left (hin.2 h)]
  have hres : ∀ x : Free g B,
      residualChord q q₀ x.1 ^ 2 / 2 = sigma F B V' w x (s, u') := by
    intro x
    rw [sigma_apply, hat_of_unit (hu1 _), hcen, residualChord, hfree x.1 x.2]
  have hprod : ∏ x ∈ freeSites g B, F.t.ξ (residualChord q q₀ x)
      = ∏ x : Free g B, wallFactor F.t (sigma F B V' w x (s, u')) := by
    rw [← Finset.prod_coe_sort (freeSites g B)]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [ξ_eq_wallFactor, hres x]
  have hdres : F.t.Dres q q₀
      = F.t.ζ * ∑ x : Free g B,
        penaltyAt F.t (F.t.kpen * F.t.δ) (sigma F B V' w x (s, u')) := by
    rw [Dres_patch F.t q q₀ B hfix]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [hres x])
  have hmean : ∀ Y, meanA F (fill F B V' w (s, u')) Y = g.mean F.φ q Y := by
    intro Y
    rw [hfill, meanA_eq (coe_nonzero q), units_coe]
  have hnoise : g.Wzero F.φ q V
      = (∑ Y ∈ B, ‖hat (line V' w s Y) - hat (meanA F (fill F B V' w (s, u')) Y)‖ ^ 2 / 2)
        + out := by
    rw [Wzero_split F.φ q q₀ V B hfix, hout]
    refine congrArg (· + out) (Finset.sum_congr rfl fun Y _ => ?_)
    rw [hmean, Grid.noiseChord, hVc]
  have hZ : 0 < F.Z (q, V) := hF.Zpos _ ⟨h, hgood.1⟩
  have hcfill : centre F V' w s = fun x => (q₀ x : Amb (d + 1)) := funext hcen
  have hU : ∀ p : Config g.X (d + 1),
      normalizedExtension F.U (fun x => (p x : Amb (d + 1))) = F.U p := by
    intro p
    rw [normalizedExtension_units _ (coe_nonzero p), units_coe]
  have hdelta : delta F B V' w (s, u')
      = -F.b * (F.U q - F.U q₀
          + (∑ Y ∈ B, ‖hat (line V' w s Y) - hat (meanA F (fill F B V' w (s, u')) Y)‖ ^ 2 / 2)
          + F.t.ζ * ∑ x : Free g B,
            penaltyAt F.t (F.t.kpen * F.t.δ) (sigma F B V' w x (s, u')))
        + Real.log (F.Z (q, V)) - Real.log (F.Z (q₀, V)) := by
    have h1 : normalizedExtension F.U (fill F B V' w (s, u')) = F.U q := by
      rw [hfill, hU]
    have h2 : normalizedExtension F.U (centre F V' w s) = F.U q₀ := by rw [hcfill, hU]
    have h3 : logZ F (fill F B V' w (s, u')) (line V' w s) = Real.log (F.Z (q, V)) := by
      rw [hfill]
      exact logZ_coe q _ V (L.ne s hs) hV
    have h4 : logZ F (centre F V' w s) (line V' w s) = Real.log (F.Z (q₀, V)) := by
      rw [hcfill]
      exact logZ_coe q₀ _ V (L.ne s hs) hV
    unfold delta energy
    dsimp only
    rw [h1, h2, h3, h4]
  rw [hdelta, hprod, hdres, hnoise, exp_shift hZ hZ₀]
  ring

private theorem measurable_pinnedFill {g : Grid} {n : ℕ} (B : Finset g.Y)
    (a : Config (fixedSites g B) n) :
    Measurable fun u : Config (freeSites g B) n => pinnedFill B u a := by
  refine Measurable.of_eval fun x => ?_
  unfold pinnedFill
  by_cases h : x ∈ freeSites g B
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

/-- The pinned integral of a test as a quotient of integrals against its weight. -/
private theorem integral_pinnedLaw {g : Grid} {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : Finset g.Y) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n)
    (a : Config (fixedSites g B) n) {G : Config g.X n → E} (hG : StronglyMeasurable G)
    {w : Config (freeSites g B) n → ℝ} (hw : ∀ u, pinnedWeight B φ t b U S Z V a u = w u)
    (hwi : Integrable w (productUnif (freeSites g B) n)) (hw0 : ∀ u, 0 ≤ w u) :
    ∫ q, G q ∂pinnedLaw B φ t b U S Z V a
      = (∫ u, w u ∂productUnif (freeSites g B) n)⁻¹
        • ∫ u, w u • G (pinnedFill B u a) ∂productUnif (freeSites g B) n := by
  have hfill : Measurable fun u : Config (freeSites g B) n => pinnedFill B u a :=
    measurable_pinnedFill B a
  have e : (fun u => ENNReal.ofReal (pinnedWeight B φ t b U S Z V a u))
      = fun u => ENNReal.ofReal (w u) := funext fun u => by rw [hw]
  have hm : AEMeasurable (fun u => ENNReal.ofReal (w u)) (productUnif (freeSites g B) n) :=
    hwi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  unfold pinnedLaw
  rw [e, integral_map hfill.aemeasurable hG.aestronglyMeasurable]
  unfold SigmaModel.normalize
  rw [integral_smul_measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hwi (Filter.Eventually.of_forall hw0),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg hw0),
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change (ENNReal.ofReal (w u)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (hw0 u)]

/-- The constant of the `L¹` bound, for a patch of `M` free sites and `k` blocks. -/
@[expose] noncomputable def patchConst (J : Jets g d F) (E : ℝ) (N k M : ℕ) (H : ℝ) : ℝ :=
  lineConst J E N * F.b * k * H
    + M * (J.A * E * H * (2 / F.t.σ ^ 2 * ((d : ℝ) + spinConst J E * F.b * (k + 1))))

/-- **The derivative of a pinned integral** of a bounded test of the free spins. -/
theorem exists_hasDerivAt_pinned (hF : F.Smooth) (J : Jets g d F) (K : Blocks g d F N)
    (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I) (hV' : ∀ Y, ‖V' Y‖ = 1)
    (hw : ∀ Y, ⟪V' Y, w Y⟫ = 0) {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ Y, ‖w Y‖ ≤ H)
    {E : ℝ} (hE0 : 0 ≤ E) (hE₁ : ∀ o : g.X, ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E)
    (hE₂ : ∀ o : g.Y, ∑ y, Real.exp (-J.χ * siteDist o y) ≤ E)
    (hE₃ : ∀ o : g.Y, ∑ y, Real.exp (-J.α * siteDist o y) ≤ E) (hb : 1 ≤ F.b)
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {G : Config g.X (d + 1) → T} (hG : StronglyMeasurable G) {M : ℝ} (hM : ∀ q, ‖G q‖ ≤ M)
    (hGloc : ∀ q q', (∀ x ∈ freeSites g B, q x = q' x) → G q = G q')
    (hpos : ∀ s (hs : s ∈ I), s = 0 →
      0 < ∫ u, pinnedWeight B F.φ F.t F.b F.U F.S F.Z (units (line V' w s) (L.ne s hs))
        (fun x => F.S (units (line V' w s) (L.ne s hs)) x.val) u
          ∂productUnif (freeSites g B) (d + 1))
    {Φ : ℝ → T}
    (hΦ : ∀ s (hs : s ∈ I), Φ s = ∫ q, G q ∂pinnedLaw B F.φ F.t F.b F.U F.S F.Z
      (units (line V' w s) (L.ne s hs))
      (fun x => F.S (units (line V' w s) (L.ne s hs)) x.val)) :
    ∃ D : T, HasDerivAt Φ D 0
      ∧ ‖D‖ ≤ 2 * M * patchConst J E N B.card (freeSites g B).card H := by
  have hn : 0 < d + 1 := Nat.succ_pos d
  set V₀ : Config g.Y (d + 1) := units (line V' w 0) (L.ne 0 h0) with hV₀
  set a₀ : Config (fixedSites g B) (d + 1) := fun x => F.S V₀ x.val with ha₀
  set Gt : Config (freeSites g B) (d + 1) → T := fun u => G (pinnedFill B u a₀) with hGt
  have hGtm : StronglyMeasurable Gt := hG.comp_measurable (measurable_pinnedFill B a₀)
  have hGtM : ∀ u, ‖Gt u‖ ≤ M := fun u => hM _
  have hwwc : ∀ s ∈ I, ContinuousOn (fun u : Free g B → Amb (d + 1) => ww F B V' w (s, u))
      {u | ∀ x, u x ≠ 0} := fun s hs =>
    (contDiffOn_ww hF L).continuousOn.comp (Continuous.prodMk_right s).continuousOn
      fun _ hu => ⟨hs, hu⟩
  have hquot : ∀ s ∈ I, Φ s
      = (∫ u : Config (Free g B) (d + 1), ww F B V' w (s, fun x => (u x : Amb (d + 1)))
          ∂productUnif (Free g B) (d + 1))⁻¹
        • ∫ u : Config (Free g B) (d + 1), ww F B V' w (s, fun x => (u x : Amb (d + 1))) • Gt u
          ∂productUnif (Free g B) (d + 1) := by
    intro s hs
    obtain ⟨c, hc, hcw⟩ := pinnedWeight_eq (B := B) hF L hs
    have hwi : Integrable (fun u : Config (Free g B) (d + 1) =>
        c * ww F B V' w (s, fun x => (u x : Amb (d + 1)))) (productUnif (Free g B) (d + 1)) :=
      (integrable_sphere (F := fun v => ww F B V' w (s, v)) hn (hwwc s hs)).const_mul c
    rw [hΦ s hs, integral_pinnedLaw B F.φ F.t F.b F.U F.S F.Z _ _ hG hcw hwi
      fun u => mul_nonneg hc.le (ww_nonneg F B V' w _)]
    have h1 : ∀ u : Config (freeSites g B) (d + 1),
        G (pinnedFill B u (fun x => F.S (units (line V' w s) (L.ne s hs)) x.val)) = Gt u := by
      intro u
      refine hGloc _ _ fun x hx => ?_
      unfold pinnedFill
      rw [dite_eq_left hx, dite_eq_left hx]
    simp_rw [h1, mul_smul]
    rw [integral_const_mul, integral_smul, mul_inv, smul_smul]
    congr 1
    field_simp
  have hZ : 0 < ∫ u : Config (Free g B) (d + 1), ww F B V' w (0, fun x => (u x : Amb (d + 1)))
      ∂productUnif (Free g B) (d + 1) := by
    obtain ⟨c, hc, hcw⟩ := pinnedWeight_eq (B := B) hF L h0
    have h1 := hpos 0 h0 rfl
    simp_rw [hcw] at h1
    rw [integral_const_mul] at h1
    exact pos_of_mul_pos_right h1 hc.le
  have hS := norm_deriv_centre_le hF J L h0 hV' hH0 hH hE₃
  have hKS0 : 0 ≤ J.A * E * H := mul_nonneg (mul_nonneg J.A_nonneg hE0) hH0
  have hKr0 : 0 ≤ spinConst J E * F.b * (B.card + 1) := by
    unfold spinConst
    have h1 := J.CK_nonneg
    have h2 := J.M₀_nonneg
    have h3 := J.P_nonneg
    have h4 := J.CZ_nonneg
    have h5 : 0 ≤ F.b := zero_le_one.trans hb
    positivity
  have hcard : Fintype.card (Free g B) = (freeSites g B).card := Fintype.card_coe _
  have hK := integral_abs_deriv_le (B := B) hF L h0 hn
    (Ks := lineConst J E N * F.b * B.card * H)
    (Kr := spinConst J E * F.b * (B.card + 1)) (KS := J.A * E * H) hKS0 (fun x => hS x.1)
    (fun u hu => abs_fderiv_delta_line hF J K L h0 hV' hw hH0 hH hE0 hE₁ hE₂ hS hb u hu)
    (fun u hu x₀ X hX hXo => abs_fderiv_delta_spin hF J K L h0 hV' hE0 hE₁ hb u hu x₀ X hX hXo)
  have e : lineConst J E N * F.b * B.card * H
        + Fintype.card (Free g B) * (J.A * E * H * (2 / F.t.σ ^ 2
          * (((d + 1 : ℕ) : ℝ) - 1 + spinConst J E * F.b * (B.card + 1))))
      = patchConst J E N B.card (freeSites g B).card H := by
    unfold patchConst
    rw [hcard]
    push_cast
    ring
  rw [e] at hK
  obtain ⟨D, hD, hDn⟩ := exists_hasDerivAt_quotient hF L h0 hn hGtm hGtM hZ hK
  refine ⟨D, hD.congr_of_eventuallyEq ?_, hDn⟩
  filter_upwards [L.isOpen.mem_nhds h0] with s hs
  exact hquot s hs

/-- The derivative of the harmonic of the normalized spin. -/
theorem exists_harmonic_bound (n l : ℕ) (hn : 2 ≤ n) :
    ∃ Kh : ℝ, 0 ≤ Kh ∧
      (∀ v : Amb n, v ≠ 0 → DifferentiableAt ℝ (fun v => harmonic l (hat v)) v) ∧
      (∀ e : Sph n, ∀ h : Amb n,
        ‖fderiv ℝ (fun v => harmonic l (hat v)) (e : Amb n) h‖ ≤ Kh * ‖h‖) ∧
      (1 ≤ l → ∀ e : Sph n, ‖harmonic l (e : Amb n)‖ = 1) ∧ (l = 0 → Kh = 0) := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have hc : (fun v : Amb n => harmonic 0 (hat v)) = fun _ => harmonic 0 (0 : Amb n) := by
      funext v
      have : tensorPow 0 (hat v) = tensorPow 0 (0 : Amb n) := by
        unfold tensorPow
        simp
      unfold harmonic
      rw [this]
    refine ⟨0, le_rfl, fun v _ => ?_, fun e h => ?_, fun h => absurd h (by norm_num),
      fun _ => rfl⟩
    · rw [hc]
      exact differentiableAt_const _
    · rw [hc, fderiv_fun_const]
      simp
  have hsm : ContDiffOn ℝ 1 (fun v : Amb n => harmonic l (hat v)) {v | v ≠ 0} := by
    intro v hv
    refine ContDiffAt.contDiffWithinAt ?_
    have hh : ContDiffAt ℝ 1 (fun v : Amb n => hat v) v :=
      contDiffAt_hat_comp contDiffAt_id hv
    have hp : ContDiff ℝ 1 (tensorPow l : Amb n → Tensor n l) := by
      unfold tensorPow
      refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun I => contDiff_prod fun a _ => ?_)
      exact contDiff_piLp_apply 2
    have hg : ContDiffAt ℝ 1
        (fun v : Amb n => (symTraceless n l).starProjection (tensorPow l (hat v))) v :=
      (symTraceless n l).starProjection.contDiff.contDiffAt.comp v (hp.contDiffAt.comp v hh)
    have h0 : (symTraceless n l).starProjection (tensorPow l (hat v)) ≠ 0 := by
      rw [← norm_pos_iff]
      exact (HarmonicNorm.proof n l hn hl (unitSpin v hv)).1
    unfold harmonic
    exact ((hg.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hg
  have ho : IsOpen {v : Amb n | v ≠ 0} := isOpen_ne
  have hcont : ContinuousOn (fderiv ℝ fun v : Amb n => harmonic l (hat v))
      (Metric.sphere (0 : Amb n) 1) :=
    (hsm.continuousOn_fderiv_of_isOpen ho le_rfl).mono fun v hv =>
      ne_zero_of_mem_unit_sphere (⟨v, hv⟩ : Sph n)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Amb n) 1).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun v hv => ?_, fun e h => ?_, fun _ e => ?_,
    fun h => absurd h hl.ne'⟩
  · exact (hsm.contDiffAt (ho.mem_nhds hv)).differentiableAt one_ne_zero
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    exact (hC _ e.2).trans (le_max_left _ _)
  · exact (HarmonicNorm.proof n l hn hl e).2

end SigmaModel.CalCancelFirstDerivative
