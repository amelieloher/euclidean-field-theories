module

public import SigmaModel.Statements.Grad.LiftParts
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Objects
import SigmaModel.Proofs.Grad.TaylorJetsZero.Estimate
import SigmaModel.Proofs.Grad.TaylorJetsZero.Jet
import SigmaModel.Proofs.Grad.TaylorJetsZero.Lattice
import SigmaModel.Proofs.Grad.TaylorJetsZero.Remainder
import SigmaModel.Proofs.Grad.TaylorJetsZero.Terms
import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
import SigmaModel.Proofs.Compact.MinimumMatch.RemainderIncrement
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# `GradTaylorJetsZero`: jets of the conditional remainder at z = 0

P2:L3110–3128.  `GradTaylorJetsZero.proof_of` takes the local bound of the incoming remainder,
`GradRemainderLocal`, as its only open input.

The jet of order j with a fine label at `x` is bounded in every scale `s` which dominates the
exponentially weighted edge variation seen from the block of `x`.  The remainder is handled by
`GradRemainderLocal` at `x`; the explicit terms by the exact quartic form of the incoming
energy, so that no Taylor segment in the coarse field is needed.  The decay in the diameter
comes from a weight on one label farthest from the block of `x`.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

variable {g : Grid} {d : ℕ}

/-- At z = 0 the fine spins are the predicted spins. -/
theorem fine_spin_zero (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) (y : g.X) : D.q V E 0 y = D.pred V y := by
  obtain ⟨_, ⟨e, he⟩, _⟩ := hE y
  have h0 : euclidSite (0 : EuclidCoords g.X d) y = 0 := by
    ext k
    simp [euclidSite]
  have h1 : E y (0 : Amb d) = 0 := by
    rw [he]
    exact e.map_zero
  unfold ConditionalData.q spinAt
  rw [h0]
  simp [cutCoord, h1]

/-- The predicted spins form a configuration of the chart. -/
theorem pred_config (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (D.pred V) E) {τ : ℝ} (hτ : 0 < τ)
    (hq : D.q V E 0 ∈ ambientChart (chart (τ/2))) :
    ∃ T : Config g.X (d+1), (∀ y, (T y : Amb (d+1)) = D.pred V y) ∧ T ∈ chart τ := by
  obtain ⟨h0, hch⟩ := hq
  have hc (y : g.X) : (unitSpin (D.q V E 0 y) (h0 y) : Amb (d+1)) = D.pred V y := by
    change hat (D.q V E 0 y) = _
    rw [fine_spin_zero D V E hE, hat, (hE y).1, inv_one, one_smul]
  exact ⟨fun y => unitSpin (D.q V E 0 y) (h0 y), hc, fun e => (hch e).trans (by linarith)⟩

/-- The regularity of the incoming step with one derivative bound for all orders. -/
theorem step_uniform {R n : ℕ} [NeZero R] {τ rate b : ℝ} {M : ℕ → ℝ} {M' p : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : Pred.StepRegular τ rate b M M' p U K) :
    Pred.StepRegular τ rate b (fun _ => |M 4| + |M 5| + |M 6| + |M 7| + |M 8| + 1) M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m h1 h8 I v hv q hq => ?_⟩
  have h' := h.2.2.2 m h1 h8 I v hv q hq
  refine ⟨h'.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), h'.2⟩
  have := abs_nonneg (M 4)
  have := abs_nonneg (M 5)
  have := abs_nonneg (M 6)
  have := abs_nonneg (M 7)
  have := abs_nonneg (M 8)
  interval_cases m <;> norm_num <;>
    linarith [le_abs_self (M 4), le_abs_self (M 5), le_abs_self (M 6), le_abs_self (M 7),
      le_abs_self (M 8)]

/-- The first derivative of a function with a critical point vanishes. -/
theorem jet_one_of_critical {j n : ℕ} (hn : n = 1) (f : (Fin j → ℝ) → ℝ)
    (hf : fderiv ℝ f 0 = 0) (m : Fin n → Fin j → ℝ) : iteratedFDeriv ℝ n f 0 m = 0 := by
  subst hn
  rw [iteratedFDeriv_one_apply, hf, zero_apply]

/-- The area logarithm is critical at z = 0. -/
theorem area_critical {a B κ : ℝ} (S : Setup d a B κ) (x : S.g.X) :
    fderiv ℝ (fun t => area x (S.path t)) 0 = 0 := by
  refine IsLocalMax.fderiv_eq_zero ?_
  have h0 : area x (S.path 0) = 0 := by
    unfold area
    rw [S.fine_zero]
    simp
  have hz : ∀ᶠ t in 𝓝 0, ‖(S.path t).2 x‖ < 1 := by
    refine (((continuous_apply x).comp
      (continuous_snd.comp S.path_continuous)).norm).continuousAt.eventually_lt_const ?_
    change ‖(S.path 0).2 x‖ < 1
    rw [S.fine_zero, norm_zero]
    exact zero_lt_one
  filter_upwards [hz] with t ht
  rw [h0]
  unfold area
  have h := norm_nonneg ((S.path t).2 x)
  exact Real.log_nonpos (by nlinarith) (by nlinarith)

/-- The square of `b^(-1/2)` against the powers of the local scale of order at most two. -/
theorem inv_le_scale_pow {b e : ℝ} (hb : 1 ≤ b) (he : 0 ≤ e) {n : ℕ} (hn : n ≤ 2) :
    b⁻¹ ≤ (b ^ (-(1/2 : ℝ)) + e) ^ n := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  set r := b ^ (-(1/2 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hb0.le _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have h2 : r ^ 2 = b⁻¹ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_neg_one]
    norm_num
  rw [← h2]
  exact (pow_le_pow_of_le_one hr0 hr1 hn).trans
    (pow_le_pow_left₀ hr0 (le_add_of_nonneg_right he) _)

/-- The area term of the jet: zero at first order, of size `1/b` otherwise. -/
theorem area_term {a B κ ca b : ℝ} (S : Setup d a B κ) (x : S.g.X) (hb : 1 ≤ b)
    (harea : JetAt 3 (fun t => area x (S.path t)) 0 ca) :
    (S.j = 1 → |(2 * b)⁻¹ * iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0
      (fun l => Pi.single l 1)| = 0) ∧
    |(2 * b)⁻¹ * iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0
      (fun l => Pi.single l 1)| ≤ ca * b⁻¹ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine ⟨fun h => ?_, ?_⟩
  · rw [jet_one_of_critical h _ (area_critical S x), mul_zero, abs_zero]
  have hD : |iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0
      (fun l => Pi.single l 1)| ≤ ca := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_eq_one (fun i _ => by simp [Pi.norm_single]), mul_one]
    exact harea.norm_le _ S.hj
  have h2b : (2 * b)⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 (by linarith)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * b)⁻¹), mul_comm ca]
  exact mul_le_mul h2b hD (abs_nonneg _) (inv_nonneg.mpr hb0.le)

/-- The two clauses of the statement from the bound of the weighted jet in the scale `s`. -/
theorem conclude {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {J0 Mj Ar K1 ca κ far diam s eA b : ℝ}
    (hK1 : 0 ≤ K1) (hca : 0 ≤ ca) (hκ : 0 ≤ κ) (hfar : 0 ≤ far) (hdiam : diam ≤ 2 * far)
    (hs : 0 ≤ s) (hsA : s ≤ eA) (hb : 1 ≤ b) (hjet : Real.exp (κ * far) * J0 = Mj)
    (hlim : |Mj| ≤ K1 * s ^ (4 - j) + Ar) (hAr1 : j = 1 → Ar = 0) (hArb : Ar ≤ ca * b⁻¹) :
    |J0| ≤ (K1 + ca + 1) * (b ^ (-(1/2 : ℝ)) + eA) ^ (4 - j) * Real.exp (-(κ / 2) * diam) ∧
    (j = 1 → |J0| ≤ (K1 + ca + 1) * eA ^ 3) := by
  have heA0 : 0 ≤ eA := hs.trans hsA
  set l := b ^ (-(1/2 : ℝ)) + eA with hl
  have hr : 0 ≤ b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hb) _
  have hsl : s ≤ l := hsA.trans (le_add_of_nonneg_left hr)
  have hl0 : 0 ≤ l := hs.trans hsl
  have hArl : Ar ≤ ca * l ^ (4 - j) := by
    by_cases h : j = 1
    · rw [hAr1 h]
      exact mul_nonneg hca (pow_nonneg hl0 _)
    exact hArb.trans (mul_le_mul_of_nonneg_left (inv_le_scale_pow hb heA0 (by omega)) hca)
  have hMl : |Mj| ≤ (K1 + ca + 1) * l ^ (4 - j) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsl (4 - j)) hK1
    have h2 := pow_nonneg hl0 (4 - j)
    linear_combination hlim + h1 + hArl + h2
  have hJ : |J0| = Real.exp (-(κ * far)) * |Mj| := by
    rw [← hjet, abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  refine ⟨?_, fun h => ?_⟩
  · have hdec : Real.exp (-(κ * far)) ≤ Real.exp (-(κ / 2) * diam) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hdiam (show 0 ≤ κ / 2 by positivity)
      linarith
    rw [hJ, mul_comm]
    exact mul_le_mul hMl hdec (Real.exp_nonneg _)
      (mul_nonneg (by positivity) (pow_nonneg hl0 _))
  · have h1 : Real.exp (-(κ * far)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ hfar))
    rw [hJ]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsA (4 - j)) hK1
    have h3 : 4 - j = 3 := by omega
    rw [hAr1 h, add_zero] at hlim
    rw [h3] at hlim h2
    have h4 := pow_nonneg heA0 3
    have h5 := mul_nonneg (add_nonneg hca zero_le_one) h4
    linear_combination hlim + h2 + h5

end SigmaModel.GradTaylorJetsZero

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore
open GradTaylorJetsZero

/-- The jets of the conditional remainder at z = 0, P2:L3110–3128, from the local bound of the
incoming remainder. -/
theorem GradTaylorJetsZero.proof_of (h₁ : GradRemainderLocal.Stmt) : GradTaylorJetsZero.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  set κ := min a csp / 10000 with hκdef
  have hκ : 0 < κ := div_pos (lt_min ha hcsp) (by norm_num)
  have hκa : 12 * κ ≤ a := by linarith [min_le_left a csp]
  have h30 : 30 * κ ≤ csp / 16 := by linarith [min_le_right a csp]
  have h151 : 151 * κ ≤ csp / 48 := by linarith [min_le_right a csp]
  have h181 : 181 * κ ≤ csp := by linarith [min_le_right a csp]
  obtain ⟨Mm, _, hMm⟩ := CompactQuartic.exp_mass (show 0 < a / 2 by positivity)
  have hM : Mass a Mm := fun R _ x => hMm R x
  obtain ⟨cs, hcs, hsite⟩ := site_jets d ha.le hB.le hκ.le hκa hM
  obtain ⟨cp, hcp, hpair⟩ := pair_jets d ha.le hB.le hκ.le hκa hM
  obtain ⟨c0, co, hc0, hco, hobs⟩ := obs_jets d ha.le hB.le hκ.le hκa hM
  obtain ⟨ca, hca, harea⟩ := area_jets d a B κ hκ.le
  set Mc := |M 4| + |M 5| + |M 6| + |M 7| + |M 8| + 1 with hMc
  obtain ⟨CR, hCR, hrem⟩ := remainder_jet h₁ (n := d+1) (by omega) (M := Mc) (M' := M') hcsp
    (by positivity)
  obtain ⟨Me, hMe0, hMe⟩ := CompactQuartic.exp_mass hcsp
  obtain ⟨Me2, _, hMe2⟩ := CompactQuartic.exp_mass (show 0 < csp / 16 by positivity)
  obtain ⟨Me3, _, hMe3⟩ := CompactQuartic.exp_mass (show 0 < csp / 48 by positivity)
  obtain ⟨Mk, hMk0, hMk⟩ := CompactQuartic.exp_mass hκ
  obtain ⟨N, hN0, hN⟩ := edgeVariation_le_chart
  have hcs0 : 0 < cs := zero_lt_one.trans_le hcs
  set s1 := min 1 (min (1 / (2 * c0)) (1 / (2 * cs))) with hs1def
  have hs1 : 0 < s1 := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs11 : s1 ≤ 1 := min_le_left _ _
  have hs10 : c0 * s1 ≤ 1/2 := by
    have h : s1 ≤ 1 / (2 * c0) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hs1s : cs * s1 ≤ 1/2 := by
    have h : s1 ≤ 1 / (2 * cs) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set KA := B * Real.exp (362 * κ) * Me + 1 with hKA
  set K1 := CR * max 1 (2 * cs * Real.exp (60 * κ) * Me2) ^ 3 *
    max 1 (cs * Real.exp (302 * κ) * Me3) ^ 3 + (co + 2 * cp * KA) with hK1
  have hK10 : 0 ≤ K1 := by
    have : 0 ≤ KA := by positivity
    positivity
  refine ⟨κ, κ / 2, K1 + ca + 1, s1 / (2 * (N * Mk)), hκ, by positivity, by positivity,
    by positivity, fun α hα hαα τ hτ hττ => ⟨1, le_rfl, ?_⟩⟩
  intro g D _ hDτ _ hb V hV E hreg j hj1 hj3 I x hx v hv
  obtain ⟨hg, _, hφ, hstep, hprec, hquad, _, hQ1, hq, _, hE, hpred, _, _⟩ := hreg
  obtain ⟨l₀, hl₀⟩ := hx
  have hτD : 0 < D.tests.τ := hDτ ▸ hτ
  obtain ⟨hsym, _, _, hAP, hP1, hPB⟩ := hprec
  have hP (y : g.X) (Y : g.Y) :
      |g.P D.φ D.incoming.K y Y| ≤ B * Real.exp (-a * siteDist (g.index y) Y) :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans (hPB y Y 0)
  have hQ0 : ∀ Y y, 0 ≤ g.Q D.φ Y y := CompactMinimumComparison.Q_nonneg hφ g
  have hQs : ∀ Y y, g.index y ≠ Y → g.Q D.φ Y y = 0 :=
    fun Y y => CompactMinimumComparison.Q_support g D.φ Y y
  obtain ⟨T, hTc, hT⟩ := pred_config D V E hE hτD (hq 0).2
  have hTf : (fun y => (T y : Amb (d+1))) = fun y => D.pred V y := funext hTc
  have hF : ContDiffAt ℝ 3 (normalizedExtension (remainder D.incoming.K D.incoming.U))
      (fun y => D.pred V y) := by
    rw [← hTf]
    exact (CompactMinimumComparison.remainder_smooth _ _ hstep.1 T hT).of_le
      (WithTop.coe_le_coe.mpr le_top)
  -- the weight on one label farthest from the block of `x`
  set X := g.index x with hX
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => siteDist X (Stiff.blockLabel g (I i))) ⟨l₀, Finset.mem_univ _⟩
  set far := siteDist X (Stiff.blockLabel g (I i₀)) with hfar
  set lam : Fin j → ℝ := fun i => if i = i₀ then Real.exp (κ * far) else 1 with hlamdef
  have hlam (i : Fin j) :
      0 ≤ lam i ∧ lam i ≤ Real.exp (κ * siteDist X (Stiff.blockLabel g (I i))) := by
    simp only [hlamdef]
    split
    · rename_i h
      subst h
      exact ⟨Real.exp_nonneg _, le_rfl⟩
    · exact ⟨zero_le_one, Real.one_le_exp (mul_nonneg hκ.le (Nat.cast_nonneg _))⟩
  let S : Setup d a B κ := ⟨g, D, V, E, X, j, I, v, lam, hj3, hP, hP1, hpred, hE, hv, hlam⟩
  have hprod : ∏ i, lam i = Real.exp (κ * far) := by
    simp [hlamdef]
  have hdiam : (diameter (Stiff.blockLabel g ∘ I) : ℝ) ≤ 2 * far := by
    have h : diameter (Stiff.blockLabel g ∘ I) ≤ 2 * far := by
      refine CompactQuartic.diameter_le _ fun i k => ?_
      have h1 := hmax i (Finset.mem_univ _)
      have h2 := hmax k (Finset.mem_univ _)
      have h := Bg.PathGeometry.dist_triangle (Stiff.blockLabel g (I i)) X
        (Stiff.blockLabel g (I k))
      rw [Bg.PathGeometry.dist_comm (Stiff.blockLabel g (I i)) X] at h
      simp only [Function.comp_apply]
      omega
    exact_mod_cast h
  -- the weighted edge variation seen from a block
  set sv : g.Y → ℝ := fun Y₀ => ∑ Y, Real.exp (-κ * siteDist Y₀ Y) *
    edgeVariation (Bg.ambientConfig V) Y with hsv
  have hev (Y : g.Y) : 0 ≤ edgeVariation (Bg.ambientConfig V) Y := Real.sqrt_nonneg _
  have hsv0 (Y₀ : g.Y) : 0 ≤ sv Y₀ :=
    Finset.sum_nonneg fun Y _ => mul_nonneg (Real.exp_nonneg _) (hev Y)
  have hsv1 (Y₀ : g.Y) : sv Y₀ ≤ s1 / 2 := by
    have h : sv Y₀ ≤ N * τ * Mk := by
      refine le_trans (Finset.sum_le_sum
        (g := fun Y => Real.exp (-κ * siteDist Y₀ Y) * (N * τ)) fun Y _ => ?_) ?_
      · exact mul_le_mul_of_nonneg_left (hN _ _ τ hτ.le V hV Y) (Real.exp_nonneg _)
      · rw [← Finset.sum_mul, mul_comm (N * τ)]
        exact mul_le_mul_of_nonneg_right (hMk _ _) (mul_nonneg hN0.le hτ.le)
    refine h.trans ?_
    rw [le_div_iff₀ (by positivity)] at hττ
    linarith
  have hchords (Y₀ Y : g.Y) (s : ℝ) (hs : sv Y₀ ≤ s) :
      ‖(V Y : Amb (d+1)) - V Y₀‖ ≤ Real.exp (κ * siteDist Y₀ Y) * s :=
    (norm_sub_le_path (Bg.ambientConfig V) hκ.le Y₀ Y).trans
      (mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _))
  have hm (Y : g.Y) : bmean D V E Y (basePoint V) ≠ 0 := by
    let SY : Setup d a B κ := ⟨g, D, V, E, Y, j, I, v, fun _ => 0, hj3, hP, hP1, hpred, hE, hv,
      fun _ => ⟨le_rfl, Real.exp_nonneg _⟩⟩
    have hch : Chords SY s1 := fun Y' => hchords Y Y' s1 ((hsv1 Y).trans (by linarith))
    exact bmean_ne SY hs1 (fun y => (hsite SY s1 hs1 hs11 hch y).1) (hQ0 Y) (hQ1 Y) hQs hs1s
  have hsm := contDiffAt_energy D V E hE hpred hm hF
  have hsplit := eventually_split D V E hE hpred hm hsym hAP
  have hjet := S.jet_eq hτD hsm
  change (∏ i, lam i) * conditionalJet (conditionalRemainder D V E) V 0 I v = _ at hjet
  rw [hprod] at hjet
  set J0 := conditionalJet (conditionalRemainder D V E) V 0 I v with hJ0
  set Mj := iteratedFDeriv ℝ S.j (fun t => energy S.D S.V S.E (S.path t)) 0
    (fun l => Pi.single l 1) with hMj
  set Ar := |(2 * D.b)⁻¹ * iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0
    (fun l => Pi.single l 1)| with hAr
  have hbound (s : ℝ) (hs : sv X < s) (hss : s ≤ s1) : |Mj| ≤ K1 * s ^ (4 - j) + Ar := by
    have hs0 : 0 < s := (hsv0 X).trans_lt hs
    have hs' : s ≤ 1 := hss.trans hs11
    have hch : Chords S s := fun Y => hchords X Y s hs.le
    have hch1 : Chords S 1 := fun Y => hchords X Y 1 ((hsv1 X).trans (by linarith))
    have hspin (y : g.X) : JetAt 3 (fun t => spin S.D S.V S.E y (S.path t)) 0
        (cs * S.om (S.g.index y) ^ 151) := by
      have h := scaled_zero.mp (hsite S 1 one_pos le_rfl hch1 y).2.2.2.2.2
      simpa only [one_smul] using h
    have hquart := quart_scaled S hκ.le hcp (x := x) rfl hsym
      (hobs S s hs0 hs' hch (hQ0 X) (hQ1 X) hQs
        ((mul_le_mul_of_nonneg_left hss hc0.le).trans hs10))
      (hpair S s hs0 hs' hch)
      (kernel_sum D hg hφ hquad hB.le hκ.le h181 x (hQ1 _) (hMe _ x))
    refine jet_bound S hg hκ.le (x := x) (l₀ := l₀) hl₀ rfl hs0 hs' hcs0.le h30 h151
      (hMe2 _ x) (hMe3 _ x) (fun y => (hsite S s hs0 hs' hch y).1) hspin hquart
      (harea S x rfl).smooth hQs hsm hsplit hF ?_
    intro Q hQ0' hF' hQ hind A hA T' hT0 hT' Z hZ1 hZ
    refine hrem g.fine D.tests.τ D.b p D.incoming.U D.incoming.K hτD (step_uniform hstep) T hT
      j hj3 Q (fun y => (hQ0' y).trans (hTc y).symm) hF' hQ x l₀ hind A hA T' hT0
      (fun m h1 h2 => ?_) Z hZ1 hZ
    simp only [hTc]
    exact hT' m h1 h2
  have hlim : |Mj| ≤ K1 * sv X ^ (4 - j) + Ar := by
    have ht : Tendsto (fun s : ℝ => K1 * s ^ (4 - j) + Ar) (𝓝[>] (sv X))
        (𝓝 (K1 * sv X ^ (4 - j) + Ar)) :=
      (((continuous_const.mul (continuous_pow _)).add continuous_const).tendsto _).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT (show sv X < s1 by linarith [hsv1 X])] with s hs
    exact hbound s hs.1 hs.2
  have hsA : sv X ≤ edgeAverage α (Bg.ambientConfig V) X := by
    refine Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (hev Y)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hαα) (Nat.cast_nonneg _))
  obtain ⟨hAr1, hArb⟩ := area_term S x hb (harea S x rfl)
  exact conclude hj1 hj3 hK10 hca hκ.le (Nat.cast_nonneg far) hdiam (hsv0 X) hsA hb hjet hlim
    hAr1 hArb

end SigmaModel
