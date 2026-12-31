module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Objects
import SigmaModel.Proofs.Grad.TaylorJetsZero.Terms
import SigmaModel.Proofs.Grad.TaylorJetsZero.Identity
import SigmaModel.Proofs.Compact.Quartic.Normalized
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The incoming energy on the ambient variables, for `GradTaylorJetsZero`

P2:L3110–3128.  Near z = 0 the normalized extension of `conditionalRemainder` is a smooth
function `energy` of the ambient coarse field and the fine coordinates, and `energy` is the
sum of the incoming remainder of the fine spins, the quartic block and pair terms, a function
of the coarse field alone and the area logarithms.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

variable {g : Grid} {d : ℕ}

variable (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)

/-- The base point: the coarse field at z = 0. -/
@[expose] def basePoint : Amb2 g d := (fun Y => (V Y : Amb (d+1)), 0)

/-- The incoming energy less the frame quadratic form, on the ambient variables. -/
@[expose] noncomputable def energy (r : Amb2 g d) : ℝ :=
  normalizedExtension (remainder D.incoming.K D.incoming.U) (fun y => spin D V E y r) +
    (∑ x, ∑ y, D.incoming.K x y * inner ℝ (spin D V E x r) (spin D V E y r)) / 2 +
    ∑ Y, ‖hat (r.1 Y) - hat (bmean D V E Y r)‖ ^ 2 / 2 -
    (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (fr D V E x r) (fr D V E y r)) / 2 +
    (∑ y, area y r) / (2 * D.b)

/-- The part of the energy that depends on the coarse field alone. -/
@[expose] noncomputable def coarsePart (r : Amb2 g d) : ℝ :=
  ∑ Y, ‖hat (r.1 Y)‖ ^ 2 / 2 -
    (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (predv D x r) (predv D y r)) / 2

variable (hE : Stiff.IsFrame (D.pred V) E)
  (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)

theorem hat_coarse_base (Y : g.Y) : hat ((basePoint (d := d) V).1 Y) = (V Y : Amb (d+1)) := by
  change hat (V Y : Amb (d+1)) = _
  rw [hat, show ‖(V Y : Amb (d+1))‖ = 1 by simp, inv_one, one_smul]

theorem predv_base (y : g.X) :
    predv D y (basePoint V) = g.predict D.φ D.incoming.K V y := by
  unfold predv Grid.predict
  simp only [hat_coarse_base]

theorem pdir_base (y : g.X) : pdir D y (basePoint V) = D.pred V y := by
  unfold pdir
  rw [predv_base]
  rfl

include hpred in
theorem predv_base_ne (y : g.X) : predv D y (basePoint V) ≠ 0 := by
  rw [predv_base, ← norm_pos_iff]
  exact lt_of_lt_of_le (by norm_num) (hpred y)

include hE in
theorem one_add_inner_base (y : g.X) :
    1 + inner ℝ (D.pred V y) (pdir D y (basePoint V)) ≠ 0 := by
  rw [pdir_base, real_inner_self_eq_norm_sq, (hE y).1]
  norm_num

include hE in
theorem fr_base (y : g.X) : fr D V E y (basePoint V) = 0 := by
  obtain ⟨_, ⟨e, he⟩, _⟩ := hE y
  have h : E y ((basePoint (d := d) V).2 y) = 0 := by
    rw [he]
    exact e.map_zero
  unfold fr
  rw [h]
  simp [transport]

include hE in
theorem spin_base (y : g.X) : spin D V E y (basePoint V) = D.pred V y := by
  have hk : kap y (basePoint (d := d) V) = 0 := by
    have h : (basePoint (d := d) V).2 y = 0 := rfl
    simp [kap, h]
  unfold spin
  rw [fr_base D V E hE, pdir_base, hk, zero_smul, add_zero, add_zero]

theorem contDiffAt_hat_coarse (Y : g.Y) :
    ContDiffAt ℝ 3 (fun r : Amb2 g d => hat (r.1 Y)) (basePoint V) := by
  have h : (V Y : Amb (d+1)) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have h1 : ContDiffAt ℝ 3 (hat (n := d+1)) ((basePoint (d := d) V).1 Y) :=
    (CompactQuartic.hat_smooth h).of_le (WithTop.coe_le_coe.mpr le_top)
  exact ContDiffAt.comp (g := hat (n := d+1)) (f := fun r : Amb2 g d => r.1 Y) (basePoint V) h1
    ((contDiff_apply ℝ (Amb (d+1)) Y).comp contDiff_fst).contDiffAt

theorem contDiffAt_predv (y : g.X) :
    ContDiffAt ℝ 3 (predv (d := d) D y) (basePoint V) := by
  unfold predv
  exact ContDiffAt.sum fun Y _ => (contDiffAt_hat_coarse V Y).const_smul _

include hpred in
theorem contDiffAt_pdir (y : g.X) :
    ContDiffAt ℝ 3 (pdir (d := d) D y) (basePoint V) := by
  have h : ContDiffAt ℝ 3 (hat (n := d+1)) (predv D y (basePoint V)) :=
    (CompactQuartic.hat_smooth (predv_base_ne D V hpred y)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact h.comp (basePoint V) (contDiffAt_predv D V y)

theorem contDiffAt_fine (y : g.X) :
    ContDiffAt ℝ 3 (fun r : Amb2 g d => r.2 y) (basePoint V) :=
  ((contDiff_apply ℝ (Amb d) y).comp contDiff_snd).contDiffAt

include hE hpred in
theorem contDiffAt_fr (y : g.X) : ContDiffAt ℝ 3 (fr D V E y) (basePoint V) := by
  obtain ⟨_, ⟨e, he⟩, _⟩ := hE y
  have hv : ContDiffAt ℝ 3 (fun r : Amb2 g d => E y (r.2 y)) (basePoint V) := by
    rw [he]
    exact e.toContinuousLinearMap.contDiff.contDiffAt.comp (basePoint V) (contDiffAt_fine V y)
  have hp := contDiffAt_pdir D V hpred y
  unfold fr transport
  refine hv.sub (((hp.inner ℝ hv).div ?_ (one_add_inner_base D V E hE y)).smul
    (contDiffAt_const.add hp))
  exact contDiffAt_const.add (contDiffAt_const.inner ℝ hp)

theorem contDiffAt_area (y : g.X) :
    ContDiffAt ℝ 3 (area (d := d) (g := g) y) (basePoint V) := by
  unfold area
  refine (contDiffAt_const.sub ((contDiffAt_fine V y).norm_sq ℝ)).log ?_
  change (1 : ℝ) - ‖(0 : Amb d)‖ ^ 2 ≠ 0
  simp

include hE hpred in
theorem contDiffAt_spin (y : g.X) : ContDiffAt ℝ 3 (spin D V E y) (basePoint V) := by
  have hp := contDiffAt_pdir D V hpred y
  have hk : ContDiffAt ℝ 3 (kap (d := d) (g := g) y) (basePoint V) := by
    unfold kap
    refine ((contDiffAt_const.sub ((contDiffAt_fine V y).norm_sq ℝ)).sqrt ?_).sub
      contDiffAt_const
    change (1 : ℝ) - ‖(0 : Amb d)‖ ^ 2 ≠ 0
    simp
  unfold spin
  exact (hp.add (hk.smul hp)).add (contDiffAt_fr D V E hE hpred y)

theorem contDiffAt_bmean (hE : Stiff.IsFrame (D.pred V) E)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) (Y : g.Y) :
    ContDiffAt ℝ 3 (bmean D V E Y) (basePoint V) := by
  unfold bmean
  exact ContDiffAt.sum fun y _ => (contDiffAt_spin D V E hE hpred y).const_smul _

include hE hpred in
/-- The energy is smooth at the base point. -/
theorem contDiffAt_energy (hm : ∀ Y, bmean D V E Y (basePoint V) ≠ 0)
    (hF : ContDiffAt ℝ 3 (normalizedExtension (remainder D.incoming.K D.incoming.U))
      (fun y => D.pred V y)) :
    ContDiffAt ℝ 3 (energy D V E) (basePoint V) := by
  have hs := contDiffAt_spin D V E hE hpred
  have hf := contDiffAt_fr D V E hE hpred
  unfold energy
  refine (((ContDiffAt.add ?_ ?_).add ?_).sub ?_).add ?_
  · have h0 : (fun y => spin D V E y (basePoint V)) = fun y => D.pred V y :=
      funext (spin_base D V E hE)
    rw [← h0] at hF
    exact hF.comp (basePoint V) (contDiffAt_pi.mpr hs)
  · refine (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_).div_const _
    exact contDiffAt_const.mul ((hs x).inner ℝ (hs y))
  · refine ContDiffAt.sum fun Y _ => ?_
    have h : ContDiffAt ℝ 3 (hat (n := d+1)) (bmean D V E Y (basePoint V)) :=
      (CompactQuartic.hat_smooth (hm Y)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (((contDiffAt_hat_coarse V Y).sub
      (h.comp (basePoint V) (contDiffAt_bmean D V E hE hpred Y))).norm_sq ℝ).div_const _
  · refine (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ => ?_).div_const _
    exact contDiffAt_const.mul ((hf x).inner ℝ (hf y))
  · exact (ContDiffAt.sum fun y _ => contDiffAt_area V y).div_const _

include hE hpred in
/-- Near the base point the fine spins are unit vectors with the frame orthogonal to the
prediction. -/
theorem eventually_frame : ∀ᶠ r in 𝓝 (basePoint (d := d) V),
    (∀ Y, ‖hat (r.1 Y)‖ = 1) ∧ (∀ y, predv D y r ≠ 0) ∧
    (∀ y, inner ℝ (pdir D y r) (fr D V E y r) = 0) ∧ (∀ y, ‖spin D V E y r‖ = 1) := by
  have h1 : ∀ᶠ r in 𝓝 (basePoint (d := d) V), ∀ Y, ‖hat (r.1 Y)‖ = 1 := by
    rw [eventually_all]
    intro Y
    have hc : ContinuousAt (fun r : Amb2 g d => r.1 Y) (basePoint V) :=
      ((continuous_apply Y).comp continuous_fst).continuousAt
    have hne : (basePoint (d := d) V).1 Y ≠ 0 := norm_ne_zero_iff.mp (by
      change ‖(V Y : Amb (d+1))‖ ≠ 0
      simp)
    filter_upwards [hc.eventually_ne hne] with r hr
    exact norm_hat hr
  have h2 : ∀ᶠ r in 𝓝 (basePoint (d := d) V), ∀ y, predv D y r ≠ 0 ∧
      1 + inner ℝ (D.pred V y) (pdir D y r) ≠ 0 ∧ ‖r.2 y‖ < 1 := by
    rw [eventually_all]
    intro y
    have ha := (contDiffAt_predv (d := d) D V y).continuousAt
    have hb : ContinuousAt (fun r : Amb2 g d => 1 + inner ℝ (D.pred V y) (pdir D y r))
        (basePoint V) :=
      continuousAt_const.add
        (continuousAt_const.inner (contDiffAt_pdir D V hpred y).continuousAt)
    have hc : ContinuousAt (fun r : Amb2 g d => ‖r.2 y‖) (basePoint V) :=
      (contDiffAt_fine V y).continuousAt.norm
    have h0 : ‖(basePoint (d := d) V).2 y‖ < 1 := by
      change ‖(0 : Amb d)‖ < 1
      simp
    exact (ha.eventually_ne (predv_base_ne D V hpred y)).and
      ((hb.eventually_ne (one_add_inner_base D V E hE y)).and (hc.eventually_lt_const h0))
  filter_upwards [h1, h2] with r hr1 hr2
  have h := fun y => spin_facts D V E y r (hE y) (hr2 y).1 (hr2 y).2.1 (hr2 y).2.2.le
  exact ⟨hr1, fun y => (hr2 y).1, fun y => (h y).1, fun y => (h y).2.2.2⟩

include hE hpred in
/-- The energy is the remainder, the quartic terms, a coarse part and the logarithms. -/
theorem eventually_split (hm : ∀ Y, bmean D V E Y (basePoint V) ≠ 0)
    (hsym : (g.A D.φ D.incoming.K)ᵀ = g.A D.φ D.incoming.K)
    (hAP : g.A D.φ D.incoming.K * g.P D.φ D.incoming.K = (g.Q D.φ)ᵀ) :
    ∀ᶠ r in 𝓝 (basePoint (d := d) V), energy D V E r =
      normalizedExtension (remainder D.incoming.K D.incoming.U) (fun y => spin D V E y r) +
        ∑ Y, obs D V E Y r +
        ∑ x, ∑ y, g.A D.φ D.incoming.K x y * pair D V E x y r +
        coarsePart D r + (∑ y, area y r) / (2 * D.b) := by
  have h3 : ∀ᶠ r in 𝓝 (basePoint (d := d) V), ∀ Y, bmean D V E Y r ≠ 0 := by
    rw [eventually_all]
    exact fun Y => (contDiffAt_bmean D V E hE hpred Y).continuousAt.eventually_ne (hm Y)
  filter_upwards [eventually_frame D V E hE hpred, h3] with r ⟨hu, hne, horth, _⟩ hb
  have hq (x : g.X) : spin D V E x r =
      predv D x r + (fr D V E x r + mu D x r • pdir D x r) := by
    have hp : predv D x r = ‖predv D x r‖ • pdir D x r := by
      rw [pdir, hat, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hne x))]
    conv_rhs => enter [1]; rw [hp]
    unfold spin mu
    rw [add_smul, sub_smul, one_smul]
    abel
  have h := quartic_identity (g.A D.φ D.incoming.K) D.incoming.K (g.Q D.φ)
    (g.P D.φ D.incoming.K) (n := d+1) rfl hsym hAP (fun Y => hat (r.1 Y)) hu
    (fun x => spin D V E x r) (fun x => fr D V E x r) (fun x => pdir D x r)
    (fun x => predv D x r) (fun x => mu D x r) (fun _ => rfl) hq
    (fun x => by rw [real_inner_comm]; exact horth x) hb
  unfold energy coarsePart obs pair bmean
  linear_combination h

include hE in
/-- For small z and nonzero coarse directions the conditional remainder is the energy. -/
theorem remainder_eq_energy (W : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (hτ : 0 < D.tests.τ) (hW : ∀ Y, W Y ≠ 0)
    (hz : ∀ x, ‖euclidSite z x‖ ≤ D.tests.τ / 32)
    (hu : ∀ y, ‖spin D V E y (W, fun x => euclidSite z x)‖ = 1) :
    normalizedExtension (fun V' => conditionalRemainder D V E V' z) W =
      energy D V E (W, fun x => euclidSite z x) := by
  have _ := hE
  set r : Amb2 g d := (W, fun x => euclidSite z x) with hr
  let V' : Config g.Y (d+1) := fun Y => unitSpin (W Y) (hW Y)
  have hcut : (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) =
      fun x => euclidSite z x := by
    funext x
    have h : ‖euclidSite z x‖ / D.tests.τ ≤ 1/32 := by
      rw [div_le_iff₀ hτ]
      linarith [hz x]
    rw [cutCoord, D.trunc.one _ h, one_smul]
  have hq : D.q V' (D.localFrame V E V') z = fun y => spin D V E y r := by
    funext y
    unfold ConditionalData.q spinAt
    rw [show cutCoord D.trunc D.tests.τ (euclidSite z y) = euclidSite z y from
      congrFun hcut y]
    unfold spin kap
    rw [sub_smul, one_smul, add_sub_cancel]
    rfl
  have hne (y : g.X) : spin D V E y r ≠ 0 := norm_ne_zero_iff.mp (by rw [hu y]; norm_num)
  let q : Config g.X (d+1) := fun y => unitSpin (spin D V E y r) (hne y)
  have hqc : (fun y => (q y : Amb (d+1))) = fun y => spin D V E y r := by
    funext y
    change hat (spin D V E y r) = _
    rw [hat, hu y, inv_one, one_smul]
  have hext : ∀ f : Config g.X (d+1) → ℝ,
      normalizedExtension f (fun y => spin D V E y r) = f q := by
    intro f
    rw [← hqc]
    exact CompactQuartic.normalizedExtension_coe f q
  have hmean (Y : g.Y) : g.mean D.φ q Y = bmean D V E Y r := by
    unfold Grid.mean bmean
    exact Finset.sum_congr rfl fun y _ => by rw [congrFun hqc y]
  have hK : spinQuadratic D.incoming.K q =
      (∑ x, ∑ y, D.incoming.K x y * inner ℝ (spin D V E x r) (spin D V E y r)) / 2 := by
    unfold spinQuadratic
    simp only [fun y => congrFun hqc y]
  have hrem : normalizedExtension (remainder D.incoming.K D.incoming.U)
      (fun y => spin D V E y r) = D.incoming.U q - spinQuadratic D.incoming.K q :=
    hext _
  have hz0 : g.Wzero D.φ q V' = ∑ Y, ‖hat (r.1 Y) - hat (bmean D V E Y r)‖ ^ 2 / 2 := by
    unfold Grid.Wzero Grid.noiseChord
    exact Finset.sum_congr rfl fun Y _ => by rw [hmean]; rfl
  unfold normalizedExtension
  rw [dite_eq_left hW]
  change conditionalRemainder D V E V' z = _
  change (normalizedExtension (fun q => D.incoming.U q + g.Wzero D.φ q V')
        (D.q V' (D.localFrame V E V') z) +
      D.quad (D.localFrame V E V') (euclidSite z) -
      D.quad (D.localFrame V E V') (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) +
      (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖ ^ 2)) / (2 * D.b)) -
      D.quad (D.localFrame V E V') (euclidSite z) = _
  have hfr : D.quad (D.localFrame V E V') (fun x => euclidSite z x) =
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y *
        inner ℝ (fr D V E x r) (fr D V E y r)) / 2 := rfl
  have hlog : ∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖ ^ 2) =
      ∑ y, area y r :=
    Finset.sum_congr rfl fun x _ => by rw [congrFun hcut x]; rfl
  rw [hq, hext, hlog, hcut, hfr, hz0]
  unfold energy
  rw [hrem, hK]
  ring

end SigmaModel.GradTaylorJetsZero
