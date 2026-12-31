module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Site
import SigmaModel.Proofs.Stiff.FrameTransport.Transport
import SigmaModel.Proofs.Tools.Jet.Composition

/-!
# The explicit quartic terms, for `GradTaylorJetsZero`

P2:L3110–3121.  The observation energy of the centre block minus its quadratic part, and the
kinetic energy of a pair of sites minus that of the transported coordinates, vanish to order
four.  The area logarithm of the centre block has bounded jets.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

/-- The frame is isometric onto the tangent space of the new prediction, and the fine spin is
a unit vector. -/
theorem spin_facts {g : Grid} {d : ℕ} (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (y : g.X) (r : Amb2 g d)
    (hE : ‖D.pred V y‖ = 1 ∧ (∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), E y = e) ∧
      ∀ u, inner ℝ (D.pred V y) (E y u) = 0)
    (h1 : predv D y r ≠ 0) (h2 : 1 + inner ℝ (D.pred V y) (pdir D y r) ≠ 0)
    (h3 : ‖r.2 y‖ ≤ 1) :
    inner ℝ (pdir D y r) (fr D V E y r) = 0 ∧ ‖fr D V E y r‖ = ‖r.2 y‖ ∧
      ‖pdir D y r‖ = 1 ∧ ‖spin D V E y r‖ = 1 := by
  obtain ⟨hT, ⟨iso, hiso⟩, hperp⟩ := hE
  have hT' : ‖pdir D y r‖ = 1 := norm_hat h1
  have horth : inner ℝ (pdir D y r) (fr D V E y r) = 0 :=
    ConditionalFrameTransport.inner_transport_base hT' h2 _
  have hnorm : ‖fr D V E y r‖ = ‖r.2 y‖ := by
    have h := ConditionalFrameTransport.inner_transport_transport hT hT' h2
      (hperp (r.2 y)) (hperp (r.2 y))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have h' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    refine h'.trans ?_
    rw [hiso]
    exact iso.norm_map _
  refine ⟨horth, hnorm, hT', ?_⟩
  have hs : spin D V E y r =
      Real.sqrt (1 - ‖r.2 y‖ ^ 2) • pdir D y r + fr D V E y r := by
    unfold spin kap
    rw [sub_smul, one_smul]
    abel
  have h1' : 0 ≤ 1 - ‖r.2 y‖ ^ 2 := by nlinarith [norm_nonneg (r.2 y)]
  have hsq : ‖spin D V E y r‖ ^ 2 = 1 := by
    rw [hs, norm_add_sq_real, real_inner_smul_left, horth, norm_smul, hT', hnorm, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1']
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

namespace Setup

variable {d : ℕ} {a B κ : ℝ} (S : Setup d a B κ)

theorem continuousAt_predv (y : S.g.X) : ContinuousAt (fun t => predv S.D y (S.path t)) 0 := by
  unfold predv
  refine tendsto_finsetSum _ fun Y _ => ?_
  have hc : ContinuousAt (fun t => (S.path t).1 Y) 0 :=
    ((continuous_apply Y).comp (continuous_fst.comp S.path_continuous)).continuousAt
  have hne : (S.path 0).1 Y ≠ 0 := by
    rw [coarse_zero]
    exact norm_ne_zero_iff.mp (by simp)
  have h : ContinuousAt (fun v : Amb (d+1) => hat v) ((S.path 0).1 Y) := by
    unfold hat
    exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
  exact (h.comp (f := fun t => (S.path t).1 Y) hc).const_smul
    (S.g.P S.D.φ S.D.incoming.K y Y)

/-- Near the base point the frame is a transport to the tangent space of the new prediction
and the fine spin is a unit vector. -/
theorem eventually_spin (y : S.g.X) : ∀ᶠ t in 𝓝 0,
    inner ℝ (pdir S.D y (S.path t)) (fr S.D S.V S.E y (S.path t)) = 0 ∧
    ‖fr S.D S.V S.E y (S.path t)‖ = ‖(S.path t).2 y‖ ∧
    ‖pdir S.D y (S.path t)‖ = 1 ∧ ‖spin S.D S.V S.E y (S.path t)‖ = 1 := by
  have hp := S.continuousAt_predv y
  have hne : predv S.D y (S.path 0) ≠ 0 := by
    rw [predv_zero]
    intro h
    have := S.hpred y
    rw [h, norm_zero] at this
    norm_num at this
  have hdir : ContinuousAt (fun t => pdir S.D y (S.path t)) 0 := by
    unfold pdir hat
    exact (hp.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hp
  have hin : ∀ᶠ t in 𝓝 0, 0 < 1 + inner ℝ (S.D.pred S.V y) (pdir S.D y (S.path t)) := by
    refine (continuousAt_const.add (continuousAt_const.inner hdir)).eventually_const_lt ?_
    change (0 : ℝ) < 1 + inner ℝ (S.D.pred S.V y) (pdir S.D y (S.path 0))
    rw [S.pdir_zero, real_inner_self_eq_norm_sq, S.norm_pred]
    norm_num
  have hz : ∀ᶠ t in 𝓝 0, ‖(S.path t).2 y‖ < 1 := by
    refine (((continuous_apply y).comp
      (continuous_snd.comp S.path_continuous)).norm).continuousAt.eventually_lt_const ?_
    change ‖(S.path 0).2 y‖ < 1
    rw [fine_zero, norm_zero]
    exact zero_lt_one
  filter_upwards [hp.eventually_ne hne, hin, hz] with t h1 h2 h3
  exact spin_facts S.D S.V S.E y (S.path t) (S.hE y) h1 h2.ne' h3.le

end Setup

/-- The kinetic remainder of a pair of sites vanishes to order four. -/
theorem pair_jets (d : ℕ) {a B κ M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hκa : 12 * κ ≤ a) (hM : Mass a M) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (S : Setup d a B κ) (s : ℝ), 0 < s → s ≤ 1 → Chords S s → ∀ (y y' : S.g.X),
      Scaled s 4 (c * S.om (S.g.index y) ^ 181 * S.om (S.g.index y') ^ 60)
        (fun t => pair S.D S.V S.E y y' (S.path t)) := by
  obtain ⟨c, hc, h⟩ := site_jets d ha hB hκ hκa hM
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine ⟨128 * c ^ 3 + 256 * c ^ 4, by positivity, fun S s hs hs1 hch y y' => ?_⟩
  set w := S.om (S.g.index y) with hw
  set w' := S.om (S.g.index y') with hw'
  have hw1 : 1 ≤ w := S.one_le_om hκ _
  have hw1' : 1 ≤ w' := S.one_le_om hκ _
  have hw0 : 0 ≤ w := zero_le_one.trans hw1
  have hw0' : 0 ≤ w' := zero_le_one.trans hw1'
  obtain ⟨D1, T0, mu1, F1, _, _⟩ := h S s hs hs1 hch y
  obtain ⟨D2, T0', mu2, _, _, _⟩ := h S s hs hs1 hch y'
  rw [← hw] at D1 T0 mu1 F1
  rw [← hw'] at D2 T0' mu2
  have hdiff : Scaled s 1 (2 * c * (w ^ 30 * w' ^ 30))
      (fun t => pdir S.D y' (S.path t) - pdir S.D y (S.path t)) := by
    refine ((D2.sub D1).congr (Eventually.of_forall fun t => ?_)).mono ?_
    · exact (sub_sub_sub_cancel_right _ _ _).symm
    · have h1 : w' ^ 30 ≤ w ^ 30 * w' ^ 30 :=
        le_mul_of_one_le_left (pow_nonneg hw0' _) (one_le_pow₀ hw1)
      have h2 : w ^ 30 ≤ w ^ 30 * w' ^ 30 :=
        le_mul_of_one_le_right (pow_nonneg hw0 _) (one_le_pow₀ hw1')
      calc c * w' ^ 30 + c * w ^ 30 ≤ c * (w ^ 30 * w' ^ 30) + c * (w ^ 30 * w' ^ 30) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc0) (mul_le_mul_of_nonneg_left h2 hc0)
        _ = _ := by ring
  have h1 : Scaled s 4 (128 * c ^ 3 * (w ^ 181 * w' ^ 60)) (fun t => mu S.D y' (S.path t) *
      inner ℝ (fr S.D S.V S.E y (S.path t))
        (pdir S.D y' (S.path t) - pdir S.D y (S.path t))) := by
    have h : Scaled s 2 (16 * c ^ 2 * (w ^ 181 * w' ^ 30)) (fun t =>
        inner ℝ (fr S.D S.V S.E y (S.path t))
          (pdir S.D y' (S.path t) - pdir S.D y (S.path t))) :=
      (F1.inner hdiff).mono (le_of_eq (by ring))
    exact (mu2.mul h).mono (le_of_eq (by ring))
  have h2 : Scaled s 4 (512 * c ^ 4 * (w ^ 60 * w' ^ 60)) (fun t =>
      mu S.D y (S.path t) * mu S.D y' (S.path t) *
        inner ℝ (pdir S.D y (S.path t)) (pdir S.D y' (S.path t))) := by
    have hm : Scaled s 4 (8 * c ^ 2 * (w ^ 30 * w' ^ 30))
        (fun t => mu S.D y (S.path t) * mu S.D y' (S.path t)) :=
      (mu1.mul mu2).mono (le_of_eq (by ring))
    have hi : Scaled s 0 (8 * c ^ 2 * (w ^ 30 * w' ^ 30))
        (fun t => inner ℝ (pdir S.D y (S.path t)) (pdir S.D y' (S.path t))) :=
      (T0.inner T0').mono (le_of_eq (by ring))
    exact (hm.mul hi).mono (le_of_eq (by ring))
  have h3 := h1.add (h2.const_smul (1/2 : ℝ))
  refine (h3.congr (Eventually.of_forall fun t => ?_)).mono ?_
  · simp only [pair, smul_eq_mul]
    ring
  have h60 : w ^ 60 * w' ^ 60 ≤ w ^ 181 * w' ^ 60 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 (by norm_num)) (pow_nonneg hw0' _)
  have hc4 : 0 ≤ 256 * c ^ 4 := by positivity
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have h := mul_le_mul_of_nonneg_left h60 hc4
  linear_combination h

/-- The quartic part of the observation energy of the centre block. -/
theorem obs_jets (d : ℕ) {a B κ M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hκa : 12 * κ ≤ a) (hM : Mass a M) : ∃ c0 c : ℝ, 0 < c0 ∧ 0 ≤ c ∧
    ∀ (S : Setup d a B κ) (s : ℝ), 0 < s → s ≤ 1 → Chords S s →
      (∀ y, 0 ≤ S.g.Q S.D.φ S.X y) → ∑ y, S.g.Q S.D.φ S.X y = 1 →
      (∀ Y y, S.g.index y ≠ Y → S.g.Q S.D.φ Y y = 0) → c0 * s ≤ 1/2 →
      Scaled s 4 c (fun t => obs S.D S.V S.E S.X (S.path t)) := by
  obtain ⟨c1, hc1, hsite⟩ := site_jets d ha hB hκ hκa hM
  obtain ⟨ce, hce, hchord⟩ := coarse_chord d a B κ hκ
  have hc10 : 0 ≤ c1 := zero_le_one.trans hc1
  obtain ⟨c, hc, hmean⟩ := mean_obs c1 ce hc10 (zero_le_one.trans hce)
  refine ⟨c1, c, by linarith, hc, fun S s hs hs1 hch hQ0 hQ1 hQs hsm => ?_⟩
  have E0 : Scaled s 0 ce (fun t => hat ((S.path t).1 S.X)) :=
    (hchord S s hs hs1 hch S.X).2
  have hu (y : S.g.X) (hy : S.g.Q S.D.φ S.X y ≠ 0) : Scaled s 1 c1
      (fun t => spin S.D S.V S.E y (S.path t) - hat ((S.path t).1 S.X)) := by
    have h : S.g.index y = S.X := by
      by_contra h
      exact hy (hQs _ _ h)
    have h' := (hsite S s hs hs1 hch y).2.2.2.2.1
    rwa [h, S.om_centre, one_pow, mul_one] at h'
  have hunit : ∀ᶠ t in 𝓝 0, ∀ y, ‖spin S.D S.V S.E y (S.path t)‖ = 1 :=
    eventually_all.mpr fun y => (S.eventually_spin y).mono fun t h => h.2.2.2
  have he1 : ∀ᶠ t in 𝓝 0, ‖hat ((S.path t).1 S.X)‖ = 1 :=
    S.eventually_unit.mono fun t h => h S.X
  have he0 : ‖hat ((S.path 0).1 S.X)‖ = 1 := by
    rw [S.hat_coarse_zero]
    simp
  exact hmean (fun y t => spin S.D S.V S.E y (S.path t)) (fun y => S.g.Q S.D.φ S.X y)
    (m := fun t => bmean S.D S.V S.E S.X (S.path t)) hs hs1 hsm hQ0 hQ1 (fun _ => rfl) E0 hu
    hunit he1 he0

/-- The area logarithm at a site of the centre block has bounded jets. -/
theorem area_jets (d : ℕ) (a B κ : ℝ) (hκ : 0 ≤ κ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (S : Setup d a B κ) (y : S.g.X), S.g.index y = S.X →
      JetAt 3 (fun t => area y (S.path t)) 0 c := by
  have h1 : ∀ y ∈ ({0} : Set ℝ), ContDiffAt ℝ 3 (fun r : ℝ => Real.log (1 - r)) y := by
    rintro y rfl
    exact (contDiffAt_const.sub contDiffAt_id).log (by norm_num)
  obtain ⟨C, hC, hcomp⟩ := Tools.jetAt_comp_compact.{0} 3 isCompact_singleton h1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C * 72 ^ 3, by positivity, fun S y hy => ?_⟩
  have hz : JetAt 3 (fun t => (S.path t).2 y) 0 3 := by
    have h := S.jet_fine hκ y
    rwa [hy, S.om_centre, mul_one] at h
  have hn : JetAt 3 (fun t => inner ℝ ((S.path t).2 y) ((S.path t).2 y)) 0 72 :=
    (hz.inner hz).mono (by norm_num)
  have h := hcomp hn (by
    rw [S.fine_zero, inner_zero_left]
    rfl)
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 72)] at h
  have he : (fun t => area y (S.path t)) =
      (fun r : ℝ => Real.log (1 - r)) ∘
        fun t => inner ℝ ((S.path t).2 y) ((S.path t).2 y) := by
    funext t
    simp only [area, Function.comp_apply, real_inner_self_eq_norm_sq]
  rw [he]
  exact h

end SigmaModel.GradTaylorJetsZero
