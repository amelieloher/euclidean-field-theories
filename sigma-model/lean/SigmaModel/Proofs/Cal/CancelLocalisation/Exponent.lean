module

public import SigmaModel.Proofs.Cal.CancelLocalisation.Bounds
public import SigmaModel.Proofs.JoinCont.Variation.Jet
public import SigmaModel.Proofs.Cal.PinnedOneSite.BoundarySum

/-! # The derivative of the smooth exponent

For `CalCancelFirstDerivative` (P2:L4904–4912): along the coarse line the derivative of the
exponent is centred at the fixed configuration, so that only the free sites and their blocks
contribute, with constants polynomial in the patch. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Compact Stiff Cal
open scoped RealInnerProductSpace Topology

variable {g : Grid} {d : ℕ}

/-- The block weights and means used by the estimates. -/
structure Blocks (g : Grid) (d : ℕ) (F : Frozen g (d + 1)) (N : ℕ) where
  Q_nonneg : ∀ Y x, 0 ≤ g.Q F.φ Y x
  Q_sum : ∀ Y, ∑ x, g.Q F.φ Y x = 1
  mean : ∀ q ∈ (chart F.t.τ : Set (Config g.X (d + 1))), ∀ Y, 1 / 2 < ‖g.mean F.φ q Y‖
  legal : g.Legal
  side : (g.L + 1) ^ 2 = N

variable {F : Frozen g (d + 1)} {B : Finset g.Y} {V' w : g.Y → Amb (d + 1)} {I : Set ℝ}
  {N : ℕ}

/-- The logarithm of the history factor as a function of the joint field. -/
noncomputable def logJoint (F : Frozen g (d + 1)) (z : g.X ⊕ g.Y → Amb (d + 1)) : ℝ :=
  normalizedExtension ((fun r => Real.log (F.Z r)) ∘ splitState) z

private theorem logZ_eq (u : g.X → Amb (d + 1)) (y : g.Y → Amb (d + 1)) :
    logZ F u y = logJoint F (Sum.elim u y) := by
  unfold logZ logJoint normalizedExtension
  split_ifs
  · rfl
  · exact Real.log_zero

private theorem coe_joinState (q : Config g.X (d + 1)) (V : Config g.Y (d + 1)) :
    (fun z => (joinState (q, V) z : Amb (d + 1)))
      = Sum.elim (fun x => (q x : Amb (d + 1))) (fun Y => (V Y : Amb (d + 1))) := by
  funext z
  rcases z with x | Y <;> rfl

private theorem differentiableAt_logJoint (hF : F.Smooth) {q : Config g.X (d + 1)}
    {V : Config g.Y (d + 1)} (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hV : V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1)))) :
    DifferentiableAt ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1))) := by
  set c : g.X ⊕ g.Y → Amb (d + 1) := fun z => (joinState (q, V) z : Amb (d + 1)) with hc
  have hne : ∀ z, c z ≠ 0 := coe_nonzero _
  have hmem : units c hne ∈ splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ)) := by
    rw [show units c hne = joinState (q, V) from units_coe _]
    exact ⟨hq, hV⟩
  have hopen : IsOpen (ambientChart
      (splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ)) : Set (Config (g.X ⊕ g.Y) (d + 1)))) := by
    have : ambientChart (splitState ⁻¹' (chart F.t.τ ×ˢ chart (4 * F.t.τ))
          : Set (Config (g.X ⊕ g.Y) (d + 1)))
        = (fun z x => z (Sum.inl x)) ⁻¹' ambientChart (chart F.t.τ)
          ∩ (fun z Y => z (Sum.inr Y)) ⁻¹' ambientChart (chart (4 * F.t.τ)) := by
      ext z
      constructor
      · rintro ⟨hz, h1, h2⟩
        exact ⟨⟨fun x => hz _, h1⟩, ⟨fun Y => hz _, h2⟩⟩
      · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
        refine ⟨?_, h1', h2'⟩
        rintro (x | Y)
        · exact h1 x
        · exact h2 Y
    rw [this]
    exact ((isOpen_ambientChart_chart _).preimage (by fun_prop)).inter
      ((isOpen_ambientChart_chart _).preimage (by fun_prop))
  have h1 := hF.Z.contDiffAt (hopen.mem_nhds ((mem_ambientChart_iff hne).2 hmem))
  have h2 : ContDiffAt ℝ 1 (fun z => Real.log
      (normalizedExtension (fun r => F.Z (splitState r)) z)) c := by
    refine h1.log ?_
    rw [normalizedExtension_units _ hne]
    exact (hF.Zpos _ hmem).ne'
  have h3 : logJoint F = fun z => Real.log
      (normalizedExtension (fun r => F.Z (splitState r)) z) := by
    funext z
    unfold logJoint normalizedExtension
    split_ifs
    · rfl
    · exact Real.log_zero.symm
  rw [h3]
  exact h2.differentiableAt one_ne_zero

private theorem differentiableAt_energyU (hF : F.Smooth) {q : Config g.X (d + 1)}
    (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1)))) :
    DifferentiableAt ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) := by
  have hne : ∀ x, (q x : Amb (d + 1)) ≠ 0 := coe_nonzero q
  have hmem : (fun x => (q x : Amb (d + 1)))
      ∈ ambientChart (chart F.t.τ : Set (Config g.X (d + 1))) :=
    (mem_ambientChart_iff hne).2 (by rw [show units _ hne = q from units_coe q]; exact hq)
  exact (hF.U.contDiffAt ((isOpen_ambientChart_chart _).mem_nhds hmem)).differentiableAt
    one_ne_zero

/-- The derivative of the exponent along curves of its arguments. -/
private theorem hasDerivAt_exponent (hF : F.Smooth) (K : Blocks g d F N)
    {fp cf : ℝ → g.X → Amb (d + 1)} {yl : ℝ → g.Y → Amb (d + 1)} {σ : Free g B → ℝ → ℝ}
    {k h : g.X → Amb (d + 1)} {y' : g.Y → Amb (d + 1)} {σ' : Free g B → ℝ}
    (hfp : HasDerivAt fp k 0) (hcf : HasDerivAt cf h 0) (hyl : HasDerivAt yl y' 0)
    (hσ : ∀ x, HasDerivAt (σ x) (σ' x) 0)
    (q q₀ : Config g.X (d + 1)) (V : Config g.Y (d + 1))
    (hq : fp 0 = fun x => (q x : Amb (d + 1))) (hq₀ : cf 0 = fun x => (q₀ x : Amb (d + 1)))
    (hV : yl 0 = fun Y => (V Y : Amb (d + 1)))
    (hqc : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hq₀c : q₀ ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hVc : V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1))))
    (hyo : ∀ Y, ⟪(V Y : Amb (d + 1)), y' Y⟫ = 0)
    {Hy Hk : ℝ} (hHy : ∀ Y, ‖y' Y‖ ≤ Hy) (hHk : ∀ x, ‖k x‖ ≤ Hk) (hHk0 : 0 ≤ Hk) :
    ∃ T : ℝ, |T| ≤ B.card * (2 * (Hy + 2 * Hk)) ∧
      HasDerivAt (fun τ => -F.b * (normalizedExtension F.U (fp τ)
            - normalizedExtension F.U (cf τ)
            + ∑ Y ∈ B, ‖hat (yl τ Y) - hat (meanA F (fp τ) Y)‖ ^ 2 / 2
            + F.t.ζ * ∑ x : Free g B, penaltyAt F.t (F.t.kpen * F.t.δ) (σ x τ))
          + logZ F (fp τ) (yl τ) - logZ F (cf τ) (yl τ))
        (-F.b * (fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) k
              - fderiv ℝ (normalizedExtension F.U) (fun x => (q₀ x : Amb (d + 1))) h + T
              + F.t.ζ * ∑ x : Free g B,
                deriv (penaltyAt F.t (F.t.kpen * F.t.δ)) (σ x 0) * σ' x)
          + fderiv ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1))) (Sum.elim k y')
          - fderiv ℝ (logJoint F) (fun z => (joinState (q₀, V) z : Amb (d + 1)))
            (Sum.elim h y')) 0 := by
  have hUq : HasDerivAt (fun τ => normalizedExtension F.U (fp τ))
      (fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) k) 0 := by
    have h1 := (differentiableAt_energyU hF hqc).hasFDerivAt
    rw [← hq] at h1 ⊢
    exact h1.comp_hasDerivAt 0 hfp
  have hU₀ : HasDerivAt (fun τ => normalizedExtension F.U (cf τ))
      (fderiv ℝ (normalizedExtension F.U) (fun x => (q₀ x : Amb (d + 1))) h) 0 := by
    have h1 := (differentiableAt_energyU hF hq₀c).hasFDerivAt
    rw [← hq₀] at h1 ⊢
    exact h1.comp_hasDerivAt 0 hcf
  have hjoin : ∀ (f : ℝ → g.X → Amb (d + 1)) (f' : g.X → Amb (d + 1))
      (p : Config g.X (d + 1)), HasDerivAt f f' 0 → f 0 = (fun x => (p x : Amb (d + 1))) →
      p ∈ (chart F.t.τ : Set (Config g.X (d + 1))) →
      HasDerivAt (fun τ => logZ F (f τ) (yl τ))
        (fderiv ℝ (logJoint F) (fun z => (joinState (p, V) z : Amb (d + 1)))
          (Sum.elim f' y')) 0 := by
    intro f f' p hf hf0 hp
    have hj : HasDerivAt (fun τ => (Sum.elim (f τ) (yl τ) : g.X ⊕ g.Y → Amb (d + 1)))
        (Sum.elim f' y') 0 := by
      refine hasDerivAt_pi.2 fun z => ?_
      rcases z with x | Y
      · exact hasDerivAt_pi.1 hf x
      · exact hasDerivAt_pi.1 hyl Y
    have h0 : (Sum.elim (f 0) (yl 0) : g.X ⊕ g.Y → Amb (d + 1))
        = fun z => (joinState (p, V) z : Amb (d + 1)) := by
      rw [coe_joinState, hf0, hV]
    have h1 := (differentiableAt_logJoint hF hp hVc).hasFDerivAt
    rw [← h0] at h1 ⊢
    have h2 := h1.comp_hasDerivAt 0 hj
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => logZ_eq _ _)
  have hblock : ∀ Y ∈ B, ∃ T : ℝ, |T| ≤ 2 * (Hy + 2 * Hk) ∧ HasDerivAt
      (fun τ => ‖hat (yl τ Y) - hat (meanA F (fp τ) Y)‖ ^ 2 / 2) T 0 := by
    intro Y _
    have hy0 : yl 0 Y = (V Y : Amb (d + 1)) := congrFun hV Y
    have hy1 : ‖yl 0 Y‖ = 1 := by
      rw [hy0]
      exact norm_eq_of_mem_sphere _
    have hy : HasDerivAt (fun τ => hat (yl τ Y)) (y' Y) 0 :=
      hasDerivAt_hat_curve (hasDerivAt_pi.1 hyl Y) hy1 (by rw [hy0]; exact hyo Y)
    have hfx : ∀ x, ∃ v : Amb (d + 1), ‖v‖ ≤ Hk ∧ HasDerivAt (fun τ => hat (fp τ x)) v 0 := by
      intro x
      have h0 : fp 0 x ≠ 0 := by
        rw [hq]
        exact coe_nonzero q x
      have h1 : ‖fp 0 x‖ = 1 := by
        rw [hq]
        exact norm_eq_of_mem_sphere _
      obtain ⟨v, hv, hv2⟩ := JoinContVariationJet.exists_hasDerivAt_normalize
        (hasDerivAt_pi.1 hfp x) h0
      refine ⟨v, ?_, hv⟩
      have h2 : ‖v‖ ^ 2 ≤ ‖k x‖ ^ 2 := by
        rw [hv2, h1, one_pow, one_pow, div_one, div_one]
        exact sub_le_self _ (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' h2 (norm_nonneg _)).2.trans (hHk x)
    choose v hv hvd using hfx
    have hm : HasDerivAt (fun τ => meanA F (fp τ) Y) (∑ x, g.Q F.φ Y x • v x) 0 := by
      unfold meanA
      exact HasDerivAt.fun_sum fun x _ => (hvd x).const_smul (g.Q F.φ Y x)
    have hmv : ‖∑ x, g.Q F.φ Y x • v x‖ ≤ Hk := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun x => g.Q F.φ Y x * Hk) fun x _ => ?_).trans ?_
      · rw [norm_smul, Real.norm_of_nonneg (K.Q_nonneg Y x)]
        exact mul_le_mul_of_nonneg_left (hv x) (K.Q_nonneg Y x)
      · rw [← Finset.sum_mul, K.Q_sum, one_mul]
    have hmean : meanA F (fp 0) Y = g.mean F.φ q Y := by
      rw [hq]
      unfold meanA Grid.mean
      exact Finset.sum_congr rfl fun x _ => by
        rw [hat_of_unit (norm_eq_of_mem_sphere (q x))]
    have hm0 : 1 / 2 < ‖meanA F (fp 0) Y‖ := by
      rw [hmean]
      exact K.mean q hqc Y
    have hm0' : meanA F (fp 0) Y ≠ 0 := by
      rw [← norm_pos_iff]
      linarith
    obtain ⟨u, hu, hu2⟩ := JoinContVariationJet.exists_hasDerivAt_normalize hm hm0'
    have hun : ‖u‖ ≤ 2 * Hk := by
      have h1 : ‖u‖ ^ 2 ≤ (2 * Hk) ^ 2 := by
        rw [hu2]
        refine (sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))).trans ?_
        rw [div_le_iff₀ (pow_pos (norm_pos_iff.2 hm0') 2), ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) (hmv.trans ?_) 2
        have := mul_le_mul_of_nonneg_left hm0.le (show (0 : ℝ) ≤ 2 * Hk by positivity)
        linarith
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have hu' : HasDerivAt (fun τ => hat (meanA F (fp τ) Y)) u 0 := hu
    have h1 := (hy.sub hu').norm_sq.div_const 2
    refine ⟨_, ?_, h1⟩
    have h2 : ‖hat (yl 0 Y) - hat (meanA F (fp 0) Y)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_hat (by rw [← norm_pos_iff, hy1]; exact one_pos), norm_hat hm0']
      norm_num
    have h3 : ‖y' Y - u‖ ≤ Hy + 2 * Hk := (norm_sub_le _ _).trans (add_le_add (hHy Y) hun)
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h2 h3 (norm_nonneg _) zero_le_two)
  choose! T hT hTd using hblock
  refine ⟨∑ Y ∈ B, T Y, ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hT).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hpen : HasDerivAt (fun τ => ∑ x : Free g B,
        penaltyAt F.t (F.t.kpen * F.t.δ) (σ x τ))
      (∑ x : Free g B, deriv (penaltyAt F.t (F.t.kpen * F.t.δ)) (σ x 0) * σ' x) 0 := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have h1 := ((contDiff_penaltyAt F.t (F.t.kpen * F.t.δ)).differentiable one_ne_zero
      (σ x 0)).hasDerivAt
    exact h1.comp 0 (hσ x)
  exact ((((hUq.sub hU₀).add (HasDerivAt.fun_sum hTd)).add
    (hpen.const_mul F.t.ζ)).const_mul (-F.b)).add (hjoin fp k q hfp hq hqc)
    |>.sub (hjoin cf h q₀ hcf hq₀ hq₀c)

/-- One slot of the derivative of the history factor is bounded. -/
private theorem abs_logJoint_le (J : Jets g d F) {q : Config g.X (d + 1)}
    {V : Config g.Y (d + 1)} (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hV : V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1)))) (z : g.X ⊕ g.Y)
    (h : Amb (d + 1)) :
    |fderiv ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1))) (Pi.single z h)|
      ≤ J.CZ * ‖h‖ := by
  refine abs_single_le' _ z h fun v hv => ?_
  have h1 := J.zed (q, V) ⟨hq, hV⟩ z v hv
  rw [jet_one] at h1
  exact h1

/-- The same slot at two configurations differing in the free sites only. -/
private theorem abs_logJoint_sub_le (J : Jets g d F) {q q' : Config g.X (d + 1)}
    {V : Config g.Y (d + 1)} (hq : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hq' : q' ∈ (chart F.t.τ : Set (Config g.X (d + 1))))
    (hV : V ∈ (chart (4 * F.t.τ) : Set (Config g.Y (d + 1))))
    (hqq : ∀ x, g.index x ∉ B → q x = q' x) (z : g.X ⊕ g.Y) (h : Amb (d + 1)) :
    |fderiv ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1))) (Pi.single z h)
        - fderiv ℝ (logJoint F) (fun z => (joinState (q', V) z : Amb (d + 1)))
          (Pi.single z h)|
      ≤ (2 * J.CZ + J.cz * Real.exp J.χ)
        * (∑ Y ∈ B, Real.exp (-J.χ * siteDist (blockLabel g z) Y)) * ‖h‖ := by
  rw [← sub_apply]
  refine abs_single_le' _ z h fun v hv => ?_
  rw [sub_apply]
  have hC : 0 ≤ 2 * J.CZ + J.cz * Real.exp J.χ :=
    add_nonneg (mul_nonneg zero_le_two J.CZ_nonneg)
      (mul_nonneg J.cz_nonneg (Real.exp_nonneg _))
  by_cases hB : B = ∅
  · have : q = q' := funext fun x => hqq x (by rw [hB]; exact Finset.notMem_empty _)
    rw [this, sub_self, abs_zero]
    exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
  obtain ⟨Y, hY, hmin⟩ := B.exists_min_image (fun Y => siteDist (blockLabel g z) Y)
    (Finset.nonempty_iff_ne_empty.2 hB)
  have hsum : Real.exp (-J.χ * siteDist (blockLabel g z) Y)
      ≤ ∑ Y ∈ B, Real.exp (-J.χ * siteDist (blockLabel g z) Y) :=
    Finset.single_le_sum (f := fun Y => Real.exp (-J.χ * siteDist (blockLabel g z) Y))
      (fun _ _ => Real.exp_nonneg _) hY
  have e : logJoint F = normalizedExtension ((fun r => Real.log (F.Z r)) ∘ splitState) := rfl
  rw [e, ← jet_one, ← jet_one]
  by_cases hd : siteDist (blockLabel g z) Y = 0
  · rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero] at hsum
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (J.zed (q, V) ⟨hq, hV⟩ z v hv) (J.zed (q', V) ⟨hq', hV⟩ z v hv)).trans
      ?_
    have h1 : 2 * J.CZ + J.cz * Real.exp J.χ ≤ (2 * J.CZ + J.cz * Real.exp J.χ)
        * ∑ Y ∈ B, Real.exp (-J.χ * siteDist (blockLabel g z) Y) :=
      le_mul_of_one_le_right hC hsum
    have h2 := mul_nonneg J.cz_nonneg (Real.exp_nonneg J.χ)
    linarith
  refine (J.zedLocal (q, V) ⟨hq, hV⟩ (q', V) ⟨hq', hV⟩ z v hv
    (siteDist (blockLabel g z) Y - 1) fun j hj => ?_).trans ?_
  · rcases j with x | Y'
    · refine hqq x fun hx => ?_
      have h1 := hmin _ hx
      have h2 := Bg.PathGeometry.dist_comm (blockLabel g z) (g.index x)
      change siteDist (g.index x) (blockLabel g z) ≤ _ at hj
      rw [Bg.PathGeometry.dist_comm] at hj
      omega
    · rfl
  have h1 : Real.exp (-J.χ * ((siteDist (blockLabel g z) Y - 1 : ℕ) : ℝ))
      = Real.exp J.χ * Real.exp (-J.χ * siteDist (blockLabel g z) Y) := by
    rw [← Real.exp_add, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hd)]
    push_cast
    ring_nf
  rw [h1, ← mul_assoc]
  refine mul_le_mul ?_ hsum (Real.exp_nonneg _) hC
  have := J.CZ_nonneg
  linarith

/-- The constant of the derivative along the coarse line. -/
@[expose] noncomputable def lineConst (J : Jets g d F) (E : ℝ) (N : ℕ) : ℝ :=
  N * (J.A * E) * ((2 * J.CK + J.M' * Real.exp J.κ) * E + (J.CK * E + J.M₀) + J.P)
    + 2 * (1 + 2 * (J.A * E)) + (2 * J.CZ + J.cz * Real.exp J.χ) * E * (N * (J.A * E) + 1)
    + N * J.CZ * (J.A * E)

/-- The constant of the derivative along a free spin. -/
@[expose] noncomputable def spinConst (J : Jets g d F) (E : ℝ) : ℝ :=
  J.CK * E + J.M₀ + 4 + J.P + J.CZ

/-- **The derivative of the exponent along the coarse line.** -/
theorem abs_fderiv_delta_line (hF : F.Smooth) (J : Jets g d F) (K : Blocks g d F N)
    (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I) (hV' : ∀ Y, ‖V' Y‖ = 1)
    (hw : ∀ Y, ⟪V' Y, w Y⟫ = 0) {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ Y, ‖w Y‖ ≤ H)
    {E : ℝ} (hE0 : 0 ≤ E) (hE₁ : ∀ o : g.X, ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E)
    (hE₂ : ∀ o : g.Y, ∑ y, Real.exp (-J.χ * siteDist o y) ≤ E)
    (hS : ∀ x : g.X, ‖deriv (fun s => centre F V' w s x) 0‖ ≤ J.A * E * H)
    (hb : 1 ≤ F.b) (u : Config (Free g B) (d + 1))
    (hin : Inside F B V' w (0, fun x => (u x : Amb (d + 1)))) :
    |fderiv ℝ (delta F B V' w) (0, fun x => (u x : Amb (d + 1))) (1, 0)|
      ≤ lineConst J E N * F.b * B.card * H := by
  set u' : Free g B → Amb (d + 1) := fun x => (u x : Amb (d + 1)) with hu'
  have hu1 : ∀ x, ‖u' x‖ = 1 := fun x => norm_eq_of_mem_sphere (u x)
  have hp : ((0 : ℝ), u') ∈ Dom B (d + 1) I := mem_dom h0 hu1
  have hline0 : line V' w 0 = V' := by
    funext Y
    rw [line, zero_smul, add_zero]
  have hVne : ∀ Y, V' Y ≠ 0 := fun Y => by
    rw [← norm_pos_iff, hV']
    exact one_pos
  set V : Config g.Y (d + 1) := units V' hVne with hV
  have hVc : (fun Y => (V Y : Amb (d + 1))) = V' := by
    funext Y
    exact hat_of_unit (hV' Y)
  have hVL : units (line V' w 0) (L.ne 0 h0) = V := by
    funext Y
    exact Subtype.ext (congrArg hat (congrFun hline0 Y))
  have hgood : F.Good V := hVL ▸ L.good 0 h0
  set q₀ : Config g.X (d + 1) := F.S V with hq₀
  have hcen : ∀ x, centre F V' w 0 x = (q₀ x : Amb (d + 1)) := fun x => by
    rw [centre_eq L h0, hVL]
  have hfill1 : ∀ x, ‖fill F B V' w (0, u') x‖ = 1 := by
    intro x
    unfold fill
    split_ifs
    · exact hu1 _
    · exact norm_centre L h0 x
  have hfne : ∀ x, fill F B V' w (0, u') x ≠ 0 := fill_ne L hp
  set q : Config g.X (d + 1) := units (fill F B V' w (0, u')) hfne with hq
  have hqv : ∀ x, (q x : Amb (d + 1)) = fill F B V' w (0, u') x := fun x =>
    hat_of_unit (hfill1 x)
  have hqc : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))) :=
    (mem_ambientChart_iff hfne).1 hin
  have hq₀c : q₀ ∈ (chart F.t.τ : Set (Config g.X (d + 1))) := by
    refine hgood.2 _ fun x => ?_
    rw [residualChord, sub_self, norm_zero]
    exact mul_nonneg zero_le_two hF.σ_pos.le
  have hqq : ∀ x ∉ freeSites g B, q x = q₀ x := by
    intro x hx
    refine Subtype.ext ?_
    rw [hqv]
    unfold fill
    rw [dite_eq_right hx, hcen]
  set h : g.X → Amb (d + 1) := fun x => deriv (fun s => centre F V' w s x) 0 with hh
  set k : g.X → Amb (d + 1) := fun x => if x ∈ freeSites g B then 0 else h x with hk
  have hhd : ∀ x, HasDerivAt (fun s => centre F V' w s x) (h x) 0 := fun x =>
    ((contDiffAt_centre hF L h0 x).differentiableAt one_ne_zero).hasDerivAt
  have horth : ∀ x, ⟪(q₀ x : Amb (d + 1)), h x⟫ = 0 := by
    intro x
    have h1 := (hhd x).norm_sq
    have h2 : HasDerivAt (fun s => ‖centre F V' w s x‖ ^ 2) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [L.isOpen.mem_nhds h0] with s hs
      rw [norm_centre L hs, one_pow]
    have h3 := h1.unique h2
    rw [hcen] at h3
    linarith
  have hfp : HasDerivAt (fun τ => fill F B V' w (τ, u')) k 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    by_cases hx : x ∈ freeSites g B
    · have e1 : (fun τ => fill F B V' w (τ, u') x) = fun _ => u' ⟨x, hx⟩ := by
        funext τ
        unfold fill
        rw [dite_eq_left hx]
      rw [e1, show k x = 0 from ite_eq_left hx]
      exact hasDerivAt_const _ _
    · have e1 : (fun τ => fill F B V' w (τ, u') x) = fun τ => centre F V' w τ x := by
        funext τ
        unfold fill
        rw [dite_eq_right hx]
      rw [e1, show k x = h x from ite_eq_right hx]
      exact hhd x
  have hcf : HasDerivAt (fun τ => centre F V' w τ) h 0 := hasDerivAt_pi.2 hhd
  have hyl : HasDerivAt (fun τ => line V' w τ) w 0 := by
    refine hasDerivAt_pi.2 fun Y => ?_
    unfold line
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w Y)).const_add (V' Y)
  have hσd : ∀ x : Free g B, HasDerivAt (fun τ => sigma F B V' w x (τ, u'))
      (fderiv ℝ (sigma F B V' w x) (0, u') (1, 0)) 0 := by
    intro x
    have h1 : HasDerivAt (fun τ : ℝ => ((τ : ℝ), u')) ((1 : ℝ), (0 : Free g B → Amb (d + 1)))
        0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    exact ((contDiffAt_sigma hF L hp x).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
  have hKS0 : 0 ≤ J.A * E * H := mul_nonneg (mul_nonneg J.A_nonneg hE0) hH0
  have hkn : ∀ x, ‖k x‖ ≤ J.A * E * H := by
    intro x
    rw [hk]
    dsimp only
    split_ifs
    · rw [norm_zero]
      exact hKS0
    · exact hS x
  obtain ⟨T, hT, hder⟩ := hasDerivAt_exponent (B := B) hF K hfp hcf hyl hσd q q₀ V
    (funext fun x => (hqv x).symm) (funext hcen) (hline0.trans hVc.symm) hqc hq₀c hgood.1
    (fun Y => by rw [congrFun hVc Y]; exact hw Y) hH hkn hKS0
  have h1d : HasDerivAt (fun τ : ℝ => ((τ : ℝ), u')) ((1 : ℝ), (0 : Free g B → Amb (d + 1)))
      0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have h2d := ((contDiffAt_delta hF L hp hin).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1d
  have hD := h2d.unique hder
  rw [hD]
  set DUq := fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) with hDUq
  set DU₀ := fderiv ℝ (normalizedExtension F.U) (fun x => (q₀ x : Amb (d + 1))) with hDU₀
  set DGq := fderiv ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1))) with hDGq
  set DG₀ := fderiv ℝ (logJoint F) (fun z => (joinState (q₀, V) z : Amb (d + 1))) with hDG₀
  set KS := J.A * E * H with hKS
  set M := (freeSites g B).card with hM
  have hMN : (M : ℝ) ≤ N * B.card := by
    have h1 : freeSites g B = B.biUnion g.block := by
      ext x
      simp [freeSites, Grid.block]
    have h2 : M ≤ B.card * N := by
      rw [hM, h1]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => ?_
      exact (CalPinnedBoundarySum.card_block_le g K.legal Y).trans K.side.le
    rw [mul_comm]
    exact_mod_cast h2
  -- the incoming energy
  have hU : |DUq k - DU₀ h|
      ≤ (2 * J.CK + J.M' * Real.exp J.κ) * KS * (M * E) + M * ((J.CK * E + J.M₀) * KS) := by
    have hdec : DUq k - DU₀ h = ∑ x, (DUq (Pi.single x (k x)) - DU₀ (Pi.single x (h x))) := by
      rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, Finset.univ_sum_single,
        Finset.univ_sum_single]
    have hC : 0 ≤ 2 * J.CK + J.M' * Real.exp J.κ :=
      add_nonneg (mul_nonneg zero_le_two J.CK_nonneg)
        (mul_nonneg J.M'_nonneg (Real.exp_nonneg _))
    have hterm : ∀ x, |DUq (Pi.single x (k x)) - DU₀ (Pi.single x (h x))|
        ≤ (2 * J.CK + J.M' * Real.exp J.κ) * KS
            * (∑ y ∈ freeSites g B, Real.exp (-J.κ * siteDist x y))
          + if x ∈ freeSites g B then (J.CK * E + J.M₀) * KS else 0 := by
      intro x
      have hsum : 0 ≤ ∑ y ∈ freeSites g B, Real.exp (-J.κ * siteDist x y) :=
        Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      by_cases hx : x ∈ freeSites g B
      · rw [ite_eq_left hx, show k x = 0 from ite_eq_left hx, Pi.single_zero, map_zero,
          zero_sub, abs_neg]
        have h1 := abs_energy_le hF J hE₁ hq₀c x (horth x)
        have h2 : (J.CK * E + J.M₀) * ‖h x‖ ≤ (J.CK * E + J.M₀) * KS :=
          mul_le_mul_of_nonneg_left (hS x)
            (add_nonneg (mul_nonneg J.CK_nonneg hE0) J.M₀_nonneg)
        have h3 := mul_nonneg (mul_nonneg hC hKS0) hsum
        linarith
      · rw [ite_eq_right hx, add_zero, show k x = h x from ite_eq_right hx]
        have ho : ⟪(q x : Amb (d + 1)), h x⟫ = 0 := by
          rw [hqq x hx]
          exact horth x
        refine (abs_energy_sub_le hF J (freeSites g B) hqc hq₀c hqq hx ho).trans ?_
        rw [mul_right_comm (2 * J.CK + J.M' * Real.exp J.κ) KS]
        exact mul_le_mul_of_nonneg_left (hS x) (mul_nonneg hC hsum)
    rw [hdec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hKS0)) le_rfl
    exact sum_block_le' hE₁
  -- the penalty
  have hP : |F.t.ζ * ∑ x : Free g B, deriv (penaltyAt F.t (F.t.kpen * F.t.δ))
        (sigma F B V' w x (0, u')) * fderiv ℝ (sigma F B V' w x) (0, u') (1, 0)|
      ≤ M * (J.P * KS) := by
    have hcard : Fintype.card (Free g B) = M := Fintype.card_coe _
    have h1 : ∀ x : Free g B, |deriv (penaltyAt F.t (F.t.kpen * F.t.δ))
        (sigma F B V' w x (0, u')) * fderiv ℝ (sigma F B V' w x) (0, u') (1, 0)|
        ≤ J.P * KS := by
      intro x
      rw [abs_mul]
      refine mul_le_mul (J.pen _ ?_) ((abs_fderiv_sigma_line hF L h0 hu1 x).trans (hS x.1))
        (abs_nonneg _) J.P_nonneg
      rw [sigma_apply]
      have h2 : ‖hat (u' x) - centre F V' w 0 x.1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [hat_of_unit (hu1 x), hu1, norm_centre L h0]
        norm_num
      constructor
      · positivity
      · have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
    rw [abs_mul, abs_of_nonneg J.ζ_nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) J.ζ_le).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  -- the history factor
  have hG : |DGq (Sum.elim k w) - DG₀ (Sum.elim h w)|
      ≤ (2 * J.CZ + J.cz * Real.exp J.χ) * E * B.card * (N * KS + H) + M * (J.CZ * KS) := by
    set C := 2 * J.CZ + J.cz * Real.exp J.χ with hC
    have hC0 : 0 ≤ C := add_nonneg (mul_nonneg zero_le_two J.CZ_nonneg)
      (mul_nonneg J.cz_nonneg (Real.exp_nonneg _))
    set f : g.Y → ℝ := fun y => ∑ Y ∈ B, Real.exp (-J.χ * siteDist y Y) with hf
    have hf0 : ∀ y, 0 ≤ f y := fun y => Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have hdec : DGq (Sum.elim k w) - DG₀ (Sum.elim h w)
        = ∑ z, (DGq (Pi.single z (Sum.elim k w z)) - DG₀ (Pi.single z (Sum.elim h w z))) := by
      rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, Finset.univ_sum_single,
        Finset.univ_sum_single]
    have hidx : ∀ x, g.index x ∉ B → q x = q₀ x := fun x hx =>
      hqq x (by simpa [freeSites] using hx)
    have hX : ∀ x, |DGq (Pi.single (Sum.inl x) (k x)) - DG₀ (Pi.single (Sum.inl x) (h x))|
        ≤ C * KS * f (g.index x) + if x ∈ freeSites g B then J.CZ * KS else 0 := by
      intro x
      by_cases hx : x ∈ freeSites g B
      · rw [ite_eq_left hx, show k x = 0 from ite_eq_left hx, Pi.single_zero, map_zero,
          zero_sub, abs_neg]
        have h1 := abs_logJoint_le J hq₀c hgood.1 (Sum.inl x) (h x)
        have h2 : J.CZ * ‖h x‖ ≤ J.CZ * KS := mul_le_mul_of_nonneg_left (hS x) J.CZ_nonneg
        have h3 := mul_nonneg (mul_nonneg hC0 hKS0) (hf0 (g.index x))
        linarith
      · rw [ite_eq_right hx, add_zero, show k x = h x from ite_eq_right hx]
        refine (abs_logJoint_sub_le (B := B) J hqc hq₀c hgood.1 hidx (Sum.inl x) (h x)).trans ?_
        rw [mul_right_comm C KS]
        exact mul_le_mul_of_nonneg_left (hS x) (mul_nonneg hC0 (hf0 _))
    have hY : ∀ Y, |DGq (Pi.single (Sum.inr Y) (w Y)) - DG₀ (Pi.single (Sum.inr Y) (w Y))|
        ≤ C * H * f Y := by
      intro Y
      refine (abs_logJoint_sub_le (B := B) J hqc hq₀c hgood.1 hidx (Sum.inr Y) (w Y)).trans ?_
      rw [mul_right_comm C H]
      exact mul_le_mul_of_nonneg_left (hH Y) (mul_nonneg hC0 (hf0 _))
    have hfY : ∑ y, f y ≤ B.card * E := sum_block_le' hE₂
    have hfX : ∑ x : g.X, f (g.index x) ≤ N * (B.card * E) := by
      refine (CalPinnedBoundarySum.sum_index_le g K.legal f hf0).trans ?_
      have h1 : ((g.L : ℝ) + 1) ^ 2 = N := by exact_mod_cast K.side
      rw [h1]
      exact mul_le_mul_of_nonneg_left hfY (Nat.cast_nonneg _)
    rw [hdec, Fintype.sum_sum_type]
    refine (abs_add_le _ _).trans ?_
    have h1 := (Finset.abs_sum_le_sum_abs (fun x => DGq (Pi.single (Sum.inl x) (k x))
      - DG₀ (Pi.single (Sum.inl x) (h x))) Finset.univ).trans (Finset.sum_le_sum fun x _ => hX x)
    have h2 := (Finset.abs_sum_le_sum_abs (fun Y => DGq (Pi.single (Sum.inr Y) (w Y))
      - DG₀ (Pi.single (Sum.inr Y) (w Y))) Finset.univ).trans (Finset.sum_le_sum fun Y _ => hY Y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at h1
    rw [← Finset.mul_sum] at h2
    have h3 := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hfX (mul_nonneg hC0 hKS0)) le_rfl)
    have h4 := h2.trans (mul_le_mul_of_nonneg_left hfY (mul_nonneg hC0 hH0))
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring
  -- assembly
  have hb0 : 0 ≤ F.b := zero_le_one.trans hb
  have hstep : |(-F.b) * (DUq k - DU₀ h + T + F.t.ζ * ∑ x : Free g B,
        deriv (penaltyAt F.t (F.t.kpen * F.t.δ)) (sigma F B V' w x (0, u'))
          * fderiv ℝ (sigma F B V' w x) (0, u') (1, 0))
        + DGq (Sum.elim k w) - DG₀ (Sum.elim h w)|
      ≤ F.b * ((2 * J.CK + J.M' * Real.exp J.κ) * KS * (M * E) + M * ((J.CK * E + J.M₀) * KS)
          + B.card * (2 * (H + 2 * KS)) + M * (J.P * KS))
        + ((2 * J.CZ + J.cz * Real.exp J.χ) * E * B.card * (N * KS + H) + M * (J.CZ * KS)) := by
    rw [add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ hG)
    rw [abs_mul, abs_neg, abs_of_nonneg hb0]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hU hT)) hP)) hb0
  refine hstep.trans ?_
  have hC1 : 0 ≤ 2 * J.CK + J.M' * Real.exp J.κ :=
    add_nonneg (mul_nonneg zero_le_two J.CK_nonneg)
      (mul_nonneg J.M'_nonneg (Real.exp_nonneg _))
  have hC2 : 0 ≤ J.CK * E + J.M₀ := add_nonneg (mul_nonneg J.CK_nonneg hE0) J.M₀_nonneg
  have hC3 : 0 ≤ 2 * J.CZ + J.cz * Real.exp J.χ := add_nonneg
    (mul_nonneg zero_le_two J.CZ_nonneg) (mul_nonneg J.cz_nonneg (Real.exp_nonneg _))
  have hM1 : (2 * J.CK + J.M' * Real.exp J.κ) * KS * (M * E) + M * ((J.CK * E + J.M₀) * KS)
        + M * (J.P * KS)
      ≤ N * B.card * (KS * ((2 * J.CK + J.M' * Real.exp J.κ) * E + (J.CK * E + J.M₀) + J.P)) := by
    refine le_of_eq_of_le (show _ = (M : ℝ) * (KS * ((2 * J.CK + J.M' * Real.exp J.κ) * E
      + (J.CK * E + J.M₀) + J.P)) by ring) ?_
    exact mul_le_mul_of_nonneg_right hMN
      (mul_nonneg hKS0 (add_nonneg (add_nonneg (mul_nonneg hC1 hE0) hC2) J.P_nonneg))
  have hM2 : (M : ℝ) * (J.CZ * KS) ≤ N * B.card * (J.CZ * KS) :=
    mul_le_mul_of_nonneg_right hMN (mul_nonneg J.CZ_nonneg hKS0)
  have h1 := mul_le_mul_of_nonneg_left hM1 hb0
  have h2 : (2 * J.CZ + J.cz * Real.exp J.χ) * E * B.card * (N * KS + H)
        + N * B.card * (J.CZ * KS)
      ≤ F.b * ((2 * J.CZ + J.cz * Real.exp J.χ) * E * B.card * (N * KS + H)
        + N * B.card * (J.CZ * KS)) := by
    refine le_mul_of_one_le_left (add_nonneg ?_ ?_) hb
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC3 hE0) (Nat.cast_nonneg _))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hKS0) hH0)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg J.CZ_nonneg hKS0)
  have e : lineConst J E N * F.b * B.card * H
      = F.b * (N * B.card * (KS * ((2 * J.CK + J.M' * Real.exp J.κ) * E + (J.CK * E + J.M₀)
            + J.P)) + B.card * (2 * (H + 2 * KS)))
        + F.b * ((2 * J.CZ + J.cz * Real.exp J.χ) * E * B.card * (N * KS + H)
          + N * B.card * (J.CZ * KS)) := by
    rw [hKS]
    unfold lineConst
    ring
  rw [e]
  linear_combination h1 + h2 + hM2

/-- **The derivative of the exponent along one free spin.** -/
theorem abs_fderiv_delta_spin (hF : F.Smooth) (J : Jets g d F) (K : Blocks g d F N)
    (L : GoodLine F V' w I) (h0 : (0 : ℝ) ∈ I) (hV' : ∀ Y, ‖V' Y‖ = 1)
    {E : ℝ} (hE0 : 0 ≤ E) (hE₁ : ∀ o : g.X, ∑ y, Real.exp (-J.κ * siteDist o y) ≤ E)
    (hb : 1 ≤ F.b) (u : Config (Free g B) (d + 1))
    (hin : Inside F B V' w (0, fun x => (u x : Amb (d + 1))))
    (x₀ : Free g B) (X : Amb (d + 1)) (hXn : ‖X‖ ≤ 1) (hXo : ⟪(u x₀ : Amb (d + 1)), X⟫ = 0) :
    |fderiv ℝ (delta F B V' w) (0, fun x => (u x : Amb (d + 1))) (0, Pi.single x₀ X)|
      ≤ spinConst J E * F.b * (B.card + 1) := by
  set u' : Free g B → Amb (d + 1) := fun x => (u x : Amb (d + 1)) with hu'
  have hu1 : ∀ x, ‖u' x‖ = 1 := fun x => norm_eq_of_mem_sphere (u x)
  have hp : ((0 : ℝ), u') ∈ Dom B (d + 1) I := mem_dom h0 hu1
  have hline0 : line V' w 0 = V' := by
    funext Y
    rw [line, zero_smul, add_zero]
  have hVne : ∀ Y, V' Y ≠ 0 := fun Y => by
    rw [← norm_pos_iff, hV']
    exact one_pos
  set V : Config g.Y (d + 1) := units V' hVne with hV
  have hVc : (fun Y => (V Y : Amb (d + 1))) = V' := by
    funext Y
    exact hat_of_unit (hV' Y)
  have hVL : units (line V' w 0) (L.ne 0 h0) = V := by
    funext Y
    exact Subtype.ext (congrArg hat (congrFun hline0 Y))
  have hgood : F.Good V := hVL ▸ L.good 0 h0
  set q₀ : Config g.X (d + 1) := F.S V with hq₀
  have hcen : ∀ x, centre F V' w 0 x = (q₀ x : Amb (d + 1)) := fun x => by
    rw [centre_eq L h0, hVL]
  have hfill1 : ∀ x, ‖fill F B V' w (0, u') x‖ = 1 := by
    intro x
    unfold fill
    split_ifs
    · exact hu1 _
    · exact norm_centre L h0 x
  have hfne : ∀ x, fill F B V' w (0, u') x ≠ 0 := fill_ne L hp
  set q : Config g.X (d + 1) := units (fill F B V' w (0, u')) hfne with hq
  have hqv : ∀ x, (q x : Amb (d + 1)) = fill F B V' w (0, u') x := fun x =>
    hat_of_unit (hfill1 x)
  have hqc : q ∈ (chart F.t.τ : Set (Config g.X (d + 1))) :=
    (mem_ambientChart_iff hfne).1 hin
  have hq₀c : q₀ ∈ (chart F.t.τ : Set (Config g.X (d + 1))) := by
    refine hgood.2 _ fun x => ?_
    rw [residualChord, sub_self, norm_zero]
    exact mul_nonneg zero_le_two hF.σ_pos.le
  set k : g.X → Amb (d + 1) := Pi.single x₀.1 X with hk
  set v : Free g B → Amb (d + 1) := Pi.single x₀ X with hv
  have hfp : HasDerivAt (fun τ : ℝ => fill F B V' w (0, u' + τ • v)) k 0 := by
    refine hasDerivAt_pi.2 fun x => ?_
    by_cases hx : x ∈ freeSites g B
    · have e1 : (fun τ : ℝ => fill F B V' w (0, u' + τ • v) x)
          = fun τ => u' ⟨x, hx⟩ + τ • v ⟨x, hx⟩ := by
        funext τ
        unfold fill
        rw [dite_eq_left hx]
        rfl
      have e2 : k x = v ⟨x, hx⟩ := by
        by_cases h : (⟨x, hx⟩ : Free g B) = x₀
        · have h' : x = x₀.1 := congrArg Subtype.val h
          rw [hk, hv, h, h', Pi.single_eq_same, Pi.single_eq_same]
        · have h' : x ≠ x₀.1 := fun hc => h (Subtype.ext hc)
          rw [hk, hv, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
      rw [e1, e2]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v ⟨x, hx⟩)).const_add (u' ⟨x, hx⟩)
    · have e1 : (fun τ : ℝ => fill F B V' w (0, u' + τ • v) x)
          = fun _ => centre F V' w 0 x := by
        funext τ
        unfold fill
        rw [dite_eq_right hx]
      have e2 : k x = 0 := Pi.single_eq_of_ne (fun hc => hx (by rw [hc]; exact x₀.2)) _
      rw [e1, e2]
      exact hasDerivAt_const _ _
  have hline : HasDerivAt (fun τ : ℝ => ((0 : ℝ), u' + τ • v)) ((0 : ℝ), v) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u'
  have h00 : u' + (0 : ℝ) • v = u' := by rw [zero_smul, add_zero]
  have hσd : ∀ x : Free g B, HasDerivAt (fun τ : ℝ => sigma F B V' w x (0, u' + τ • v))
      (fderiv ℝ (sigma F B V' w x) (0, u') (0, v)) 0 := by
    intro x
    have h1 : HasFDerivAt (sigma F B V' w x) (fderiv ℝ (sigma F B V' w x) (0, u'))
        ((0 : ℝ), u' + (0 : ℝ) • v) := by
      rw [h00]
      exact ((contDiffAt_sigma hF L hp x).differentiableAt one_ne_zero).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hkn : ∀ x, ‖k x‖ ≤ 1 := by
    intro x
    by_cases h : x = x₀.1
    · rw [hk, h, Pi.single_eq_same]
      exact hXn
    · rw [hk, Pi.single_eq_of_ne h, norm_zero]
      exact zero_le_one
  obtain ⟨T, hT, hder⟩ := hasDerivAt_exponent (B := B) hF K (fp := fun τ : ℝ =>
      fill F B V' w (0, u' + τ • v)) (cf := fun _ => centre F V' w 0) (yl := fun _ => V')
    (σ := fun x τ => sigma F B V' w x (0, u' + τ • v)) (k := k) (h := 0) (y' := 0) hfp
    (hasDerivAt_const _ _) (hasDerivAt_const _ _) hσd q q₀ V
    (by
      rw [h00]
      exact funext fun x => (hqv x).symm)
    (funext hcen) hVc.symm hqc hq₀c hgood.1 (fun Y => inner_zero_right _)
    (Hy := 0) (Hk := 1) (fun _ => (norm_zero).le) hkn zero_le_one
  have h1d : HasFDerivAt (delta F B V' w) (fderiv ℝ (delta F B V' w) (0, u'))
      ((0 : ℝ), u' + (0 : ℝ) • v) := by
    rw [h00]
    exact ((contDiffAt_delta hF L hp hin).differentiableAt one_ne_zero).hasFDerivAt
  have h2d := h1d.comp_hasDerivAt (0 : ℝ) hline
  have hD := h2d.unique (hder.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
    change delta F B V' w (0, u' + τ • v) = _
    unfold delta energy
    rw [hline0]))
  rw [hD]
  simp only [h00, map_zero, sub_zero, Sum.elim_zero_zero]
  have hone : (Sum.elim k (0 : g.Y → Amb (d + 1)) : g.X ⊕ g.Y → Amb (d + 1))
      = Pi.single (Sum.inl x₀.1) X := by
    funext z
    rcases z with x | Y
    · by_cases h : x = x₀.1
      · subst h
        rw [Sum.elim_inl, hk, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Sum.elim_inl, hk, Pi.single_eq_of_ne h,
          Pi.single_eq_of_ne (fun hc => h (Sum.inl_injective hc))]
    · rw [Sum.elim_inr, Pi.single_eq_of_ne Sum.inr_ne_inl]
      rfl
  rw [hone]
  have hox : ⟪(q x₀.1 : Amb (d + 1)), X⟫ = 0 := by
    have e1 : (q x₀.1 : Amb (d + 1)) = (u x₀ : Amb (d + 1)) := by
      rw [hqv]
      unfold fill
      rw [dite_eq_left x₀.2]
    rw [e1]
    exact hXo
  have hU : |fderiv ℝ (normalizedExtension F.U) (fun x => (q x : Amb (d + 1))) k|
      ≤ J.CK * E + J.M₀ := by
    refine (abs_energy_le hF J hE₁ hqc x₀.1 hox).trans ?_
    exact mul_le_of_le_one_right (add_nonneg (mul_nonneg J.CK_nonneg hE0) J.M₀_nonneg) hXn
  have hP : |F.t.ζ * ∑ x : Free g B, deriv (penaltyAt F.t (F.t.kpen * F.t.δ))
        (sigma F B V' w x (0, u')) * fderiv ℝ (sigma F B V' w x) (0, u') (0, v)| ≤ J.P := by
    rw [Finset.sum_eq_single x₀]
    · rw [abs_mul, abs_of_nonneg J.ζ_nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) J.ζ_le).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (J.pen _ ?_)
      · rw [hv, fderiv_sigma_spin hF L h0 hu1 x₀ x₀ hXo, ite_eq_left rfl, abs_neg]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_centre L h0, one_mul]
        exact hXn
      · rw [sigma_apply]
        have h2 : ‖hat (u' x₀) - centre F V' w 0 x₀.1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [hat_of_unit (hu1 x₀), hu1, norm_centre L h0]
          norm_num
        constructor
        · positivity
        · have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          linarith
    · intro x _ hx
      rw [hv, fderiv_sigma_spin hF L h0 hu1 x x₀ hXo, ite_eq_right hx, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hG : |fderiv ℝ (logJoint F) (fun z => (joinState (q, V) z : Amb (d + 1)))
      (Pi.single (Sum.inl x₀.1) X)| ≤ J.CZ :=
    (abs_logJoint_le J hqc hgood.1 _ X).trans (mul_le_of_le_one_right J.CZ_nonneg hXn)
  have hT' : |T| ≤ 4 * B.card := hT.trans (le_of_eq (by ring))
  have hb0 : 0 ≤ F.b := zero_le_one.trans hb
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg hb0]
  have h1 := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hU hT')) hP)) hb0
  refine (add_le_add h1 hG).trans ?_
  have hn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hC : 0 ≤ J.CK * E + J.M₀ := add_nonneg (mul_nonneg J.CK_nonneg hE0) J.M₀_nonneg
  have h2 : J.CZ ≤ F.b * ((B.card + 1) * J.CZ) :=
    (le_mul_of_one_le_left J.CZ_nonneg (le_add_of_nonneg_left hn)).trans
      (le_mul_of_one_le_left (mul_nonneg (add_nonneg hn zero_le_one) J.CZ_nonneg) hb)
  have h3 : J.CK * E + J.M₀ + 4 * B.card + J.P
      ≤ (B.card + 1) * (J.CK * E + J.M₀ + 4 + J.P) := by
    have := mul_nonneg hn (add_nonneg hC J.P_nonneg)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hb0
  unfold spinConst
  linear_combination h2 + h4

end SigmaModel.CalCancelFirstDerivative
