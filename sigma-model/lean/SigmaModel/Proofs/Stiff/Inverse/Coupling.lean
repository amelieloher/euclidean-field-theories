module

public import SigmaModel.Proofs.Stiff.Inverse.Pair
public import SigmaModel.Proofs.Stiff.Inverse.Readout

/-!
# ConditionalInverse: assembling the coordinate and velocity estimates on one law
P2:L2507–2515 and P2:L2566–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}

@[expose] def velocitySource (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (m : Option ℕ) (v : Variation g d) :
    EuclidCoords g.X d → EuclidCoords g.X d :=
  euclidGrad (D.variationW V E m v)

/-- Force, Hessian and source estimates needed on a genuine coupling of the two laws. -/
structure CouplingEstimates (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (m : ℕ) (r CE : ℝ) (Q : g.X → g.X → ℝ)
    (S₀ : ℝ) (C η ε : ℝ≥0 → ℝ) where
  force : ∀ p : ℝ≥0, 2 ≤ p → ∀ x, euclidLp (euclidLaw D.b (D.WM V E m)) p
    (fun z => euclidSite (euclidGrad (D.WM V E m - D.W V E) z) x) ≤ η p / S₀
  response : ∀ (v : Variation g d), v.Valid D V E CE r →
    (∀ n : Option ℕ, (n = none ∨ n = some m) → ∀ c,
      Bg.HasPolynomialJets (fun z => velocitySource D V E n v z c)) ∧
    (∀ p : ℝ≥0, 2 ≤ p → ∀ x, euclidLp (euclidLaw D.b (D.W V E)) p
      (fun z => euclidSite (velocitySource D V E none v z) x) ≤ C p * D.H r v.w x)
  difference : ∀ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
    Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E m)) ν →
    (∀ p : ℝ≥0, 2 ≤ p → ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ η p) →
    (∀ p : ℝ≥0, 2 ≤ p → ∀ x y,
      euclidLp ν p (fun t => euclidHessianBlock (D.WM V E m) t.2 x y -
        euclidHessianBlock (D.W V E) t.1 x y) ≤ ε p * Q x y) ∧
    ∀ (v : Variation g d), v.Valid D V E CE r →
      ∀ p : ℝ≥0, 2 ≤ p → ∀ x, euclidLp ν p
        (fun z => euclidSite (velocitySource D V E (some m) v z.2 -
          velocitySource D V E none v z.1) x) ≤ ε p * D.H r v.w x

section Pair

variable [PseudoMetricSpace g.X]
variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
variable {m : ℕ} {r CE S₀ : ℝ} {Q : g.X → g.X → ℝ} {C η ε : ℝ≥0 → ℝ}
variable {γ a B : ℝ} {H J : g.X → g.X → ℝ}

/-- All coordinate error moments use the same stationary pair. -/
theorem coordinate_moments (P : GibbsPair D.b (D.W V E) (D.WM V E m))
    (h : CouplingEstimates D V E m r CE Q S₀ C η ε) (hb : 0 < D.b)
    (hW : EuclidPotential (D.W V E) γ) (hM : EuclidPotential (D.WM V E m) γ)
    (hH : EuclidRange (D.W V E) H a B) (hS₀ : 0 < S₀)
    (hK : ∀ x : g.X, ∑ y, euclidKernel γ a B x y ≤ S₀)
    (hη : ∀ p, 0 ≤ η p) (p : ℝ≥0) (hp : 2 ≤ p) (x : g.X) :
    MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) P.measure ∧
      euclidLp P.measure p (fun z => euclidSite (z.2-z.1) x) ≤ η p := by
  obtain ⟨hm, hle⟩ := P.coordinate_bound hb hW hM hH (div_nonneg (hη p) hS₀.le)
    hK p hp (h.force p hp) x
  exact ⟨hm, hle.trans_eq (mul_div_cancel₀ _ hS₀.ne')⟩

/-- The two weak sources have one response each, simultaneously for all finite moments. -/
theorem response_moments (P : GibbsPair D.b (D.W V E) (D.WM V E m))
    (h : CouplingEstimates D V E m r CE Q S₀ C η ε) (hb : 0 < D.b)
    (hW : EuclidPotential (D.W V E) γ) (hM : EuclidPotential (D.WM V E m) γ)
    (hH : EuclidRange (D.W V E) H a B) (hJ : EuclidRange (D.WM V E m) J a B)
    (hS₀ : 0 < S₀) (hK₀ : ∀ x : g.X, ∑ y, euclidKernel γ a B x y ≤ S₀)
    (hC : ∀ p, 0 ≤ C p) (hη : ∀ p, 0 ≤ η p) (hε : ∀ p, 0 ≤ ε p)
    {S₁ T : ℝ} (hS₁ : 0 ≤ S₁) (hT : 0 ≤ T)
    (hQ : ∀ y z, 0 ≤ Q y z)
    (v : Variation g d) (hv : v.Valid D V E CE r)
    (hK : ∀ x, ∑ y, euclidKernel γ a B x y * D.H r v.w y ≤ S₁ * D.H r v.w x)
    (hQH : ∀ x, ∑ y, Q x y * D.H r v.w y ≤ T * D.H r v.w x) :
    ∃ u du u' du',
      EuclidSolves (j := 1) D.b (D.W V E) (fun z A => velocitySource D V E none v z (A 0)) u du ∧
      EuclidSolves (j := 1) D.b (D.WM V E m)
        (fun z A => velocitySource D V E (some m) v z (A 0)) u' du' ∧
      ∀ (p : ℝ≥0), 2 ≤ p → ∀ x,
        let U : EuclidCoords g.X d → EuclidCoords g.X d := fun z c => u z (fun _ => c)
        let U' : EuclidCoords g.X d → EuclidCoords g.X d := fun z c => u' z (fun _ => c)
        (MemLp (fun z => euclidSite (U z) x) (p : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) p (fun z => euclidSite (U z) x) ≤
          C p * S₁ * D.H r v.w x) ∧
        MemLp (fun z => euclidSite (U' z) x) (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E m)) ∧
        (MemLp (fun z => euclidSite (U' z.2-U z.1) x) (p : ℝ≥0∞) P.measure ∧
          euclidLp P.measure p (fun z => euclidSite (U' z.2-U z.1) x) ≤
            (S₁ + C (2*p) * S₁^2 * T) * (ε p + ε (2*p)) * D.H r v.w x) := by
  let f := velocitySource D V E none v
  let f' := velocitySource D V E (some m) v
  obtain ⟨hreg, hsource⟩ := h.response v hv
  have hf := hreg none (Or.inl rfl)
  have hf' := hreg (some m) (Or.inr rfl)
  obtain ⟨u, du, _, hu, hLp⟩ := vector_inverse hb hW hH f hf
  obtain ⟨u', du', _, hu', hLp'⟩ := vector_inverse hb hM hJ f' hf'
  have hmom := coordinate_moments P h hb hW hM hH hS₀ hK₀ hη
  obtain ⟨hdH, hdF⟩ := h.difference P.measure P.coupling hmom
  refine ⟨u, du, u', du', hu, hu', ?_⟩
  intro p hp x
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₂ : 2 ≤ 2*p := by exact_mod_cast (show (2 : ℝ) ≤ 2*(p : ℝ) by linarith)
  have hW₁ := hLp p hp x
  refine ⟨⟨hW₁.1, hW₁.2.trans ?_⟩, (hLp' p hp x).1, ?_⟩
  · calc
      _ ≤ ∑ y, euclidKernel γ a B x y * (C p * D.H r v.w y) := by
        apply Finset.sum_le_sum
        intro y _
        have hγ := hW.1
        exact mul_le_mul_of_nonneg_left (hsource p hp y) (by unfold euclidKernel; positivity)
      _ = C p * ∑ y, euclidKernel γ a B x y * D.H r v.w y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK x) (hC p)
  · exact P.response_bound hb hW hM hH hJ f f' hf hf' u u' du du' hu hu' p hp
      (D.H r v.w) Q hS₁ hT (hC (2*p)) (add_nonneg (hε p) (hε (2*p))) hQ hK hQH
      (hsource (2*p) hp₂)
      (fun y => (hdF v hv p hp y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hε (2*p)))
          (Finset.sum_nonneg fun _ _ => by positivity)))
      (fun y z => (hdH (2*p) hp₂ y z).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hε p)) (hQ y z))) x

omit [PseudoMetricSpace g.X] in
/-- Coupled responses transported through one site of the truncated spin chart. -/
theorem readout_moments (P : GibbsPair D.b (D.W V E) (D.WM V E m))
    (p : ℝ≥0) (hp : 2 ≤ p) (x : g.X) (v : Variation g d)
    (u u' : EuclidCoords g.X d → EuclidTensor g.X d 1) {L G : ℝ≥0}
    (R : VelocityChart (Amb d) (Amb (d+1)) L G)
    (hread : ∀ t z, D.velocity V E v t z x =
      R.direct (euclidSite z x) - R.diff (euclidSite z x)
        (euclidSite (fun c => t z (fun _ => c)) x))
    (hμ : IsProbabilityMeasure (euclidLaw D.b (D.W V E)))
    (A : ℝ≥0 → ℝ)
    (hU : ∀ t : ℝ≥0, 2 ≤ t →
      let U := fun z => euclidSite (fun c => u z (fun _ => c)) x
      MemLp U (t : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
        euclidLp (euclidLaw D.b (D.W V E)) t U ≤ A t)
    (hU' : MemLp (fun z => euclidSite (fun c => u' z (fun _ => c)) x)
      (p : ℝ≥0∞) (euclidLaw D.b (D.WM V E m)))
    {Δ : ℝ}
    (hΔ : MemLp (fun z => euclidSite ((fun c => u' z.2 (fun _ => c)) -
        (fun c => u z.1 (fun _ => c))) x) (p : ℝ≥0∞) P.measure ∧
      euclidLp P.measure p (fun z => euclidSite ((fun c => u' z.2 (fun _ => c)) -
        (fun c => u z.1 (fun _ => c))) x) ≤ Δ)
    (hcoord : ∀ t : ℝ≥0, 2 ≤ t →
      MemLp (fun z => euclidSite (z.2-z.1) x) (t : ℝ≥0∞) P.measure ∧
        euclidLp P.measure t (fun z => euclidSite (z.2-z.1) x) ≤ ε t) :
    (MemLp (fun z => D.velocity V E v u z x) (p : ℝ≥0∞) (euclidLaw D.b (D.W V E)) ∧
      euclidLp (euclidLaw D.b (D.W V E)) p (fun z => D.velocity V E v u z x) ≤ G + L * A p) ∧
    (MemLp (fun z => D.velocity V E v u' z.2 x - D.velocity V E v u z.1 x) (p : ℝ≥0∞) P.measure ∧
      euclidLp P.measure p (fun z => D.velocity V E v u' z.2 x - D.velocity V E v u z.1 x) ≤
        G * ε p + L * Δ + L * (ε (2*p) * A (2*p))) := by
  let _ := hμ
  let S := EuclidCoords g.X d
  let Z : S → Amb d := fun z => euclidSite z x
  let U : S → Amb d := fun z => euclidSite (fun c => u z (fun _ => c)) x
  let U' : S → Amb d := fun z => euclidSite (fun c => u' z (fun _ => c)) x
  let z : S × S → Amb d := Z ∘ Prod.fst
  let z' : S × S → Amb d := Z ∘ Prod.snd
  let q : S × S → Amb d := U ∘ Prod.fst
  let q' : S × S → Amb d := U' ∘ Prod.snd
  have hZ : Measurable Z := (EuclidPair.site_continuous x).measurable
  have hp₁ : (1 : ℝ≥0) ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₂ : 2 ≤ 2*p := by exact_mod_cast (show (2 : ℝ) ≤ 2*(p : ℝ) by linarith)
  have hq := EuclidPair.pullback_moment measurable_fst P.coupling.1 (hU (2*p) hp₂).1
  have hq' := EuclidPair.pullback_moment measurable_snd P.coupling.2 hU'
  have hzq : (fun t : S × S => euclidSite (t.2-t.1) x) = z' - z := by
    funext t
    exact EuclidPair.site_sub _ _ _
  have hqq : (fun t : S × S => euclidSite ((fun c => u' t.2 (fun _ => c)) -
        (fun c => u t.1 (fun _ => c))) x) = q' - q := by
    funext t
    exact EuclidPair.site_sub _ _ _
  rw [hzq] at hcoord
  rw [hqq] at hΔ
  have h₁ := velocity_norm R hp₁ Z U hZ (hU p hp).1
  have h₂ := velocity_difference R hp₁ z z' q q'
    (hZ.comp measurable_fst) (hZ.comp measurable_snd)
    hq.1.aestronglyMeasurable hq'.1.aestronglyMeasurable
    (hcoord p hp).1 hΔ.1 (hcoord (2*p) hp₂).1 hq.1
  simp_rw [hread]
  refine ⟨⟨h₁.1, h₁.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hU p hp).2 (NNReal.coe_nonneg L)))⟩, ⟨h₂.1, h₂.2.trans ?_⟩⟩
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hcoord p hp).2 (NNReal.coe_nonneg G))
    (mul_le_mul_of_nonneg_left hΔ.2 (NNReal.coe_nonneg L)))
    (mul_le_mul_of_nonneg_left (mul_le_mul (hcoord (2*p) hp₂).2
      (hq.2.trans_le (hU (2*p) hp₂).2) ENNReal.toReal_nonneg
      (ENNReal.toReal_nonneg.trans (hcoord (2*p) hp₂).2)) (NNReal.coe_nonneg L))

/-- Assemble the fixed-field conclusion of P2:L2510–2515 from the localized potential bounds. -/
theorem coupling_of_estimates
    (h : CouplingEstimates D V E m r CE Q S₀ C η ε) (hb : 0 < D.b)
    (hW : EuclidPotential (D.W V E) γ) (hM : EuclidPotential (D.WM V E m) γ)
    (hH : EuclidRange (D.W V E) H a B) (hJ : EuclidRange (D.WM V E m) J a B)
    (hS₀ : 0 < S₀) (hK₀ : ∀ x : g.X, ∑ y, euclidKernel γ a B x y ≤ S₀)
    (hC : ∀ p, 0 ≤ C p) (hη : ∀ p, 0 ≤ η p) (hηε : ∀ p, η p ≤ ε p)
    {S₁ T : ℝ} (hS₁ : 0 ≤ S₁) (hT : 0 ≤ T)
    (hQ : ∀ y z, 0 ≤ Q y z)
    (hK : ∀ w x, ∑ y, euclidKernel γ a B x y * D.H r w y ≤ S₁ * D.H r w x)
    (hQH : ∀ w x, ∑ y, Q x y * D.H r w y ≤ T * D.H r w x)
    (L G : ℝ≥0)
    (hread : ∀ v : Variation g d, v.Valid D V E CE r → ∀ x,
      ∃ R : VelocityChart (Amb d) (Amb (d+1)) L (G * (D.H r v.w x).toNNReal),
        ∀ u z, D.velocity V E v u z x =
          R.direct (euclidSite z x) - R.diff (euclidSite z x)
            (euclidSite (fun c => u z (fun _ => c)) x))
    (C₀ κ : ℝ≥0 → ℝ)
    (hC₀ : ∀ p, 0 ≤ C₀ p)
    (hexp : ∀ p, 2 ≤ p → ε p ≤ C₀ p * Real.exp (-κ p * D.b)) :
    ConditionalCoupling D V E m r CE
      (fun p => 1 + C₀ p + G + L * C p * S₁ + G * C₀ p +
        L * (S₁ + C (2*p)*S₁^2*T) * (C₀ p + C₀ (2*p)) +
        L * C₀ (2*p) * C (2*p) * S₁)
      (fun p => min (κ p) (κ (2*p))) := by
  obtain ⟨P⟩ := gibbsPair_exists hb hW hM
  have hμ := (EuclidNormalize.proof d γ D.b (D.W V E) hb hW).2.2.1
  have hε (p) := (hη p).trans (hηε p)
  have hcoord (p : ℝ≥0) (hp : 2 ≤ p) (x : g.X) :
      MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) P.measure ∧
        euclidLp P.measure p (fun z => euclidSite (z.2-z.1) x) ≤ ε p := by
    obtain ⟨hm, hl⟩ := coordinate_moments P h hb hW hM hH hS₀ hK₀ hη p hp x
    exact ⟨hm, hl.trans (hηε p)⟩
  refine ⟨P.measure, P.stationary.1, P.coupling, fun p hp => ?_⟩
  let cp := min (κ p) (κ (2*p))
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₂ : 2 ≤ 2*p := by exact_mod_cast (show (2 : ℝ) ≤ 2*(p : ℝ) by linarith)
  have hδ₁ : Real.exp (cp * D.b) * ε p ≤ C₀ p := by
    calc
      _ ≤ Real.exp (cp * D.b) * (C₀ p * Real.exp (-κ p * D.b)) :=
        mul_le_mul_of_nonneg_left (hexp p hp) (Real.exp_nonneg _)
      _ = C₀ p * Real.exp ((cp-κ p)*D.b) := by
        rw [sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_of_le_one_right (hC₀ p)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (min_le_left _ _)) hb.le))
  have hδ₂ : Real.exp (cp * D.b) * ε (2*p) ≤ C₀ (2*p) := by
    calc
      _ ≤ Real.exp (cp * D.b) * (C₀ (2*p) * Real.exp (-κ (2*p) * D.b)) :=
        mul_le_mul_of_nonneg_left (hexp (2*p) hp₂) (Real.exp_nonneg _)
      _ = C₀ (2*p) * Real.exp ((cp-κ (2*p))*D.b) := by
        rw [sub_mul, Real.exp_sub, neg_mul, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_of_le_one_right (hC₀ (2*p))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (min_le_right _ _)) hb.le))
  have he (v : Variation g d) (x : g.X) : 0 ≤ D.H r v.w x :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨fun x => ⟨(hcoord p hp x).1, ?_⟩, fun v hv => ?_⟩
  · have hd := (le_div_iff₀ (Real.exp_pos (cp * D.b))).mpr
      (show ε p * Real.exp (cp * D.b) ≤ C₀ p by rwa [mul_comm])
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hd
    refine (hcoord p hp x).2.trans (hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)))
    have h1 : 0 ≤ (L : ℝ) * C p * S₁ := mul_nonneg (mul_nonneg (by positivity) (hC p)) hS₁
    have h2 : 0 ≤ (G : ℝ) * C₀ p := mul_nonneg (by positivity) (hC₀ p)
    have hZ : 0 ≤ S₁ + C (2*p)*S₁^2*T := add_nonneg hS₁
      (mul_nonneg (mul_nonneg (hC (2*p)) (sq_nonneg _)) hT)
    have h3 : 0 ≤ (L : ℝ) * (S₁ + C (2*p)*S₁^2*T) * (C₀ p + C₀ (2*p)) :=
      mul_nonneg (mul_nonneg (by positivity) hZ) (add_nonneg (hC₀ p) (hC₀ (2*p)))
    have h4 : 0 ≤ (L : ℝ) * C₀ (2*p) * C (2*p) * S₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hC₀ _)) (hC _)) hS₁
    linarith only [h1,h2,h3,h4, NNReal.coe_nonneg G]
  · obtain ⟨u, du, u', du', hu, hu', hresp⟩ := response_moments P h hb hW hM hH hJ hS₀ hK₀
      hC hη hε hS₁ hT hQ v hv (hK v.w) (hQH v.w)
    refine ⟨u, du, u', du', hu, hu', fun x => ?_⟩
    obtain ⟨R, hR⟩ := hread v hv x
    let Wx := D.H r v.w x
    have hWx : 0 ≤ Wx := he v x
    let A := fun t => C t * S₁ * Wx
    let Z := S₁ + C (2*p)*S₁^2*T
    have hZ : 0 ≤ Z := add_nonneg hS₁ (mul_nonneg
      (mul_nonneg (hC (2*p)) (sq_nonneg _)) hT)
    obtain ⟨hreg, hdiff⟩ := readout_moments P p hp x v u u' R hR hμ A
      (fun t ht => (hresp t ht x).1) (hresp p hp x).2.1 (hresp p hp x).2.2
      (fun t ht => hcoord t ht x)
    refine ⟨hreg.1, hdiff.1, ?_⟩
    have hh := add_le_add hreg.2
      (mul_le_mul_of_nonneg_left hdiff.2 (Real.exp_nonneg (cp*D.b)))
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hWx] at hh
    refine hh.trans ?_
    change G * Wx + L * (C p * S₁ * Wx) + Real.exp (cp*D.b) *
      (G*Wx*ε p + L*(Z*(ε p+ε (2*p))*Wx) + L*(ε (2*p)*(C (2*p)*S₁*Wx))) ≤ _
    have hh₀ := mul_le_mul_of_nonneg_left hδ₁ (mul_nonneg (NNReal.coe_nonneg G) hWx)
    have hh₁ := mul_le_mul_of_nonneg_left (add_le_add hδ₁ hδ₂)
      (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) hZ) hWx)
    have hh₂ := mul_le_mul_of_nonneg_left hδ₂
      (mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) (hC (2*p))) hS₁) hWx)
    rw [← mul_add] at hh₁
    change _ ≤ _ * Wx
    dsimp only [Z] at hh₁ ⊢
    ring_nf at hh₀ hh₁ hh₂ ⊢
    linarith only [hh₀, hh₁, hh₂, mul_nonneg (hC₀ p) hWx, hWx]

end Pair

end

end SigmaModel.ConditionalInverse
