module

public import SigmaModel.Proofs.Grad.VelocityExpansion.LocalExpansion
public import SigmaModel.Proofs.Grad.VelocityExpansion.Scales

/-!
# Assembly of the local data for GradVelocityExpansion
P2:L3357–3379. Read the regular law and the deterministic frame with one common constant.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact GradVelocityPositiveForms

noncomputable section

variable {g : Grid} {d : ℕ}
variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
  {w : g.Y → Amb (d+1)} {r : EuclidCoords g.X d → EuclidCoords g.X d} {α δ H : ℝ}

theorem FrameBounds.mono {K : ℝ} {x : g.X} (h : FrameBounds D α H V w x) (hHK : H ≤ K)
    (hl : 0 ≤ localScale D α V x) (hU : 0 ≤ gradU D α V w x) :
    FrameBounds D α K V w x :=
  ⟨h.pole.trans (mul_le_mul_of_nonneg_right hHK hl),
    h.height.trans (mul_le_mul_of_nonneg_right hHK (sq_nonneg _)),
    h.dot.trans (mul_le_mul_of_nonneg_right hHK hU),
    h.frame.trans (mul_le_mul_of_nonneg_right hHK hU)⟩

private theorem velocityInputs_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Amb d} {Z q F : Ω → Amb (d+1)} {T u : Amb (d+1)}
    {k s : Amb (d+1) →L[ℝ] Amb (d+1)} {l U K : ℝ}
    (h : VelocityInputs μ X Z q F T u k s l U H) (hHK : H ≤ K) (hl : 0 ≤ l) (hU : 0 ≤ U) :
    VelocityInputs μ X Z q F T u k s l U K :=
  ⟨h.coordinate, h.linear.mono (mul_le_mul_of_nonneg_right hHK (sq_nonneg _)),
    h.quadratic.mono (mul_le_mul_of_nonneg_right hHK (by positivity)),
    h.ambient.mono (mul_le_mul_of_nonneg_right hHK hl),
    h.coordinateMean.trans (mul_le_mul_of_nonneg_right hHK (by positivity)),
    h.derivative.mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHK hl) hU),
    h.derivativeMean.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHK (sq_nonneg _)) hU),
    h.frame.trans (mul_le_mul_of_nonneg_right hHK hU), h.generator,
    h.tangent.trans (mul_le_mul_of_nonneg_right hHK hU)⟩

theorem scale_and_velocity_nonneg (hb : 0 ≤ D.b) (x : g.X) :
    0 ≤ localScale D α V x ∧ 0 ≤ gradU D α V w x := by
  have hl := GradVelocityMassPair.scale_nonneg D hb α V x
  exact ⟨hl, by unfold gradU gradB; positivity⟩

/-- The deterministic inputs for transporting all errors from a single site. -/
structure SetupData (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (w : g.Y → Amb (d+1)) (α δ H : ℝ) : Prop where
  strength : 0 ≤ D.b
  alpha : 0 ≤ α
  rate : 4*α ≤ δ
  constant_ge_one : 1 ≤ H
  cutoffPos : 0 < D.tests.τ
  cutoffOne : D.tests.τ ≤ 1
  cutoffRate : D.tests.τ ≤ α
  chart : V ∈ chart D.tests.τ
  small : ∀ x, localScale D α V x ≤ 1
  frame : Stiff.IsFrame (D.pred V) E
  tangent : Tangent V w
  frameApply : ∀ x, frameVelocity D V w x (D.pred V x) = dotT D V w x
  coefficient_bound : ∀ x y, |coefficient D x y| ≤ H*localScale D α V x^2
  covariance : ∀ x y (s t : Amb (d+1)), ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    |(∫ z, inner ℝ s (ambientCoord E x z) * inner ℝ t (ambientCoord E y z) ∂law D V E) -
      coefficient D x y * inner ℝ s (spinProj (D.pred V x) (spinProj (D.pred V y) t))| ≤
      H*fineRate δ x y*localScale D α V x^4

def setupConstant (d : ℕ) (H : ℝ) : ℝ := (d+5 : ℝ)*H+readoutConstant H+2

theorem setupConstant_ge (d : ℕ) {H : ℝ} (hH : 1 ≤ H) : H ≤ setupConstant d H := by
  unfold setupConstant
  have := readoutConstant_ge H hH
  have h := Nat.cast_nonneg (α := ℝ) d
  nlinarith

theorem localData_of_readouts [IsProbabilityMeasure (law D V E)]
    (h : SetupData D V E w α δ H)
    (hI : ∀ x, ReadoutInput D V E w r α H x)
    (K : ℝ) (hK : 0 ≤ K) (hKH : K ≤ H)
    (hchart : ∀ (T : Amb (d+1)), ‖T‖ = 1 → ∀ e : Amb d →ₗᵢ[ℝ] Amb (d+1),
      ContDiff ℝ 1 (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) ∧
      ∀ z a,
        ‖fderiv ℝ (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) z a‖ ≤ K*‖a‖ ∧
        ‖fderiv ℝ (fun z => spinAt T e (cutCoord D.trunc D.tests.τ z)) z a - e a‖ ≤
          (2*‖z‖+(K+1)*(32/D.tests.τ)^2*‖z‖^2)*‖a‖) :
    LocalData D V E w r α δ (setupConstant d H) := by
  set N := setupConstant d H
  have hC := readoutConstant_ge H h.constant_ge_one
  have hH : 0 ≤ H := le_trans zero_le_one h.constant_ge_one
  have hαδ : α ≤ δ := by linarith [h.alpha, h.rate]
  have hHN : H ≤ N := setupConstant_ge d h.constant_ge_one
  have hRN : readoutConstant H ≤ N := by
    dsimp [N, setupConstant]
    linarith only [show 0 ≤ (d+5 : ℝ)*H by positivity]
  have hN : 1 ≤ N := h.constant_ge_one.trans hHN
  have hN' : 4*H+1 ≤ N := by
    dsimp [N, setupConstant]
    have ht := Nat.cast_nonneg (α := ℝ) d
    nlinarith
  have hNc : H ≤ N/(d+1 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp [N, setupConstant]
    linarith only [hC, h.constant_ge_one]
  have hl (x : g.X) := (scale_and_velocity_nonneg (V := V) (w := w) (α := α) h.strength x).1
  have hU (x : g.X) := (scale_and_velocity_nonneg (V := V) (w := w) (α := α) h.strength x).2
  have hshift (x y : g.X) : localScale D α V y ≤ fineRate δ x y*localScale D α V x :=
    (localScale_shift D h.strength h.alpha V x y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hαδ (Nat.cast_nonneg _))) (hl x))
  have hG (x y : g.X) : 1 ≤ fineRate δ x y := Real.one_le_exp
    (mul_nonneg (h.alpha.trans hαδ) (Nat.cast_nonneg _))
  have hcoarse (x y : g.X) : ‖(V (g.index y) : Amb (d+1))-V (g.index x)‖ ≤
      fineRate δ x y * localScale D α V x := by
    have hl' : edgeAverage α (ambientConfig V) (g.index x) ≤ localScale D α V x :=
      le_add_of_nonneg_left (Real.rpow_nonneg h.strength _)
    have hh := (coarse_paths h.cutoffPos.le h.cutoffOne h.alpha h.cutoffRate h.chart h.tangent
      (g.index x) (g.index y) hl' (h.small x)).1
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h.rate (Nat.cast_nonneg _))) (hl x))
  have hpole (x y : g.X) : ‖D.pred V y-(V (g.index x) : Amb (d+1))‖ ≤
      (H+1)*fineRate δ x y*localScale D α V x := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (g.index y) : Amb (d+1)) _).trans ?_
    have hh := (hI y).frame.pole.trans (mul_le_mul_of_nonneg_left (hshift x y) hH)
    linarith only [hh, hcoarse x y, show
      (H+1)*fineRate δ x y*localScale D α V x =
        H*(fineRate δ x y*localScale D α V x) + fineRate δ x y*localScale D α V x by ring]
  have hpredict (x y : g.X) : ‖g.predict D.φ D.incoming.K V y-g.predict D.φ D.incoming.K V x‖ ≤
      (4*H+1)*fineRate δ x y*localScale D α V x := by
    let l := localScale D α V x
    let G := fineRate δ x y
    let e : Amb (d+1) := V (g.index x)
    have hheight (i : g.X) :
        ‖D.pred V i-g.predict D.φ D.incoming.K V i‖ ≤ H*localScale D α V i := by
      refine (hI i).frame.height.trans (mul_le_mul_of_nonneg_left ?_ hH)
      simpa only [pow_one] using pow_le_pow_of_le_one (hl i) (h.small i) (show 1 ≤ 2 by decide)
    have hy := (hheight y).trans (mul_le_mul_of_nonneg_left (hshift x y) hH)
    have hx := (hheight x).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hl x) (hG x y)) hH)
    have hp := (hI x).frame.pole.trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hl x) (hG x y)) hH)
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (g.predict D.φ D.incoming.K V y)
      (D.pred V y) (g.predict D.φ D.incoming.K V x)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (D.pred V y) e (g.predict D.φ D.incoming.K V x)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub e (D.pred V x) (g.predict D.φ D.incoming.K V x)
    rw [norm_sub_rev (g.predict D.φ D.incoming.K V y) (D.pred V y)] at h₁
    rw [norm_sub_rev e (D.pred V x)] at h₃
    change _ ≤ (4*H+1)*G*l
    nlinarith only [h₁, h₂, h₃, hy, hx, hp, hpole x y]
  refine ⟨h.strength, h.alpha, hαδ, hN, h.small, h.frame, h.tangent, h.frameApply,
    fun x => ((hI x).frame.mono hHN (hl x) (hU x)).dot,
    fun x => ((hI x).frame.mono hHN (hl x) (hU x)).height, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (hpole x y).trans (by
      have hh : H+1 ≤ N := by linarith
      have hg : 0 ≤ fineRate δ x y := (zero_le_one.trans (hG x y))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hg) (hl x))
  · intro x y
    exact (hpredict x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN' (Real.exp_nonneg _)) (hl x))
  · intro x y
    exact (h.coefficient_bound x y).trans (mul_le_mul_of_nonneg_right hHN (sq_nonneg _))
  · intro x y s t hs ht
    exact (h.covariance x y s t hs ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNc (Real.exp_nonneg _))
        (pow_nonneg (hl x) _))
  · intro x
    exact velocityInputs_mono (readout_of_moments h.constant_ge_one h.cutoffPos h.cutoffOne
      h.frame (h.frameApply x) (hl x) (h.small x) (hU x) K hK hKH hchart (hI x)) hRN (hl x) (hU x)

end
end SigmaModel.GradVelocityExpansion
