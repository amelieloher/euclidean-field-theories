module

public import SigmaModel.Proofs.Grad.VelocityExpansion.Alignment
public import SigmaModel.Proofs.Grad.VelocityExpansion.OneSite
public import SigmaModel.Proofs.Grad.VelocityExpansion.Pair
public import SigmaModel.Proofs.Grad.VelocityExpansion.Readout
public import SigmaModel.Proofs.Grad.MassPair.Local

/-!
# Local velocity expansions for GradVelocityExpansion
P2:L3357–3379. Combine the chart, frame and covariance errors at a single fine site
and along a pair.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact GradVelocityPositiveForms

noncomputable section

variable {g : Grid} {d : ℕ}

abbrev fineRate (δ : ℝ) (x y : g.X) := Real.exp (δ*siteDist (g.index x) (g.index y))

/-- The moments and deterministic controls used by both expansions. -/
structure LocalData (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (w : g.Y → Amb (d+1)) (r : EuclidCoords g.X d → EuclidCoords g.X d) (α δ K : ℝ) : Prop where
  strength : 0 ≤ D.b
  alpha : 0 ≤ α
  rate : α ≤ δ
  constant_ge_one : 1 ≤ K
  small : ∀ x, localScale D α V x ≤ 1
  frame : Stiff.IsFrame (D.pred V) E
  tangent : Tangent V w
  frameApply : ∀ x, frameVelocity D V w x (D.pred V x) = dotT D V w x
  dot : ∀ x, ‖dotT D V w x-w (g.index x)‖ ≤ K*gradU D α V w x
  height : ∀ x, ‖D.pred V x-g.predict D.φ D.incoming.K V x‖ ≤ K*localScale D α V x^2
  pole : ∀ x y, ‖D.pred V y-(V (g.index x) : Amb (d+1))‖ ≤ K*fineRate δ x y*localScale D α V x
  predicted : ∀ x y, ‖g.predict D.φ D.incoming.K V y-g.predict D.φ D.incoming.K V x‖ ≤
    K*fineRate δ x y*localScale D α V x
  coefficient_bound : ∀ x y, |coefficient D x y| ≤ K*localScale D α V x^2
  covariance : ∀ x y (s t : Amb (d+1)), ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
    |(∫ z, inner ℝ s (ambientCoord E x z) * inner ℝ t (ambientCoord E y z) ∂law D V E) -
      coefficient D x y * inner ℝ s (spinProj (D.pred V x) (spinProj (D.pred V y) t))| ≤
      (K / (d+1 : ℝ))*fineRate δ x y*localScale D α V x^4
  readout : ∀ x, VelocityInputs (law D V E) (coord x) (ambientCoord E x) (fun z => D.q V E z x)
    (responsePart D V E r x) (D.pred V x) (w (g.index x)) (frameVelocity D V w x)
    (generator V w (g.index x)) (localScale D α V x) (gradU D α V w x) K

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
  {w : g.Y → Amb (d+1)} {r : EuclidCoords g.X d → EuclidCoords g.X d} {α δ K : ℝ}

theorem LocalData.scale_nonneg (h : LocalData D V E w r α δ K) (x : g.X) :
    0 ≤ localScale D α V x := GradVelocityMassPair.scale_nonneg D h.strength α V x

theorem LocalData.scale_shift (h : LocalData D V E w r α δ K) (x y : g.X) :
    localScale D α V y ≤ fineRate δ x y * localScale D α V x := by
  refine (localScale_shift D h.strength h.alpha V x y).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h.scale_nonneg x)
  exact mul_le_mul_of_nonneg_right h.rate (Nat.cast_nonneg _)

theorem LocalData.rate_one (h : LocalData D V E w r α δ K) (x y : g.X) :
    1 ≤ fineRate δ x y := Real.one_le_exp
  (mul_nonneg (h.alpha.trans h.rate) (Nat.cast_nonneg _))

theorem LocalData.local_product (h : LocalData D V E w r α δ K) (x : g.X) :
    localScale D α V x^2*gradU D α V w x*(‖w (g.index x)‖+gradU D α V w x) ≤
      4*gradError D α V w x := by
  exact GradVelocityMassPair.local_product_le
    (h.scale_nonneg x) (h.small x) (show 0 ≤ gradB α V w x by unfold gradB; positivity)
    (norm_nonneg _)

theorem LocalData.mean_coordinate_sq (h : LocalData D V E w r α δ K) (x : g.X)
    [IsProbabilityMeasure (law D V E)] :
    |(∫ z, ‖coord x z‖^2 ∂law D V E)-(d : ℝ)*coefficient D x x| ≤ K*localScale D α V x^3 := by
  let e : Sph (d+1) := ⟨D.pred V x, mem_sphere_zero_iff_norm.mpr (h.frame x).1⟩
  have hdiag (s : Amb (d+1)) (hs : ‖s‖ ≤ 1) :=
    h.covariance x x s s hs hs
  have hv (s : Amb (d+1)) (hs : ‖s‖ ≤ 1) :
      |(∫ z, inner ℝ s (ambientCoord E x z)^2 ∂law D V E) -
        coefficient D x x*inner ℝ s (spinProj (D.pred V x) s)| ≤
        (K / (d+1 : ℝ))*localScale D α V x^4 := by
    have hh := hdiag s hs
    have hp := projection_idempotent e s
    change spinProj (D.pred V x) (spinProj (D.pred V x) s) =
      spinProj (D.pred V x) s at hp
    have hdiag' : fineRate δ x x = 1 := by simp [fineRate, siteDist]
    simp only [hdiag', mul_one, hp, ← pow_two] at hh
    exact hh
  have hh := covariance_trace ((h.readout x).ambient.lower (p := 2) (by norm_num)).mem
    (h.frame x).1 hv
  push_cast at hh
  rw [add_sub_cancel_right, mul_comm ((d : ℝ)+1), mul_right_comm (K / (d+1 : ℝ)),
    div_mul_cancel₀ _ (by positivity), mul_comm (coefficient D x x)] at hh
  obtain ⟨e', he⟩ := (h.frame x).2.1
  simp only [ambientCoord, he, e'.norm_map] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (h.scale_nonneg x) (h.small x) (by decide))
    (by linarith [h.constant_ge_one]))

/-- Same-site covariance tested at the coarse spin of the block. -/
theorem LocalData.site_covariance (h : LocalData D V E w r α δ K) (x : g.X)
    (s : Amb (d+1)) :
    |(∫ z, inner ℝ s (ambientCoord E x z)^2 ∂law D V E) -
      coefficient D x x * inner ℝ s (spinProj (V (g.index x) : Amb (d+1)) s)| ≤
      (K+4*K^2)*localScale D α V x^3*‖s‖^2 := by
  let a : Sph (d+1) := ⟨D.pred V x, mem_sphere_zero_iff_norm.mpr (h.frame x).1⟩
  let e := V (g.index x)
  refine square_covariance_rescale (μ := law D V E) (Z := ambientCoord E x)
    (J := projection e) (c := coefficient D x x)
    (E := (K+4*K^2)*localScale D α V x^3) (fun t ht => ?_) s
  have hdiag : fineRate δ x x = 1 := by simp [fineRate, siteDist]
  have hp := h.pole x x
  rw [hdiag, mul_one] at hp
  have hh := align_covariance (μ := law D V E) (Z := ambientCoord E x)
    (W := ambientCoord E x) (a := a) (b := a) (e := e) (c := coefficient D x x)
    (E := (K/(d+1 : ℝ))*fineRate δ x x*localScale D α V x^4)
    (h.covariance x x) t t ht ht
  simp only [hdiag, mul_one, ← pow_two] at hh
  refine hh.trans ?_
  set l := localScale D α V x
  have hK : 0 ≤ K := by linarith [h.constant_ge_one]
  have hc := h.coefficient_bound x x
  have h₁ : K/(d+1 : ℝ)*l^4 ≤ K*l^3 := by
    have hd : (1 : ℝ) ≤ d+1 := by
      have := Nat.cast_nonneg (α := ℝ) d
      linarith
    exact mul_le_mul (div_le_self hK hd)
      (pow_le_pow_of_le_one (h.scale_nonneg x) (h.small x) (by decide))
      (pow_nonneg (h.scale_nonneg x) _) hK
  have h₂ : 2 * |coefficient D x x| *(‖(a : Amb (d+1))-e‖+‖(a : Amb (d+1))-e‖) ≤
      4*K^2*l^3 := by
    calc
      _ ≤ 2*(K*l^2)*(K*l+K*l) := by
        have hp' : ‖(a : Amb (d+1))-e‖ ≤ K*l := hp
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
          (add_le_add hp' hp') (by positivity) (by positivity)
      _ = _ := by ring
  change K/(d+1 : ℝ)*l^4+_ ≤ (K+4*K^2)*l^3
  exact (add_le_add h₁ h₂).trans_eq (by ring)

abbrev velocityConstant (K : ℝ) : ℝ := 5*(K+1)^2

theorem LocalData.velocity_close [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x : g.X) :
    MomentBound (law D V E) 4 (fun z => liftVelocity D V E w r z x-w (g.index x))
      (2*velocityConstant K*gradU D α V w x) := by
  have hlU : localScale D α V x*‖w (g.index x)‖ ≤ gradU D α V w x :=
    le_add_of_nonneg_left (show 0 ≤ gradB α V w x by unfold gradB; positivity)
  exact ((h.readout x).velocity_residual h.constant_ge_one (h.scale_nonneg x) (h.small x) hlU).2

theorem LocalData.velocity_lp [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x : g.X) :
    MomentBound (law D V E) 4 (fun z => liftVelocity D V E w r z x)
      (‖w (g.index x)‖+2*velocityConstant K*gradU D α V w x) := by
  have hh := (MomentBound.const (μ := law D V E) 4 (by norm_num) (w (g.index x))).add
    (h.velocity_close x) (by norm_num)
  exact hh.congr (ae_of_all _ fun _ => by abel_nf)

def siteErrorConstant (d : ℕ) (K : ℝ) : ℝ :=
  4*(20*(K+1)^2*(1+K) + velocityConstant K*(velocityConstant K+4*K) + d*K^2*(2+K)) +
    2*(K+4*K^2)

theorem siteErrorConstant_pos (d : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    0 < siteErrorConstant d K := by
  unfold siteErrorConstant velocityConstant
  positivity

theorem LocalData.one_site [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x : g.X) :
    Integrable (fun z => ‖liftVelocity D V E w r z x‖^2) (law D V E) ∧
    |(∫ z, ‖liftVelocity D V E w r z x‖^2 ∂law D V E) -
      (‖dotT D V w x‖^2-(d-1 : ℝ)*coefficient D x x*‖w (g.index x)‖^2)| ≤
      siteErrorConstant d K * gradError D α V w x := by
  set l := localScale D α V x
  set U := gradU D α V w x
  set m := ‖w (g.index x)‖
  set t := dotT D V w x
  set C := velocityConstant K
  have hl := h.scale_nonneg x
  have hK : 0 ≤ K := by linarith [h.constant_ge_one]
  have hlU : l*m ≤ U := le_add_of_nonneg_left
    (show 0 ≤ gradB α V w x by unfold gradB; positivity)
  have hU : 0 ≤ U := (mul_nonneg hl (norm_nonneg _)).trans hlU
  have hv := (h.velocity_lp x).lower (p := 2) (by norm_num)
  refine ⟨hv.mem.integrable_norm_pow (by decide), ?_⟩
  let u := w (g.index x)
  let e : Amb (d+1) := V (g.index x)
  let Z := ambientCoord E x
  let v := fun z => liftVelocity D V E w r z x
  have R := h.readout x
  have hr := ((R.velocity_residual h.constant_ge_one hl (h.small x) hlU).1.lower (p := 2)
    (by norm_num))
  have hr' : MomentBound (law D V E) 2
      (fun z => v z-t-spinGenerator e u (Z z)) (C*l*U) := by
    change MomentBound _ 2 (fun z => v z-t-generator V w (g.index x) (Z z)) _
    rw [show t = frameVelocity D V w x (D.pred V x) from (h.frameApply x).symm]
    exact hr
  have hz := ((R.ambient.apply_map (generator V w (g.index x))).lower (p := 2)
    (by norm_num)).mono (mul_le_mul_of_nonneg_right R.generator (show 0 ≤ K*l by positivity))
  have hc := (hr'.add hz (by norm_num)).congr (ae_of_all _ fun z => by
    change v z-t = v z-t - (generator V w (g.index x)) (Z z) + (generator V w (g.index x)) (Z z)
    abel)
  have hM : SiteMoments (law D V E) Z v e u t (coefficient D x x) ((K+4*K^2)*l^3)
      (C*l*U + 2*m*(K*l)) (2*m*(K*l)) (C*l*U) :=
    ⟨((h.readout x).ambient.lower (p := 2) (by norm_num)).mem, hv.mem,
      h.site_covariance x, hc, hz, hr'⟩
  have hm := R.velocity_mean h.constant_ge_one hl (h.small x) hlU (h.mean_coordinate_sq x)
  change ‖(∫ z, (v z-frameVelocity D V w x (D.pred V x)) ∂law D V E) +
    ((d : ℝ)*coefficient D x x/2) • frameVelocity D V w x (D.pred V x)‖ ≤
      10*(K+1)^2*l^2*U at hm
  rw [h.frameApply x] at hm
  refine (site_expansion (Tools.spin_norm _) (h.tangent _) hM hm).trans ?_
  have hdot : ‖t‖ ≤ (1+K)*(m+U) := by
    have h₁ : ‖t‖-m ≤ K*U := (norm_sub_norm_le t u).trans (h.dot x)
    nlinarith only [h₁, mul_nonneg hK (norm_nonneg u), hU]
  have hdot' : ‖t‖+m ≤ (2+K)*(m+U) := by
    have h₁ : ‖t‖-m ≤ K*U := (norm_sub_norm_le t u).trans (h.dot x)
    nlinarith only [h₁, mul_nonneg hK (norm_nonneg u), hU]
  have hn' : C*l*U+2*m*(K*l)+2*m*(K*l) ≤ (C+4*K)*l*(m+U) := by
    have hC : 0 ≤ C := by dsimp [C]; positivity
    nlinarith only [show 0 ≤ C*l*m by positivity, show 0 ≤ 4*K*l*U by positivity]
  have hb := h.local_product x
  have herr : l^3*m^2 ≤ gradError D α V w x := le_add_of_nonneg_left (sq_nonneg _)
  have hcoef := h.coefficient_bound x x
  have ht := h.dot x
  calc
    _ ≤ 2*((1+K)*(m+U))*(10*(K+1)^2*l^2*U) +
      C*l*U*(C*l*U + 2*m*(K*l) + 2*m*(K*l)) + 2*((K+4*K^2)*l^3)*m^2 +
      d*(K*l^2)*((2+K)*(m+U))*(K*U) := by gcongr
    _ ≤ (20*(K+1)^2*(1+K) + C*(C+4*K) + d*K^2*(2+K))*(l^2*U*(m+U)) +
        2*(K+4*K^2)*(l^3*m^2) := by
      have hN := mul_le_mul_of_nonneg_left hn' (show 0 ≤ C*l*U by dsimp [C]; positivity)
      nlinarith only [hN]
    _ ≤ _ := by
      let A := 20*(K+1)^2*(1+K) + C*(C+4*K) + d*K^2*(2+K)
      let B := 2*(K+4*K^2)
      change A*(l^2*U*(m+U)) + B*(l^3*m^2) ≤ (4*A+B)*gradError D α V w x
      calc
        _ ≤ A*(4*gradError D α V w x)+B*gradError D α V w x := by
          exact add_le_add (mul_le_mul_of_nonneg_left hb (by dsimp [A, C]; positivity))
            (mul_le_mul_of_nonneg_left herr (by dsimp [B]; positivity))
        _ = _ := by ring

end
end SigmaModel.GradVelocityExpansion
