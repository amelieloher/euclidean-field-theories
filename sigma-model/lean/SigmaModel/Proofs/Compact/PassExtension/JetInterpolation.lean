module

public import SigmaModel.Proofs.Compact.PassExtension.JetCalculus

/-! Interpolation and exponential derivative bounds for CompactPassJets, P2:L1510. -/

public section

namespace SigmaModel.CompactPass
open Compact LiftFlatScore LocDerivative Filter CompactLocalCentres
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative cost in an exponential contributes one strength factor per derivative. -/
theorem interpolation_jet {G u c : E → ℝ} {w : E} {C b : ℝ}
    (hC : 1 ≤ C) (hb : 1 ≤ b) (hG : JetAt 9 G w C) (hu : JetAt 9 u w C)
    (hc : JetAt 9 c w C) (hu₀ : 0 ≤ u w) (m : ℕ) (hm : m ≤ 9) :
    ‖iteratedFDeriv ℝ m (fun z => extendPass (G z) (Real.exp (-b * u z) * c z)) w‖ ≤
      (1 + C + C ^ 2 * (2 + ((9 : ℕ).factorial : ℝ) * C) ^ 9) * b ^ m := by
  let k : ℝ := ((9 : ℕ).factorial : ℝ) * C
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hbc : 1 ≤ b * C := one_le_mul_of_one_le_of_one_le hb hC
  have hscaled := scale_jet hu (-b) (C := b) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have hExp : JetBound 9 (fun z => Real.exp (-b * u z)) w 1 (k * b) := by
    have h := LocDerivative.exp_jet (r := 9) (B := b * C) (by positivity)
      hscaled.smooth (fun j hj hj₉ => (hscaled.norm_le j hj₉).trans
        (le_self_pow₀ hbc (by omega)))
    intro j hj
    refine (h j hj).trans ?_
    have hval : Real.exp (-b * u w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu₀)
    have he : ((9 : ℕ).factorial : ℝ) * (b * C) = k * b := by dsimp [k]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hval (by positivity)
  have hG' : JetBound 9 G w C 1 := fun j hj => by simpa using hG.norm_le j hj
  have hc' : JetBound 9 c w C 1 := fun j hj => by simpa using hc.norm_le j hj
  have he := hscaled.smooth.exp
  have hprod := Tools.jetBound_mul_at he hc.smooth hExp hc' (by positivity) zero_le_one
  have hprod' := Tools.jetBound_mul_at hG.smooth (he.mul hc.smooth)
    hG' hprod zero_le_one (by positivity)
  have hsub := (JetAt.const 9 (1 : ℝ) w).sub hG
  have hm' : (m : WithTop ℕ∞) ≤ 9 := by exact_mod_cast hm
  change ‖iteratedFDeriv ℝ m (fun z => (1 - G z) + G z * (Real.exp (-b * u z) * c z)) w‖ ≤ _
  rw [show (fun z => (1 - G z) + G z * (Real.exp (-b * u z) * c z)) =
      (fun z => 1 - G z) + (fun z => G z * (Real.exp (-b * u z) * c z)) from rfl,
    iteratedFDeriv_add_apply (hsub.smooth.of_le hm')
      ((hG.smooth.mul (he.mul hc.smooth)).of_le hm')]
  have h₁ : ‖iteratedFDeriv ℝ m (fun z => 1 - G z) w‖ ≤ 1 + C :=
    by simpa using hsub.norm_le m hm
  have h₂ : ‖iteratedFDeriv ℝ m (fun z => G z * (Real.exp (-b * u z) * c z)) w‖ ≤
      C ^ 2 * (2 + k * b) ^ m := by
    convert hprod' m hm using 1
    ring
  have hpow : (2 + k * b) ^ m ≤ (2 + k) ^ 9 * b ^ m := by
    calc
      _ ≤ ((2 + k) * b) ^ m := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = (2 + k) ^ m * b ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hm) (by positivity)
  calc
    _ ≤ (1 + C) + C ^ 2 * (2 + k * b) ^ m := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ (1 + C) * b ^ m + C ^ 2 * ((2 + k) ^ 9 * b ^ m) := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
        (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
    _ = _ := by dsimp [k]; ring

variable {g : Grid} {n : ℕ}

theorem RawData.cost_nonneg_of_raw_le (D : RawData g n) (b θ : ℝ) (hb : 0 < b)
    (j : g.TestLabel) (w : Joint g n) (h : D.ambientRaw b θ j w ≤ 1) :
    0 ≤ D.cost θ j (fineSpin w) (coarseSpin w) (D.centreSpin w) := by
  have he (t : ℝ) (ht : Real.exp (-b * t) ≤ 1) : 0 ≤ t := by
    rw [Real.exp_le_one_iff] at ht
    by_contra! hn
    nlinarith [mul_pos hb (neg_pos.mpr hn)]
  match j with
  | .inr (.inr _) => simp [RawData.cost]
  | .inl _ | .inr (.inl _) =>
    apply he
    simpa only [RawData.ambientRaw, RawData.cutoff, mul_one] using h

theorem RawData.cost_nonneg_read (D : RawData g n) (hn : 3 ≤ n)
    (hL : 10 ≤ g.L) (hφ : IsBump D.φ) (hd : D.d.Valid) (hA : D.A.Bounds)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse)
    (hdom : ∀ V ∈ chart (D.d.τ / 2), ∀ q : Config g.X n,
      (∀ Y, 1 / 2 < ‖g.mean D.φ q Y‖) → D.A.Dominates D.φ D.d q V (D.S V))
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (hb : 0 < b) (hθ : 1 / 2 ≤ θ) (hθ' : θ ≤ 2)
    (j : g.TestLabel) (w : Joint g n) (hw : ∀ i, w i ≠ 0)
    (hg : ¬ ∀ᶠ z in 𝓝 w,
      ambientGuard (φ := D.φ) cτ cm (passRadius D.M D.j₀ D.d.rcut) j z = 0)
    (R : RawRead D b θ j w)
    (hcont : ContinuousAt (fun z : Joint g n => D.cost θ j (fineSpin (readSites R.map z))
      (coarseSpin (readSites R.map z)) (D.centreSpin (readSites R.map z))) w) :
    0 ≤ D.cost θ j (fineSpin (readSites R.map w)) (coarseSpin (readSites R.map w))
      (D.centreSpin (readSites R.map w)) := by
  by_contra! hneg
  apply hg
  filter_upwards [nonzero_nhds hw, hcont.eventually_lt continuousAt_const hneg] with z hz hneg'
  by_contra hne
  have h := hne
  rw [ambientGuard_eq cτ cm _ j z hz] at h
  have hraw := (D.raw_bounds hn hL hφ hd hA hsize hdom cτ cm b θ hb hθ hθ' j _ _ h).2
  rw [← D.ambientRaw_eq b θ j z hz, ← R.agree z hz] at hraw
  exact (not_lt_of_ge (D.cost_nonneg_of_raw_le b θ hb j _ hraw)) hneg'

end SigmaModel.CompactPass
