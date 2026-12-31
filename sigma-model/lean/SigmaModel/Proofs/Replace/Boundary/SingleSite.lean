module

public import SigmaModel.Statements.Replace.Replacement
public import SigmaModel.Proofs.Replace.Boundary.SingleSiteGeometry
public import SigmaModel.Proofs.Replace.Boundary.SitePenalty
public import SigmaModel.Proofs.Replace.Boundary.ScalarSaving

/-! CompactReplaceSingleSite, P2:L1400–1404. A unit tangent rotation,
with uniform second derivative bound for the regular and penalty parts. -/

public section

namespace SigmaModel
open Compact Replace CompactQuartic Set

noncomputable section

namespace ReplaceBoundary

variable {R : ℕ} [NeZero R] {q : Config (Site R R) 3}

private def regularVelocity (T : SiteTurn q)
    (U : Config (Site R R) 3 → ℝ) (t : ℝ) : ℝ :=
  jet U (T.config t) ![T.site] ![T.velocity t]

private def regularAccel (T : SiteTurn q)
    (U : Config (Site R R) 3 → ℝ) (t : ℝ) : ℝ :=
  jet U (T.config t) ![T.site,T.site] ![T.velocity t,T.velocity t] +
    jet U (T.config t) ![T.site] ![-T.point t]

private theorem regular_deriv (T : SiteTurn q)
    {U : Config (Site R R) 3 → ℝ} {τ C rate : ℝ} (hU : IsRegularEnergy τ C rate U)
    (t : ℝ) (ht : T.config t ∈ chart τ) :
    HasDerivAt (fun s => U (T.config s)) (regularVelocity T U t) t := by
  have hs := smooth_at_config hU.1 ht
  have h := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (T.config_deriv t)
  have he : normalizedExtension U ∘ (fun s x => (T.config s x : Amb 3)) =
      fun s => U (T.config s) := funext fun s => normalizedExtension_coe U (T.config s)
  rw [he] at h
  simpa [regularVelocity, jet, iteratedFDeriv_one_apply] using h

private theorem regular_velocity_deriv (T : SiteTurn q)
    {U : Config (Site R R) 3 → ℝ} {τ C rate : ℝ} (hU : IsRegularEnergy τ C rate U)
    (t : ℝ) (ht : T.config t ∈ chart τ) :
    HasDerivAt (regularVelocity T U) (regularAccel T U t) t := by
  let p := fun s x => (T.config s x : Amb 3)
  let v := fun s => (Pi.single T.site (T.velocity s) : Site R R → Amb 3)
  have hs : ContDiffAt ℝ 2 (normalizedExtension U) (p t) :=
    (smooth_at_config hU.1 ht).of_le (by simp)
  have hd := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t (T.config_deriv t)
  have hh := hd.clm_apply (T.field_velocity_deriv t)
  unfold regularVelocity regularAccel jet
  simp only [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact hh

private theorem regular_accel_bound (T : SiteTurn q)
    {U : Config (Site R R) 3 → ℝ} {τ C rate : ℝ} (hU : IsRegularEnergy τ C rate U)
    (hC : 0 < C) (hrate : 0 < rate) (t : ℝ) (ht : T.config t ∈ chart τ) :
    |regularAccel T U t| ≤ 2*C := by
  have h₁ := hU.2.2.1 (T.config t) ht 2 (by decide) (by decide)
    ![T.site,T.site] ![T.velocity t,T.velocity t] (by
      intro j; fin_cases j <;> simp [T.velocity_norm])
  have h₂ := hU.2.2.1 (T.config t) ht 1 (by decide) (by decide)
    ![T.site] ![-T.point t] (by intro j; fin_cases j; simp [T.point_norm])
  have hx (n : ℕ) : Real.exp (-rate*n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have h₁' := h₁.trans (mul_le_of_le_one_right hC.le (hx _))
  have h₂' := h₂.trans (mul_le_of_le_one_right hC.le (hx _))
  unfold regularAccel
  linarith [abs_add_le (jet U (T.config t) ![T.site,T.site] ![T.velocity t,T.velocity t])
    (jet U (T.config t) ![T.site] ![-T.point t])]

private theorem total_energy_saving (T : SiteTurn q) (d : Tests)
    {U : Config (Site R R) 3 → ℝ} {τ C rate : ℝ} (hU : IsRegularEnergy τ C rate U)
    (hC : 0 < C) (hrate : 0 < rate) (hd : d.Valid) (hδ1 : d.δ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hchart : ∀ t ∈ Icc 0 a, T.config t ∈ chart τ)
    (hgrad : jet (spinEnergy d U) q ![T.site] ![T.direction] < -d.δ^8) :
    spinEnergy d U (T.config a) ≤ spinEnergy d U q - a*d.δ^8 +
      (2*C+128*Real.exp 1*d.δ^(-5/4:ℝ))*a^2 := by
  let f := fun t => spinEnergy d U (T.config t)
  let g := fun t => regularVelocity T U t + T.penaltyVelocity d t
  let h := fun t => regularAccel T U t + T.penaltyAccel d t
  let H := 2*C+128*Real.exp 1*d.δ^(-5/4:ℝ)
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hf (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (g t) t :=
    (regular_deriv T hU t (hchart t ht)).add (T.penalty_deriv d t)
  have hg (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt g (h t) t :=
    (regular_velocity_deriv T hU t (hchart t ht)).add (T.penalty_velocity_deriv d t)
  have hh (t : ℝ) (ht : t ∈ Icc 0 a) : h t ≤ H := by
    have h₁ := regular_accel_bound T hU hC hrate t (hchart t ht)
    have h₂ := T.penalty_accel_bound d hδ hδ1 hd.2.2.1.le hd.2.2.2.1 t
    dsimp [h,H]
    linarith [le_abs_self (regularAccel T U t), le_abs_self (T.penaltyAccel d t)]
  have ht0 : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,ha⟩
  have hdiff := spinEnergy_extension_smooth d hU (hchart 0 ht0)
  have hder := hdiff.differentiableAt (by norm_num) |>.hasFDerivAt
  have hder' := hder.comp_hasDerivAt 0 (T.config_deriv 0)
  have he : normalizedExtension (spinEnergy d U) ∘
      (fun t x => (T.config t x : Amb 3)) = f := funext fun t =>
    normalizedExtension_coe (spinEnergy d U) (T.config t)
  rw [he, T.config_zero] at hder'
  have hvel : T.velocity 0 = T.direction := T.velocity_zero
  rw [hvel] at hder'
  have hg0 := (hf 0 ht0).unique hder'
  have hg0' : g 0 ≤ -d.δ^8 := by
    rw [hg0, ← show jet (spinEnergy d U) q ![T.site] ![T.direction] =
      fderiv ℝ (normalizedExtension (spinEnergy d U)) (fun x => (q x : Amb 3))
        (Pi.single T.site T.direction) by simp [jet, iteratedFDeriv_one_apply]]
    exact hgrad.le
  have hs := scalar_saving ha hH hf hg hh
  change f a ≤ f 0 + a*g 0 + H*a^2 at hs
  dsimp [f,H] at hs
  rw [T.config_zero] at hs
  linarith [mul_le_mul_of_nonneg_left hg0' ha]

end ReplaceBoundary

theorem CompactReplaceSingleSite.proof : CompactReplaceSingleSite.Stmt := by
  intro M hM CL cr agr hCL hcr hagr ζ τ hζ hζ1 hτ hτ1
  let u₀ := min (1/16) (τ/64)
  let K := 2*CL+128*Real.exp 1
  let δ₀ := min (1/2) ((1/(4*(K+1)))^2)
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨u₀,δ₀,hu₀,hδ₀,?_⟩
  intro R inst P hreg hlocal hPζ hPτ hu hδ hn
  have hd := hlocal.1
  have hδp : 0 < P.d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu16 : P.u ≤ 1/16 := hu.trans (min_le_left _ _)
  have huτ : 4*P.u < τ/8 := by
    have := hu.trans (min_le_right (1/16) (τ/64))
    linarith
  have hδhalf : P.d.δ ≤ 1/2 := hδ.trans (min_le_left _ _)
  have hδ1 : P.d.δ ≤ 1 := by linarith
  have hδK : P.d.δ ≤ (1/(4*(K+1)))^2 := hδ.trans (min_le_right _ _)
  have hδ10 : P.d.δ^10 ≤ P.u := by
    have h : P.d.δ^10 ≤ P.d.δ := by
      calc
        _ = P.d.δ * P.d.δ^9 := by ring
        _ ≤ _ := mul_le_of_le_one_right hδp.le (pow_le_one₀ hδp.le hδ1)
    exact h.trans hlocal.2.2.1
  have hchart : P.q ∈ chart P.d.τ := fun e => (hlocal.2.1 e).trans (by
    rw [hPτ]; linarith)
  have hs := spinEnergy_extension_smooth P.d hreg.1 hchart
  unfold Problem.Stationary at hn
  push Not at hn
  obtain ⟨y,hy,v,hv,hlarge⟩ := hn
  obtain ⟨T,hTy,hgrad⟩ := descent_direction (spinEnergy P.d P.U) P.q y v hv
    (by positivity : 0 < P.d.δ^8) (hs.differentiableAt (by norm_num)) hlarge
  let a := P.d.δ^10
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hgeom (t : ℝ) (ht : t ∈ Icc 0 a) :=
    one_site_geometry P hlocal hM hPτ hu16 huτ (y := T.site)
      (by simpa [hTy] using hy)
      (T.config t) (T.config_same t) (by
        rw [T.config_site]
        exact (T.displacement t ht.1).trans (ht.2.trans hδ10))
  have hpath (t : ℝ) (ht : t ∈ Icc 0 a) : T.config t ∈ chart P.d.τ := by
    intro e
    exact ((hgeom t ht).1 e).trans (by rw [hPτ]; linarith)
  have ht : a ∈ Icc 0 a := ⟨ha,le_rfl⟩
  have hsave := ReplaceBoundary.total_energy_saving T P.d hreg.1 hCL hcr hd hδ1 ha hpath hgrad
  have hsqrt : Real.sqrt P.d.δ ≤ 1/(4*(K+1)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hδp.le]
    exact hδK
  have hk : K*Real.sqrt P.d.δ ≤ 1/4 := by
    calc
      _ ≤ K*(1/(4*(K+1))) := mul_le_mul_of_nonneg_left hsqrt hK.le
      _ ≤ 1/4 := by
        rw [mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < 4*(K+1))).mpr
        linarith
  have hpow : P.d.δ^2 * P.d.δ^(-5/4:ℝ) ≤ Real.sqrt P.d.δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδp, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_ge hδp hδ1
    norm_num
  have hpow2 : P.d.δ^2 ≤ Real.sqrt P.d.δ := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hδp hδ1 (by norm_num)
  have hH : (2*CL+128*Real.exp 1*P.d.δ^(-5/4:ℝ))*a^2 ≤ P.d.δ^18/4 := by
    have hh : (2*CL+128*Real.exp 1*P.d.δ^(-5/4:ℝ))*P.d.δ^2 ≤
        K*Real.sqrt P.d.δ := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 128*Real.exp 1 by positivity),
        mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ 2*CL by positivity)]
    have hh' := mul_le_mul_of_nonneg_right (hh.trans hk)
      (show 0 ≤ P.d.δ^18 by positivity)
    dsimp [a]
    convert hh' using 1 <;> ring
  have hsmall : P.d.δ^20 ≤ P.d.δ^18/4 := by
    have hs := pow_le_pow_left₀ hδp.le hδhalf 2
    have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ P.d.δ^18 by positivity)
    convert hh using 1 <;> ring
  refine ⟨T.site, by simpa [hTy] using hy, T.config a, T.config_same a,
    (hgeom a ht).1, ?_, ?_, (hgeom a ht).2.1, (hgeom a ht).2.2.1, (hgeom a ht).2.2.2⟩
  · have he : a*P.d.δ^8 = P.d.δ^18 := by dsimp [a]; ring
    linarith [hH, hsave, hsmall, show 0 ≤ P.d.δ^18 by positivity]
  · rw [T.config_site]
    exact T.displacement a ha

end
end SigmaModel

