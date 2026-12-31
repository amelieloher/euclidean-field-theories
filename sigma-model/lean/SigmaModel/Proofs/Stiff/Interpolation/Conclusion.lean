module

public import SigmaModel.Proofs.Stiff.Interpolation.Model
public import SigmaModel.Proofs.Stiff.Interpolation.Pieces

/-!
# ConditionalInterpolation: the estimates for one pair of coarse fields
From the shape of the interpolated potential to the assertions of P2:L2538–2557, with all
constants depending only on the block side, the radius and the strength.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

/-! ### The constants of the moments -/

/-- A bound of the gradient of the potential at the reference field. -/
@[expose] noncomputable def refGrad (B : ℝ) : ℝ := (2*B+1)/8 + 2

/-- A uniform bound of the factor of one step of the radius moment. -/
@[expose] noncomputable def momentF (d : ℕ) (γ S0 B : ℝ) (n : ℕ) : ℝ :=
  4 / γ * (S0 * refGrad B ^ 2 / γ + ((d:ℝ) * S0 + 2 * n))

/-- The part of the wall bound which does not grow with the strength. -/
@[expose] noncomputable def wallC (d : ℕ) (γ S0 B : ℝ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  (((2*k : ℕ) + 1 : ℝ)^(k+1) +
    2*k*((2*k : ℕ) + 1 : ℝ)^k*(3 * A k)*(1 + momentF d γ S0 B (k+1))) ^
      (1 / ((k+1 : ℕ) : ℝ))

/-- The moment constant at the exponent `q`. -/
@[expose] noncomputable def momentC (d : ℕ) (γ S0 B : ℝ) (A : ℕ → ℝ) (q : ℝ≥0) : ℝ :=
  (Real.sqrt (momentF d γ S0 B (⌈q⌉₊ + 1)) + 1) +
    (2 * (d+1) + 2 * (refGrad B + (refGrad B + 2 * (2*B+1)) * momentF d γ S0 B (⌈q⌉₊ + 1)) +
      wallC d γ S0 B A ⌈q⌉₊)

section Positivity

variable {d : ℕ} {γ S0 B : ℝ} {A : ℕ → ℝ} (hγ : 0 < γ) (hS0 : 0 ≤ S0) (hB : 0 ≤ B)
  (hA : ∀ k, 0 ≤ A k)

include hγ hS0

theorem momentF_nonneg (n : ℕ) : 0 ≤ momentF d γ S0 B n := by
  unfold momentF
  positivity

include hA

theorem wallC_nonneg (k : ℕ) : 0 ≤ wallC d γ S0 B A k := by
  have := hA k
  have := momentF_nonneg (d := d) (B := B) hγ hS0 (k+1)
  unfold wallC
  positivity

include hB

theorem momentC_pos (q : ℝ≥0) : 0 < momentC d γ S0 B A q := by
  have := momentF_nonneg (d := d) (B := B) hγ hS0 (⌈q⌉₊+1)
  have := wallC_nonneg (d := d) (B := B) hγ hS0 hA ⌈q⌉₊
  have : 0 < refGrad B := by
    unfold refGrad
    positivity
  unfold momentC
  positivity

end Positivity

/-! ### The tail -/

/-- Exponential tail of the regular law at the radius `τ/32`. -/
theorem tail_bound {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
    {d : ℕ} {γ a M b CT τ S0 : ℝ} {W : EuclidCoords ι d → ℝ} {H : ι → ι → ℝ}
    (hγ : 0 < γ) (hb : 0 < b) (hW : EuclidPotential W γ) (hR : EuclidRange W H a M)
    (hCT : 0 ≤ CT) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hgrad : ∀ x, ‖euclidSite (euclidGrad W 0) x‖ ≤ CT * τ^3) (x : ι)
    (hS : ∑ y, Real.exp (-euclidRate γ a M * dist y x) ≤ S0) (hS0 : 0 < S0)
    (hsmall : 4096 / γ * S0 * CT^2 * τ / γ ≤ 1/6)
    (hb1 : 6 * (4096 / γ) * d * S0 / τ^2 ≤ b) (hb2 : 12 * (4096 / γ) / τ^2 ≤ b) :
    euclidLaw b W {z | τ/32 < ‖euclidSite z x‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 / (12 * (4096 / γ))) * b * τ^2)) := by
  set K₀ : ℝ := 4096 / γ with hK₀
  have hK : 0 < K₀ := by positivity
  set X : ℝ := b * τ^2 / (12 * K₀) with hX
  have hτ2 : 0 < τ^2 := pow_pos hτ 2
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity), one_mul]
    exact (div_le_iff₀ hτ2).mp hb2
  set k := ⌊X⌋₊ with hk
  have hk0 : 0 < k := Nat.floor_pos.mpr hX1
  have hkX : (k : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hXk : X < k + 1 := Nat.lt_floor_add_one X
  have hD : 0 ≤ CT * τ^3 := mul_nonneg hCT (pow_nonneg hτ.le _)
  have htail := site_tail hb hW hR x (0 : EuclidCoords ι d) hD hgrad hS hk0
    (u := τ/32) (by positivity)
  have hdev : ∀ z : EuclidCoords ι d, siteDev 0 x z = ‖euclidSite z x‖ := fun z => by
    rw [siteDev, sub_zero]
  simp only [hdev] at htail
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hratio : momentBase d γ b (CT * τ^3) S0 k / (τ/32)^2 ≤ 1/2 := by
    have e : momentBase d γ b (CT * τ^3) S0 k / (τ/32)^2 =
        K₀ * S0 * CT^2 * τ^4 / γ + K₀ * d * S0 / (b * τ^2) + 2 * K₀ * k / (b * τ^2) := by
      unfold momentBase
      rw [hK₀]
      field_simp
      ring
    have t1 : K₀ * S0 * CT^2 * τ^4 / γ ≤ 1/6 := by
      refine le_trans ?_ hsmall
      have : τ^4 ≤ τ := by
        have := pow_le_pow_of_le_one hτ.le hτ1 (show 1 ≤ 4 by norm_num)
        rwa [pow_one] at this
      gcongr
    have t2 : K₀ * d * S0 / (b * τ^2) ≤ 1/6 := by
      rw [div_le_iff₀ (mul_pos hb hτ2)]
      have h := (div_le_iff₀ hτ2).mp hb1
      nlinarith
    have t3 : 2 * K₀ * k / (b * τ^2) ≤ 1/6 := by
      rw [div_le_iff₀ (mul_pos hb hτ2)]
      have h := (le_div_iff₀ (show (0:ℝ) < 12 * K₀ by positivity)).mp hkX
      nlinarith
    rw [e]
    linarith
  have h0 : 0 ≤ momentBase d γ b (CT * τ^3) S0 k / (τ/32)^2 :=
    div_nonneg (momentBase_nonneg hγ hb hS0.le _) (sq_nonneg _)
  refine (pow_le_pow_left₀ h0 hratio k).trans ?_
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e1 : (1/2 : ℝ)^k = Real.exp (-(k * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div, inv_pow]
  have e2 : -(Real.log 2 / (12 * K₀)) * b * τ^2 = -(X * Real.log 2) := by
    rw [hX]
    ring
  have e3 : (2 : ℝ) * Real.exp (-(X * Real.log 2)) =
      Real.exp (Real.log 2 + -(X * Real.log 2)) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [e1, e2, e3, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hXk.le hlog.le]

/-! ### All assertions -/

/-- The assertions of P2:L2538–2557 for a potential of the interpolated shape. -/
theorem shape_conclusion {g : Grid} {d : ℕ} {S : Shape g.X d} {β β₁ M₂ c cstar a B : ℝ}
    {Γ Γ₂ S0 b CT τ : ℝ} {P : g.X → g.X → ℝ} (N : Option ℕ)
    (hgood : S.Good (c / (g.L : ℝ)^2) β β₁ M₂ P) (hL : 0 < (g.L : ℝ))
    (hk : ∀ x, ∑ y, P x y ≤ Γ)
    (hk2 : ∀ x, ∑ y, P x y * ((siteDist x y : ℝ)^2 *
      Real.exp (cstar * siteDist x y / g.L)) ≤ Γ₂)
    (hβ1 : β * Γ ≤ c / (2 * (g.L : ℝ)^2)) (hβ2 : β * Γ₂ ≤ 1)
    (hcs : 0 < cstar) (hcsc : cstar ≤ c/2) (hcsa : cstar ≤ a) (hB : 0 ≤ B)
    (hrowa : ∀ x, ∑ y, |S.A x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B)
    (hrow : ∀ x, ∑ y, |S.A x y| ≤ 2*B+1)
    (hsite : ∀ x : g.X, ∑ y, Real.exp
      (-euclidRate (cstar / (g.L : ℝ)^2) (cstar / g.L) (B+1) * siteDist y x) ≤ S0)
    (hS0 : 0 < S0) (hb : 1 ≤ b)
    (vc : g.X → Amb d) (hvc : ∀ x, ‖vc x‖ ≤ 1/8)
    (tests : Tests) (wallCut : PassProfile 1 2) (radial : PassProfile (1/4) (1/2))
    {ηp : ℝ → ℝ} {cp Sp cw Sw : ℝ} (hp : Hump ηp cp Sp)
    (hw : ∀ m, Hump (wallSecond tests wallCut m) cw Sw)
    (hs : S.s = siteFam ηp (wallSecond tests wallCut) radial b vc N)
    {A : ℕ → ℝ} (hA0 : ∀ k, 0 ≤ A k)
    (hA : ∀ (k m : ℕ) s, ramp (wallSecond tests wallCut m) s ≤ 2 * k →
      slope (wallSecond tests wallCut m) s ≤ A k)
    (hβ₁ : β₁ ≤ 2) (hnone : N = none → β₁ = CT * τ^3)
    (hCT : 0 ≤ CT) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 4096 / (cstar / (g.L : ℝ)^2) * S0 * CT^2 * τ / (cstar / (g.L : ℝ)^2) ≤ 1/6)
    (hb1 : 6 * (4096 / (cstar / (g.L : ℝ)^2)) * d * S0 / τ^2 ≤ b)
    (hb2 : 12 * (4096 / (cstar / (g.L : ℝ)^2)) / τ^2 ≤ b) :
    EuclidPotential S.W (cstar / (g.L : ℝ)^2) ∧ ConditionalRange cstar (B+1) S.W ∧
    IsProbabilityMeasure (euclidLaw b S.W) ∧
    (∀ x, N = none → euclidLaw b S.W {z | τ/32 < ‖euclidSite z x‖} ≤
      ENNReal.ofReal (2 * Real.exp
        (-(Real.log 2 / (12 * (4096 / (cstar / (g.L : ℝ)^2)))) * b * τ^2))) ∧
    ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∀ x,
      MemLp (fun z => euclidSite z x) (p₁ : ℝ≥0∞) (euclidLaw b S.W) ∧
      euclidLp (euclidLaw b S.W) p₁ (fun z => euclidSite z x) ≤
        momentC d (cstar / (g.L : ℝ)^2) S0 B A p₁ ∧
      ∀ m : ℕ, N = some m →
        let f := fun z => 1 + wallApprox tests wallCut m
          (radialChord radial (euclidSite z x) (vc x))
        MemLp f (p₁ : ℝ≥0∞) (euclidLaw b S.W) ∧
          euclidLp (euclidLaw b S.W) p₁ f ≤
            momentC d (cstar / (g.L : ℝ)^2) S0 B A p₁ * (1+b) := by
  let : PseudoMetricSpace g.X := CompactMinimumTools.siteMetric g.fine
  set γ : ℝ := cstar / (g.L : ℝ)^2 with hγdef
  have hγ : 0 < γ := by positivity
  have hb0 : 0 < b := one_pos.trans_le hb
  obtain ⟨hpot, hcond, hER⟩ := shape_bounds hgood hL hk hk2 hβ1 hβ2 hcs hcsc hcsa hB hrowa
  have hsum : ∀ x : g.X, ∑ y, Real.exp
      (-euclidRate γ (cstar / g.L) (B+1) * dist y x) ≤ S0 := hsite
  -- the reference field
  obtain ⟨z0, hz0def⟩ : ∃ z0 : EuclidCoords g.X d,
      z0 = fun q => N.elim 0 fun _ => vc q.1 q.2 := ⟨_, rfl⟩
  have hz0none : N = none → z0 = 0 := by
    intro h
    rw [hz0def, h]
    rfl
  have hz0some : ∀ m, N = some m → ∀ y, euclidSite z0 y = vc y := by
    intro m h y
    rw [hz0def, h]
    rfl
  have hz0 : ∀ y, ‖euclidSite z0 y‖ ≤ 1/8 := by
    intro y
    cases hN : N with
    | none =>
      have e : euclidSite z0 y = 0 := by
        rw [hz0none hN]
        rfl
      rw [e, norm_zero]
      norm_num
    | some m =>
      rw [hz0some m hN]
      exact hvc y
  have hcrit : ∀ x, fderiv ℝ (S.s x) (euclidSite z0 x) = 0 := by
    intro x
    rw [hs]
    cases hN : N with
    | none => exact fderiv_const_apply _
    | some m =>
      rw [hz0some m hN]
      exact siteFam_centre hp hw vc hvc m x
  have hD0 : 0 ≤ refGrad B := by
    unfold refGrad
    positivity
  have hD₁ : β₁ + (2*B+1)/8 ≤ refGrad B := by
    unfold refGrad
    linarith
  have hgrad : ∀ x, ‖euclidSite (euclidGrad S.W z0) x‖ ≤ refGrad B := fun x =>
    shape_grad hgood z0 hcrit (δ := 1/8) (by norm_num) hz0 hrow (by linarith) hD0 x
  have hF : ∀ n : ℕ, momentBase d γ b (refGrad B) S0 n ≤ momentF d γ S0 B n := by
    intro n
    unfold momentBase momentF
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact div_le_self (by positivity) hb
  refine ⟨hpot, hcond, (EuclidNormalize.proof d γ b S.W hb0 hpot).2.2.1, fun x hN => ?_,
    fun p₁ hp₁ x => ?_⟩
  · have hgrad0 : ∀ y, ‖euclidSite (euclidGrad S.W 0) y‖ ≤ CT * τ^3 := by
      intro y
      have hzz : ∀ y, ‖euclidSite (0 : EuclidCoords g.X d) y‖ ≤ 0 := fun y => by
        have e : euclidSite (0 : EuclidCoords g.X d) y = 0 := rfl
        rw [e, norm_zero]
      refine shape_grad hgood 0 (fun x => ?_) le_rfl hzz hrow ?_
        (mul_nonneg hCT (pow_nonneg hτ.le _)) y
      · rw [← hz0none hN]
        exact hcrit x
      · rw [mul_zero, add_zero, hnone hN]
    exact tail_bound hγ hb0 hpot hER hCT hτ hτ1 hgrad0 x (hsum x) hS0 hsmall hb1 hb2
  have hFk := momentF_nonneg (d := d) (B := B) hγ hS0.le (⌈p₁⌉₊+1)
  have hCwk := wallC_nonneg (d := d) (B := B) hγ hS0.le hA0 ⌈p₁⌉₊
  set Y := 2 * (refGrad B + (refGrad B + 2 * (2*B+1)) * momentF d γ S0 B (⌈p₁⌉₊+1)) with hY
  set X := 2 * ((d:ℝ)+1) + wallC d γ S0 B A ⌈p₁⌉₊ with hX
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hC : momentC d γ S0 B A p₁ =
      (Real.sqrt (momentF d γ S0 B (⌈p₁⌉₊ + 1)) + 1) + (X + Y) := by
    unfold momentC
    rw [hX, hY]
    ring
  have hsq0 : 0 ≤ Real.sqrt (momentF d γ S0 B (⌈p₁⌉₊ + 1)) := Real.sqrt_nonneg _
  obtain ⟨hm, hle⟩ := coord_moment hb0 hpot hER hD0 hgrad hsum hF hz0 hp₁ x
  refine ⟨hm, hle.trans (by rw [hC]; linarith), fun m hN => ?_⟩
  intro f
  have hsy : ∀ y u, S.s y u = siteFn ηp radial (euclidSite z0 y) u +
      b⁻¹ * siteFn (wallSecond tests wallCut m) radial (euclidSite z0 y) u := by
    intro y u
    rw [hs, hz0some m hN, hN]
    rfl
  have hf : f = fun z => 1 + siteFn (wallSecond tests wallCut m) radial (euclidSite z0 x)
      (euclidSite z x) := by
    funext z
    change 1 + wallApprox tests wallCut m (radialChord radial (euclidSite z x) (vc x)) = _
    rw [radialChord_eq, wallApprox_eq_ramp, hz0some m hN]
    rfl
  rw [hf]
  obtain ⟨hwm, hwle⟩ := wall_lp S hgood hb0 hpot hER z0 hz0 hD0 hgrad hsum hF radial hp (hw m)
    hsy hA0 (fun k s h => hA k m s h) hrow hD₁ (p := p₁) x
  refine ⟨hwm, hwle.trans ?_⟩
  have e : 2 * (d + 1 + b * (refGrad B + (refGrad B + 2 * (2*B+1)) *
        momentF d γ S0 B (⌈p₁⌉₊ + 1))) + wallC d γ S0 B A ⌈p₁⌉₊ = X + b * Y := by
    rw [hX, hY]
    ring
  refine e.le.trans ?_
  rw [hC]
  nlinarith [mul_nonneg hb0.le hX0,
    mul_nonneg (show 0 ≤ Real.sqrt (momentF d γ S0 B (⌈p₁⌉₊ + 1)) + 1 by positivity)
      (show (0:ℝ) ≤ 1 + b by linarith)]

end SigmaModel.ConditionalInterpolation
