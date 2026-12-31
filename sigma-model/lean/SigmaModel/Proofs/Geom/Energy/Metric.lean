module

public import SigmaModel.Statements.Geom.Profile
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differential of the rational insertion chart, P2:L3982, L4146–4152. -/

public section

namespace SigmaModel.InsertionEnergyAux

noncomputable section

private theorem sq2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private theorem sq3 (u : Amb 3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- The rational sphere chart with a variable real amplitude. -/
def rational (u : E2) (a : ℝ) : Amb 3 :=
  WithLp.toLp 2 ![2 * a * u 0 / (‖u‖ ^ 2 + a ^ 2),
    -2 * a * u 1 / (‖u‖ ^ 2 + a ^ 2), (‖u‖ ^ 2 - a ^ 2) / (‖u‖ ^ 2 + a ^ 2)]

theorem profile_eq_rational (ψ : ℝ → ℝ) (R t : ℝ) (A : E2 ≃L[ℝ] E2) :
    insertionProfile ψ R t A = fun x => rational (A x) (t * ψ (‖x‖ / R)) := by
  funext x
  rfl

theorem rational_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {u : E → E2} {a : E → ℝ} (hu : ContDiff ℝ n u) (ha : ContDiff ℝ n a)
    (hd : ∀ x, ‖u x‖ ^ 2 + a x ^ 2 ≠ 0) :
    ContDiff ℝ n (fun x => rational (u x) (a x)) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu
  have hn := hu.norm_sq ℝ
  have hden := hn.add (ha.pow 2)
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((contDiff_const.mul ha).mul h0).div hden hd
  · exact ((contDiff_const.mul ha).mul h1).div hden hd
  · exact (hn.sub (ha.pow 2)).div hden hd

private theorem metric_algebra (x y a v w b : ℝ) (h : x ^ 2 + y ^ 2 + a ^ 2 ≠ 0) :
    let d := x ^ 2 + y ^ 2 + a ^ 2
    let e := 2 * x * v + 2 * y * w + 2 * a * b
    ((2 * (a * v + b * x) * d - 2 * a * x * e) / d ^ 2) ^ 2 +
      ((-2 * (a * w + b * y) * d - (-2 * a * y) * e) / d ^ 2) ^ 2 +
      (((2 * x * v + 2 * y * w - 2 * a * b) * d -
        (x ^ 2 + y ^ 2 - a ^ 2) * e) / d ^ 2) ^ 2 =
      4 * ((a * v - b * x) ^ 2 + (a * w - b * y) ^ 2) / d ^ 2 := by
  dsimp only
  field_simp
  ring

/-- Pullback of the spherical metric along the rational chart. -/
theorem rational_metric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E2} {a : E → ℝ} {x : E}
    {U : E →L[ℝ] E2} {B : E →L[ℝ] ℝ}
    (hu : HasFDerivAt u U x) (ha : HasFDerivAt a B x)
    (hd : ‖u x‖ ^ 2 + a x ^ 2 ≠ 0)
    (hq : DifferentiableAt ℝ (fun z => rational (u z) (a z)) x) (v : E) :
    ‖fderiv ℝ (fun z => rational (u z) (a z)) x v‖ ^ 2 =
      4 * ‖a x • U v - B v • u x‖ ^ 2 / (‖u x‖ ^ 2 + a x ^ 2) ^ 2 := by
  let c : ℝ → E := fun s => x + s • v
  have hc : HasDerivAt c v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id 0).smul_const v)
    simpa only [c, id_eq, zero_add, one_smul] using h
  have hcx : c 0 = x := by simp [c]
  have hu' := hu.comp_hasDerivAt_of_eq 0 hc hcx.symm
  have ha' := ha.comp_hasDerivAt_of_eq 0 hc hcx.symm
  have hq' := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hcx.symm
  let z := fun s => u (c s)
  let k := fun s => a (c s)
  let p := fun s => rational (z s) (k s)
  let V := fderiv ℝ (fun z => rational (u z) (a z)) x v
  have hzu : HasDerivAt z (U v) 0 := hu'
  have hka : HasDerivAt k (B v) 0 := ha'
  have hp : HasDerivAt p V 0 := hq'
  have hz0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hzu
  have hz1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hzu
  have hz0' : HasDerivAt (fun s => z s 0) (U v 0) 0 := hz0
  have hz1' : HasDerivAt (fun s => z s 1) (U v 1) 0 := hz1
  have hN := (hz0'.fun_pow 2).fun_add (hz1'.fun_pow 2)
  have hD := hN.fun_add (hka.fun_pow 2)
  have hD0 : z 0 0 ^ 2 + z 0 1 ^ 2 + k 0 ^ 2 ≠ 0 := by
    simpa [z, k, hcx, ← sq2] using hd
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hp
  change HasDerivAt (fun s => p s 0) (V 0) 0 at hp0
  change HasDerivAt (fun s => p s 1) (V 1) 0 at hp1
  change HasDerivAt (fun s => p s 2) (V 2) 0 at hp2
  have h0 := ((hka.const_mul 2).fun_mul hz0').fun_div hD hD0
  have h1 := ((hka.const_mul (-2)).fun_mul hz1').fun_div hD hD0
  have h2 := (hN.fun_sub (hka.fun_pow 2)).fun_div hD hD0
  have e0 := hp0.unique (by simpa only [p, rational, sq2, Function.comp_def,
    PiLp.toLp_apply, Matrix.cons_val_zero] using h0)
  have e1 := hp1.unique (by simpa only [p, rational, sq2, Function.comp_def,
    PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using h1)
  have e2 := hp2.unique (by simpa only [p, rational, sq2, Function.comp_def,
    PiLp.toLp_apply, Matrix.cons_val] using h2)
  change ‖V‖ ^ 2 = _
  rw [sq3, sq2]
  change V 0 = _ at e0
  change V 1 = _ at e1
  change V 2 = _ at e2
  simp only [z, k, hcx, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] at e0 e1 e2
  rw [e0, e1, e2]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [sq2 (u x)] at hd ⊢
  convert metric_algebra (u x 0) (u x 1) (a x) (U v 0) (U v 1) (B v) hd using 1
  ring

end
end SigmaModel.InsertionEnergyAux
