module

public import SigmaModel.Proofs.Del.RefinementEstimates.CellGeometry
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# DelRefinementEstimates: gradient change between adjacent meshes
Use a common physical displacement of order g^(3/4) in the two affine fields.
The value and second-difference estimates give the rate of P2:L4463.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Del Compact MeasureTheory

private theorem mesh_comparison_scales {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) :
    let m := Nat.ceil (g^(-(1/4 : ℝ)))
    let δ := g*m
    0 < m ∧ g^(3/4 : ℝ) ≤ δ ∧ δ ≤ 2 ∧
    ((m+1 : ℕ) : ℝ)^2*g^(4/5 : ℝ) ≤ 9*g^(3/10 : ℝ) ∧
    ((L*m+1 : ℕ) : ℝ)^2*(g/L)^(4/5 : ℝ) ≤ 9*(L : ℝ)^2*g^(3/10 : ℝ) := by
  let t := g^(-(1/4 : ℝ))
  let m := Nat.ceil t
  have ht : 0 < t := by positivity
  have ht₁ : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg₁ (by norm_num)
  have hm : 0 < m := Nat.ceil_pos.mpr ht
  have hceil : t ≤ (m : ℝ) := Nat.le_ceil _
  have hm₂ : (m : ℝ) ≤ 2*t := by
    have hh := (Nat.ceil_lt_add_one ht.le).le
    linarith only [hh, ht₁]
  have hgt : g*t = g^(3/4 : ℝ) := by
    dsimp [t]
    rw [mul_comm, ← Real.rpow_add_one hg.ne']
    norm_num
  have hgexp : g^(3/4 : ℝ) ≤ 1 :=
    Real.rpow_le_one hg.le hg₁ (by norm_num)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have htL : 1 ≤ (L : ℝ)*t := one_le_mul_of_one_le_of_one_le hL' ht₁
  have ht₂ : t^2*g^(4/5 : ℝ) = g^(3/10 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_add hg]
    norm_num
  have hm₃ : (m : ℝ)+1 ≤ 3*t := by linarith only [hm₂, ht₁]
  have hmL : (L : ℝ)*m+1 ≤ 3*L*t := by
    nlinarith only [mul_le_mul_of_nonneg_left hm₂ (show (0 : ℝ) ≤ L by positivity), htL]
  have hh : (g/L)^(4/5 : ℝ) ≤ g^(4/5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hg.le hL') (by norm_num)
  refine ⟨hm, hgt ▸ mul_le_mul_of_nonneg_left hceil hg.le, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hm₂ hg.le
    nlinarith only [h, hgt, hgexp]
  · change ((m+1 : ℕ) : ℝ)^2*g^(4/5 : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (3*t)^2*g^(4/5 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm₃ _) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc, ht₂]; norm_num
  · change (((L*m+1 : ℕ) : ℝ)^2)*(g/L)^(4/5 : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (3*L*t)^2*g^(4/5 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hmL _) hh (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc, ht₂]; ring

private theorem norm_three_sq {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have h := (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans (by
    nlinarith only [sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖y‖-‖z‖), sq_nonneg (‖x‖-‖z‖)])

private theorem derivative_comparison {B : Set E2} {f g F G : E2 → Amb 3}
    {i : Fin 2} {Q A A' : ℝ} {μ : Measure E2}
    (hμ : μ B < ⊤)
    (hF : IntegrableOn (fun z => ‖fderiv ℝ f z (EuclideanSpace.single i 1)-F z‖^2) B μ)
    (hG : IntegrableOn (fun z => ‖fderiv ℝ g z (EuclideanSpace.single i 1)-G z‖^2) B μ)
    (hmF : ∫ z in B, ‖fderiv ℝ f z (EuclideanSpace.single i 1)-F z‖^2 ∂μ ≤ A)
    (hmG : ∫ z in B, ‖fderiv ℝ g z (EuclideanSpace.single i 1)-G z‖^2 ∂μ ≤ A')
    (hQ : ∀ᵐ z ∂μ.restrict B, ‖F z-G z‖^2 ≤ Q) :
    let e := fun z => ‖(fderiv ℝ f z-fderiv ℝ g z) (EuclideanSpace.single i 1)‖^2
    IntegrableOn e B μ ∧ ∫ z in B, e z ∂μ ≤ 3*(A+A'+(μ B).toReal*Q) := by
  let e := fun z => ‖(fderiv ℝ f z-fderiv ℝ g z) (EuclideanSpace.single i 1)‖^2
  let a := fun z => ‖fderiv ℝ f z (EuclideanSpace.single i 1)-F z‖^2
  let a' := fun z => ‖fderiv ℝ g z (EuclideanSpace.single i 1)-G z‖^2
  have hp : ∀ᵐ z ∂μ.restrict B, e z ≤ 3*(a z+a' z+Q) := by
    filter_upwards [hQ] with z hz
    have he : (fderiv ℝ f z-fderiv ℝ g z) (EuclideanSpace.single i 1) =
        (fderiv ℝ f z (EuclideanSpace.single i 1)-F z) +
        (G z-fderiv ℝ g z (EuclideanSpace.single i 1)) + (F z-G z) := by
      rw [sub_apply]
      abel
    dsimp only [e]
    rw [he]
    refine (norm_three_sq _ _ _).trans ?_
    rw [norm_sub_rev (G z)]
    linarith only [hz]
  have hiQ : IntegrableOn (fun _ : E2 => Q) B μ :=
    integrableOn_const hμ.ne
  have hi : IntegrableOn (fun z => 3*(a z+a' z+Q)) B μ :=
    ((hF.add hG).add hiQ).const_mul 3
  have hmeas : Measurable e := by
    unfold e
    simp only [sub_apply]
    exact ((measurable_fderiv_apply_const ℝ f _).sub
      (measurable_fderiv_apply_const ℝ g _)).norm.pow_const 2
  have heI : IntegrableOn e B μ := hi.mono' hmeas.aestronglyMeasurable
    (hp.mono fun z hz => by
      rw [Real.norm_of_nonneg (show 0 ≤ e z from sq_nonneg _)]
      exact hz)
  refine ⟨heI, (integral_mono_ae heI hi hp).trans ?_⟩
  have hA₀ : IntegrableOn a B μ := hF
  have hA₁ : IntegrableOn a' B μ := hG
  have hadd : IntegrableOn (fun z => a z+a' z) B μ := hA₀.add hA₁
  rw [integral_const_mul, integral_add hadd hiQ, integral_add hA₀ hA₁, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  change (∫ z in B, a z ∂μ) ≤ A at hmF
  change (∫ z in B, a' z ∂μ) ≤ A' at hmG
  linarith only [hmF, hmG]

/-- A common physical difference quotient compares two successive affine samples. -/
theorem adjacent_gradient_bound {R R' L : ℕ} [NeZero R] [NeZero R']
    (hL : 1 ≤ L) {g d B₀ B₁ : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hd : 0 ≤ d) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (z : E2) (o o₁ : Site R R) (o' o₂ : Site R' R')
    (u : Config (Site R R) 3) (v : Config (Site R' R') 3) :
    let h := g/L
    let f := affineField h o u
    let f' := affineField g o' v
    let r := Nat.ceil ((d+6)/h)
    let r' := Nat.ceil ((d+6)/g)
    o₁ = meshSite o (meshIndex h z) → o₂ = meshSite o' (meshIndex g z) →
    2*r < R → 2*r' < R' →
    secondDifferenceSq o₁ r u ≤ B₀*h^(4/5 : ℝ) →
    secondDifferenceSq o₂ r' v ≤ B₀*g^(4/5 : ℝ) →
    (∀ w ∈ Metric.closedBall z (d+2), ‖f w-f' w‖ ≤ B₁*g^(9/10 : ℝ)) →
    ∀ i : Fin 2,
      let e := fun w => ‖(fderiv ℝ f w-fderiv ℝ f' w) (EuclideanSpace.single i 1)‖^2
      IntegrableOn e (Metric.closedBall z d) ∧
      ∫ w in Metric.closedBall z d, e w ≤
        3*(9216*((L : ℝ)^2+1)*B₀+Real.pi*d^2*(4*B₁^2))*g^(3/10 : ℝ) := by
  dsimp only
  rintro rfl rfl hR hR' hu hv hclose i
  let h := g/L
  let f := affineField h o u
  let f' := affineField g o' v
  let B := Metric.closedBall z d
  let m := Nat.ceil (g^(-(1/4 : ℝ)))
  let δ := g*m
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hh : 0 < h := by dsimp [h]; positivity
  have hh₁ : h ≤ 1 := (div_le_self hg.le hL').trans hg₁
  have hδ : 0 < δ := by
    dsimp [δ, m]
    have hm : 0 < Nat.ceil (g^(-(1/4 : ℝ))) := Nat.ceil_pos.mpr (by positivity)
    positivity
  obtain ⟨hm, hδlo, hδhi, hs, hs'⟩ := mesh_comparison_scales hg hg₁ hL
  change δ ≤ 2 at hδhi
  have hmul : h*((L*m : ℕ) : ℝ) = δ := by
    dsimp [h, δ]
    push_cast
    field_simp
  obtain ⟨S, hS, hinj, hroom⟩ := exists_cells hh hh₁ hd o z (L*m) (hmul.trans_le hδhi) hR i
  obtain ⟨S', hS', hinj', hroom'⟩ := exists_cells hg hg₁ hd o' z m hδhi hR' i
  obtain ⟨hF, hFb⟩ := integral_quotient_error hh u o _ _ (Nat.mul_pos (by omega) hm)
    i B S hS Metric.isClosed_closedBall.measurableSet hinj hroom
  obtain ⟨hG, hGb⟩ := integral_quotient_error hg v o' _ _ hm
    i B S' hS' Metric.isClosed_closedBall.measurableSet hinj' hroom'
  let F := fun w => δ⁻¹ • (f (w+δ • EuclideanSpace.single i 1)-f w)
  let G := fun w => δ⁻¹ • (f' (w+δ • EuclideanSpace.single i 1)-f' w)
  have hFb' := hFb.trans
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ (1024:ℝ)*((L*m+1 : ℕ) : ℝ)^2 by positivity))
  have hGb' := hGb.trans
    (mul_le_mul_of_nonneg_left hv (show 0 ≤ (1024:ℝ)*((m+1 : ℕ) : ℝ)^2 by positivity))
  have h₁ : (∫ w in B, ‖fderiv ℝ f w (EuclideanSpace.single i 1)-F w‖^2) ≤
      9216*(L : ℝ)^2*B₀*g^(3/10 : ℝ) := by
    dsimp only at hFb'
    rw [hmul] at hFb'
    have hn := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 1024*B₀ by positivity)
    exact hFb'.trans (by linarith only [hn])
  have h₂ : (∫ w in B, ‖fderiv ℝ f' w (EuclideanSpace.single i 1)-G w‖^2) ≤
      9216*B₀*g^(3/10 : ℝ) := by
    have hn := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1024*B₀ by positivity)
    exact hGb'.trans (by linarith only [hn])
  have hq : ∀ᵐ w ∂volume.restrict B, ‖F w-G w‖^2 ≤ 4*B₁^2*g^(3/10 : ℝ) := by
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
      (Filter.Eventually.of_forall fun w hw => ?_)
    let w' := w+δ • EuclideanSpace.single i 1
    have hw0 : dist w z ≤ d := hw
    have hw' : w' ∈ Metric.closedBall z (d+2) := by
      have hs₀ : dist w' w = δ := by
        rw [dist_eq_norm]
        simp [w', norm_smul, abs_of_pos hδ]
      exact (dist_triangle w' w z).trans (by linarith only [hw0, hs₀, hδhi])
    have hw₀ : w ∈ Metric.closedBall z (d+2) := hw0.trans (by linarith)
    have hdif : ‖F w-G w‖ ≤ 2*B₁*g^(9/10 : ℝ)/δ := by
      have he : F w-G w = δ⁻¹ • ((f w'-f' w')-(f w-f' w)) := by
        dsimp [F, G, w']
        simp only [smul_sub]
        abel
      rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hclose w' hw') (hclose w hw₀))) (by positivity)).trans_eq (by ring)
    have hpow : ‖F w-G w‖ ≤ 2*B₁*g^(3/20 : ℝ) := by
      refine hdif.trans ?_
      apply (div_le_iff₀ hδ).2
      have hs₀ := mul_le_mul_of_nonneg_left hδlo (show 0 ≤ 2*B₁*g^(3/20 : ℝ) by positivity)
      rw [mul_assoc, ← Real.rpow_add hg] at hs₀
      norm_num at hs₀
      exact hs₀
    refine (pow_le_pow_left₀ (norm_nonneg _) hpow 2).trans_eq ?_
    have hsquare : (g^(3/20 : ℝ))^2 = g^(3/10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      norm_num
    rw [mul_pow, mul_pow, hsquare]
    norm_num
  have hvol : volume B = ENNReal.ofReal (Real.pi*d^2) := by
    change volume (Metric.closedBall z d) = _
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hd,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hF' : IntegrableOn (fun w => ‖fderiv ℝ f w (EuclideanSpace.single i 1)-F w‖^2) B := by
    have hk : h*((L*⌈g^(-(1/4 : ℝ))⌉₊ : ℕ) : ℝ) = δ := hmul
    rw [hk] at hF
    exact hF
  obtain ⟨hi, hb⟩ := derivative_comparison
    (show volume B < ⊤ by rw [hvol]; exact ENNReal.ofReal_lt_top) hF' hG h₁ h₂ hq
  use hi
  refine hb.trans_eq ?_
  rw [hvol, ENNReal.toReal_ofReal (by positivity)]
  ring

end SigmaModel.DelRefinementEstimates

