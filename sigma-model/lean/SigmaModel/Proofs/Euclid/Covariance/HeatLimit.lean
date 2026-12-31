module

public import SigmaModel.Proofs.Euclid.Covariance.HeatTools
public import SigmaModel.Proofs.Euclid.Covariance.GibbsPairing
public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convergence of the scalar heat pairing
P2:L2621. Couple the fixed starting point to a stationary starting point
using the same noise. Polynomial growth is controlled by stationary moments.
-/

public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidCovariance

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem polynomial_difference (f : EuclidCoords ι d → ℝ)
    (hf : Bg.HasPolynomialJets f) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ a b,
      ‖f a - f b‖ ≤ C * (1+‖b‖+‖a-b‖)^k * ‖a-b‖ := by
  obtain ⟨C,k,hC,h⟩ := hf.2 1
  refine ⟨C,k,hC,fun a b => ?_⟩
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Metric.closedBall b ‖a-b‖)
    (fun x _ => (hf.1.differentiable (by simp)).differentiableAt) ?_
    (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [← norm_iteratedFDeriv_one]
  refine (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
  linarith [norm_le_norm_sub_add x b]

omit [DecidableEq ι] in
theorem contraction_sup {N : EuclidNoise ι d} {X : EuclidFlow N} {γ : ℝ}
    (hc : ∀ ξ z u t, 0 ≤ t →
      ‖(WithLp.toLp 2 (X ξ z t - X ξ u t) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
        Real.exp (-γ * t) * ‖(WithLp.toLp 2 (z-u) : EuclideanSpace ℝ (EuclidCoord ι d))‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ z u t, 0 ≤ t →
      ‖X ξ z t - X ξ u t‖ ≤ Real.exp (-γ*t) * D * ‖z-u‖ := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : EuclidCoord ι d => ℝ)).symm
  let D := ‖(L : EuclidCoords ι d →L[ℝ] EuclideanSpace ℝ (EuclidCoord ι d))‖
  refine ⟨D,norm_nonneg _,fun ξ z u t ht => ?_⟩
  refine (sup_norm_le_euclidean _).trans ((hc ξ z u t ht).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L : EuclidCoords ι d →L[ℝ]
    EuclideanSpace ℝ (EuclidCoord ι d)).le_opNorm _) (Real.exp_nonneg _)

omit [DecidableEq ι] in
private theorem difference_decay (f : EuclidCoords ι d → ℝ)
    (hf : Bg.HasPolynomialJets f) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ (a b z y : EuclidCoords ι d) (e : ℝ),
      0 ≤ e → e ≤ 1 → ‖a-b‖ ≤ e*D*‖z-y‖ →
      ‖f a - f b‖ ≤ C * e * (1+‖z‖)^k * ((1+‖y‖)^(2*k) + (1+‖b‖)^(2*k)) := by
  obtain ⟨C,k,hC,hdiff⟩ := polynomial_difference f hf
  refine ⟨C * (1+D)^k * D,k+1,by positivity,fun a b z y e he he1 hab => ?_⟩
  let Z := 1+‖z‖
  let Y := 1+‖y‖
  let B := 1+‖b‖
  let R := Z*Y*B
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [norm_nonneg z]
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [norm_nonneg y]
  have hB : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg b]
  have hZY : 1 ≤ Z*Y := one_le_mul_of_one_le_of_one_le hZ hY
  have hR : 0 ≤ R := by dsimp [R, Z, Y, B]; positivity
  have hZY' : ‖z-y‖ ≤ Z*Y := by
    refine (norm_sub_le z y).trans ?_
    dsimp [Z, Y]
    nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg y)]
  have hze : ‖a-b‖ ≤ e*D*R :=
    hab.trans (mul_le_mul_of_nonneg_left (hZY'.trans
      (le_mul_of_one_le_right (by positivity) hB)) (by positivity))
  have hB' : B ≤ R := by
    dsimp [R]
    exact le_mul_of_one_le_left (by positivity) hZY
  have hAB : 1+‖b‖+‖a-b‖ ≤ (1+D)*R := by
    have h' : e*D*R ≤ D*R := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) he1
    nlinarith [hze.trans h', hB']
  have hpow : (Y*B)^(k+1) ≤ Y^(2*(k+1)) + B^(2*(k+1)) := by
    rw [mul_pow, two_mul, pow_add Y (k+1) (k+1), pow_add B (k+1) (k+1)]
    nlinarith [sq_nonneg (Y^(k+1)-B^(k+1))]
  calc
    _ ≤ C * (1+‖b‖+‖a-b‖)^k * ‖a-b‖ := hdiff a b
    _ ≤ C * ((1+D)*R)^k * (e*D*R) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAB _) hC)
        hze (norm_nonneg _) (by positivity)
    _ = C * (1+D)^k * D * e * Z^(k+1) * (Y*B)^(k+1) := by
      simp only [mul_pow, pow_succ, R]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem stationary_heat_bound (b γ : ℝ) (W f : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ) (hf : Bg.HasPolynomialJets f)
    (N : EuclidNoise ι d) (X : EuclidFlow N) (hN : N.IsBrownian b)
    (hX : X.IsSolution N W)
    (hc : ∀ ξ z u t, 0 ≤ t →
      ‖(WithLp.toLp 2 (X ξ z t - X ξ u t) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
        Real.exp (-γ*t) * ‖(WithLp.toLp 2 (z-u) : EuclideanSpace ℝ (EuclidCoord ι d))‖)
    (hi : letI := N.space
      ∀ t, 0 ≤ t →
        ((euclidLaw b W).prod N.law).map (fun p => X p.2 p.1 t) = euclidLaw b W) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ t z, 0 ≤ t →
      ‖euclidHeat N X f t z - ∫ y, f y ∂euclidLaw b W‖ ≤
        C * Real.exp (-γ*t) * (1+‖z‖)^k := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  let μ := euclidLaw b W
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  obtain ⟨D,hD,hcontr⟩ := contraction_sup hc
  obtain ⟨C,k,hC,hdec⟩ := difference_decay f hf D hD
  let R := fun y : EuclidCoords ι d => (1+‖y‖)^(2*k)
  have hR : Integrable R μ :=
    integrable_shifted_power (fun l => by simpa using gibbs_norm_moments b γ W hb hW l)
      (fun _ => norm_nonneg _) 1 (by norm_num) (2*k)
  have hRm : Measurable R := by dsimp [R]; fun_prop
  have hR0 : 0 ≤ ∫ y, R y ∂μ := integral_nonneg fun _ => by dsimp [R]; positivity
  refine ⟨C * (2 * ∫ y, R y ∂μ), k, by positivity, ?_⟩
  intro t z ht
  let A := fun p : EuclidCoords ι d × N.Ω => X p.2 z t
  let B := fun p : EuclidCoords ι d × N.Ω => X p.2 p.1 t
  have hAm : Measurable A := hX.1.comp
    (measurable_snd.prodMk (measurable_const.prodMk measurable_const))
  have hBm : Measurable B := hX.1.comp
    (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
  have hMP : MeasurePreserving B (μ.prod N.law) μ := ⟨hBm, hi t ht⟩
  have hbR : Integrable (fun p => R (B p)) (μ.prod N.law) :=
    (hMP.integrable_comp hRm.aestronglyMeasurable).mpr hR
  have hFi : Integrable f μ :=
    memLp_one_iff_integrable.mp ((EuclidNormalize.proof d γ b W hb hW).2.2.2 _ hf 1)
  have hfB : Integrable (fun p => f (B p)) (μ.prod N.law) :=
    (hMP.integrable_comp hf.1.continuous.measurable.aestronglyMeasurable).mpr hFi
  let q := C * Real.exp (-γ*t) * (1+‖z‖)^k
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hE : Real.exp (-γ*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by have := hW.1; nlinarith)
  have hbound (p : EuclidCoords ι d × N.Ω) :
      ‖f (A p)-f (B p)‖ ≤ q * (R p.1 + R (B p)) :=
    hdec _ _ z p.1 _ (Real.exp_nonneg _) hE (hcontr p.2 z p.1 t ht)
  have hM : Integrable (fun p => q * (R p.1 + R (B p))) (μ.prod N.law) :=
    ((hR.comp_fst N.law).add hbR).const_mul _
  have hdI : Integrable (fun p => f (A p) - f (B p)) (μ.prod N.law) :=
    hM.mono' ((hf.1.continuous.measurable.comp hAm).sub
      (hf.1.continuous.measurable.comp hBm)).aestronglyMeasurable (ae_of_all _ hbound)
  have hfA : Integrable (fun p => f (A p)) (μ.prod N.law) :=
    (hdI.add hfB).congr (ae_of_all _ fun p => sub_add_cancel _ _)
  have hea : (∫ p, f (A p) ∂μ.prod N.law) = euclidHeat N X f t z := by
    change (∫ p : EuclidCoords ι d × N.Ω, (fun ξ => f (X ξ z t)) p.2 ∂μ.prod N.law) = _
    calc
      _ = μ.real univ • ∫ ξ, f (X ξ z t) ∂N.law :=
        integral_fun_snd (μ := μ) (ν := N.law) (fun ξ => f (X ξ z t))
      _ = _ := by rw [probReal_univ, one_smul]; rfl
  have heb (g : EuclidCoords ι d → ℝ) (hg : Measurable g) :
      (∫ p, g (B p) ∂μ.prod N.law) = ∫ y, g y ∂μ := by
    have he := integral_map (μ := μ.prod N.law) (f := g)
      hBm.aemeasurable hg.aestronglyMeasurable
    rw [hMP.map_eq] at he
    exact he.symm
  have h := norm_integral_le_of_norm_le hM (ae_of_all _ hbound)
  rw [integral_sub hfA hfB, hea, heb f hf.1.continuous.measurable] at h
  rw [integral_const_mul, integral_add (hR.comp_fst N.law) hbR,
    integral_fun_fst, probReal_univ, one_smul, heb R hRm] at h
  refine h.trans_eq ?_
  dsimp [q]
  ring

theorem heat_pairing_limit (b γ : ℝ) (W f h : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ) (hh : Bg.HasPolynomialJets h)
    (P : ℝ → EuclidCoords ι d → ℝ)
    (hP : ∀ t, 0 ≤ t → Bg.HasPolynomialJets (P t))
    (hdec : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ t z, 0 ≤ t →
      ‖P t z - ∫ y, f y ∂euclidLaw b W‖ ≤ C * Real.exp (-γ*t) * (1+‖z‖)^k) :
    Tendsto (fun t => ∫ z, P t z * h z ∂euclidLaw b W) atTop
      (𝓝 ((∫ y, f y ∂euclidLaw b W) * ∫ z, h z ∂euclidLaw b W)) := by
  let μ := euclidLaw b W
  let m := ∫ y, f y ∂μ
  obtain ⟨C,k,hC,hdec⟩ := hdec
  obtain ⟨A,l,hA,hbound⟩ := hh.2 0
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  have hE : Tendsto (fun t : ℝ => Real.exp (-γ*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hW.1)).mpr
      tendsto_id)
  have hlim (z : EuclidCoords ι d) : Tendsto (fun t => P t z) atTop (𝓝 m) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply squeeze_zero_norm' (a := fun t => C * Real.exp (-γ*t) * (1+‖z‖)^k)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdec t z ht
    · simpa only [mul_zero, zero_mul] using (hE.const_mul C).mul_const ((1+‖z‖)^k)
  let R := fun z : EuclidCoords ι d => 1+‖z‖
  let M := fun z => C*A*R z^(k+l) + ‖m‖ * A * R z^l
  have hpow (j : ℕ) : Integrable (fun z => R z ^ j) μ :=
    integrable_shifted_power (fun j => by simpa using gibbs_norm_moments b γ W hb hW j)
      (fun _ => norm_nonneg _) 1 (by norm_num) j
  have hM : Integrable M μ := ((hpow _).const_mul _).add ((hpow _).const_mul _)
  have hMb (t : ℝ) (ht : 0 ≤ t) (z : EuclidCoords ι d) : ‖P t z * h z‖ ≤ M z := by
    have hZ := hbound z
    rw [norm_iteratedFDeriv_zero] at hZ
    have he : Real.exp (-γ*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have := hW.1; nlinarith)
    have hp : ‖P t z‖ ≤ C * R z^k + ‖m‖ := by
      refine (norm_le_norm_sub_add (P t z) m).trans ?_
      have hd := hdec t z ht
      change ‖P t z - m‖ ≤ C * Real.exp (-γ*t) * R z^k at hd
      have hd' : ‖P t z - m‖ ≤ C * R z^k :=
        hd.trans (mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC)
          (by dsimp [R]; positivity))
      exact add_le_add_left hd' _
    rw [norm_mul]
    refine (mul_le_mul hp hZ (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [M]
    rw [pow_add]
    ring
  have hm : ∀ᶠ t in atTop, AEStronglyMeasurable (fun z => P t z * h z) μ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((hP t ht).1.continuous.mul hh.1.continuous).aestronglyMeasurable
  have hmb : ∀ᶠ t in atTop, ∀ᵐ z ∂μ, ‖P t z * h z‖ ≤ M z := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ae_of_all _ (hMb t ht)
  have h := tendsto_integral_filter_of_dominated_convergence (F := fun t z => P t z * h z)
    M hm hmb hM (ae_of_all _ fun z => (hlim z).mul_const (h z))
  rw [integral_const_mul] at h
  exact h

end

end SigmaModel.EuclidCovariance
