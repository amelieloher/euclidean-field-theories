module

public import Phi44Eps.Proofs.Foundations.PressureSecond.Finite
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Lattice
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.UniformLimit.Susceptibility
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The variance per site in infinite volume

Paper `paper/phi44eps.tex`, lines 324–328 and 5360. The second derivative of `log Z` in `Λ` is a sum over the sites `x ∈ Λ` of `siteSum` for the free law in `Λ - x`
(`sum_pairCov_eq`), where `siteSum μ = ∑_{y,u,w} K(y) K(w) cov(φ(0)φ(y), φ(u)φ(u+w))`. By e.ferro.cov and the monotonicity in the mass, all these series have the majorant
`2 G(0) |K(y)| |K(w)| (G(u) + G(u+w))`, with the two-point function `G` at one smaller mass `a` with `χ(a) < ∞`. So they converge as `Λ ↑ ℤ³`, and the limit is continuous in the mass.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureSecond

/-- `∑_{y,u,w} K(y) K(w) cov(φ(0)φ(y), φ(u)φ(u+w))`, the variance per site of `∑ K(x-y) φ(x) φ(y)`. -/
@[expose] noncomputable def siteSum (K : Site → ℝ) (μ : Measure Field) : ℝ :=
  ∑' t : Site × Site × Site, K t.1 * K t.2.2 * pairCov μ 0 t.1 t.2.1 (t.2.1 + t.2.2)

/-- The majorant of the terms of `siteSum`, with a two-point function `G`. -/
@[expose] noncomputable def siteMajorant (K G : Site → ℝ) (t : Site × Site × Site) : ℝ :=
  |K t.1| * |K t.2.2| * (2 * (G 0 * (G t.2.1 + G (t.2.1 + t.2.2))))

theorem summable_siteMajorant {K G : Site → ℝ} (hK : Summable K) (hG : Summable G) (h0 : ∀ x, 0 ≤ G x) : Summable (siteMajorant K G) := by
  have hK' := hK.abs
  have hK0 (x : Site) : 0 ≤ |K x| := abs_nonneg _
  have h1 : Summable fun p : Site × Site => G p.1 * |K p.2| := hG.mul_of_nonneg hK' h0 hK0
  let e : Site × Site ≃ Site × Site :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : Summable fun p : Site × Site => G (p.1 + p.2) * |K p.2| := e.summable_iff.2 h1
  have h3 := hK'.mul_of_nonneg (h1.add h2) hK0 fun p => add_nonneg (mul_nonneg (h0 _) (hK0 _)) (mul_nonneg (h0 _) (hK0 _))
  refine (h3.mul_left (2 * G 0)).congr fun t => ?_
  simp only [siteMajorant]
  ring

/-! ### Reorganisation of the finite sum -/

/-- The sum over `Λ` in the second derivative of `log Z`, site by site. -/
theorem sum_pairCov_eq {K : Site → ℝ} (hK : ∀ x, K (-x) = K x) (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) :
    ∑ x : Λ, ∑ y : Λ, ∑ u : Λ, ∑ v : Λ, K (x - y) * K (u - v) * pairCov (boxLaw g b J Λ 0) x y u v =
      ∑ x ∈ Λ, siteSum K (boxLaw g b J (shifted Λ x) 0) := by
  rw [← sum_coe_sort Λ]
  refine sum_congr rfl fun x _ => ?_
  set f : Site × Site × Site → ℝ := fun t => K (x - t.1) * K (t.2.1 - t.2.2) * pairCov (boxLaw g b J Λ 0) x t.1 t.2.1 t.2.2 with hf
  let e : Site × Site × Site ≃ Site × Site × Site :=
    { toFun := fun t => (x + t.1, x + t.2.1, x + (t.2.1 + t.2.2))
      invFun := fun t => (-x + t.1, -x + t.2.1, -t.2.1 + t.2.2)
      left_inv := fun t => by
        ext1
        · simp
        · ext1 <;> simp [add_assoc]
      right_inv := fun t => by
        ext1
        · simp
        · ext1 <;> simp [add_assoc] }
  have h1 : siteSum K (boxLaw g b J (shifted Λ x) 0) = ∑' t, f t := by
    rw [siteSum, ← e.tsum_eq f]
    refine tsum_congr fun t => ?_
    have e1 : (x : Site) - (x + t.1) = -t.1 := by abel
    have e2 : (x : Site) + t.2.1 - (x + (t.2.1 + t.2.2)) = -t.2.2 := by abel
    simp only [hf, e, Equiv.coe_fn_mk, e1, e2, hK, pairCov_boxLaw_shift]
  rw [h1, tsum_eq_sum (s := Λ ×ˢ Λ ×ˢ Λ) fun t ht => ?_]
  · simp only [sum_product, hf]
    rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_coe_sort Λ]
  · simp only [hf]
    rw [pairCov_boxLaw_of_notMem g b J fun h => ht (mem_product.2 ⟨h.2.1, mem_product.2 ⟨h.2.2.1, h.2.2.2⟩⟩), mul_zero]

/-! ### The kernel of the slope -/

variable {ε : ℝ} {g : ℝ≥0∞} {a : ℝ}

theorem slopeKernel_neg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (x : Site) : slopeKernel ε g (-x) = slopeKernel ε g x := by
  unfold slopeKernel
  split_ifs
  · exact (Limits.isInteractionKernel_cutInteraction hε 0 ENNReal.zero_lt_top).1 x
  · simp only [neg_eq_zero]

theorem summable_slopeKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : Summable (slopeKernel ε g) := by
  unfold slopeKernel
  split_ifs
  · exact (Limits.isInteractionKernel_cutInteraction hε 0 ENNReal.zero_lt_top).2.2
  · exact (hasSum_ite_eq (0 : Site) (1 : ℝ)).summable

/-! ### The majorant for the laws of the paper -/

section Majorant

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (ha : IsFerroParam g (-a)) (hχ : chiTop ε g a ⊤ < ⊤)
include hε ha

omit ha in
private theorem kernel (l : ℝ) : IsInteractionKernel (cutInteraction ε l ⊤) := Limits.isInteractionKernel_cutInteraction hε l ENNReal.zero_lt_top

private theorem twoPoint_nonneg (x : Site) : 0 ≤ twoPoint (cutLawTop ε g a ⊤ 0) x := Sources.pairMoment_freeState_nonneg ha (kernel hε a) 0 x

private theorem pair_eq (x y : Site) : pairMoment (cutLawTop ε g a ⊤ 0) x y = twoPoint (cutLawTop ε g a ⊤ 0) (y - x) :=
  Sources.pairMoment_freeState_eq ha (kernel hε a) x y

private theorem pair_le (x y : Site) : pairMoment (cutLawTop ε g a ⊤ 0) x y ≤ twoPoint (cutLawTop ε g a ⊤ 0) 0 := by
  have hexp : HasExpMoments (cutLawTop ε g a ⊤ 0) := (freeStateLimit g (-a) _ ha (kernel hε a)).2.1
  have hi (z w : Site) : Integrable (fun φ : Field => φ z * φ w) (cutLawTop ε g a ⊤ 0) := by
    simpa [Fin.prod_univ_two] using FreeInequalities.integrable_prod hexp univ ![z, w]
  have h1 : pairMoment (cutLawTop ε g a ⊤ 0) x y ≤ (pairMoment (cutLawTop ε g a ⊤ 0) x x + pairMoment (cutLawTop ε g a ⊤ 0) y y) / 2 := by
    simp only [pairMoment]
    rw [← integral_add (hi x x) (hi y y), ← integral_div]
    exact integral_mono (hi x y) (((hi x x).add (hi y y)).div_const 2) fun φ => by
      simp only
      nlinarith [sq_nonneg (φ x - φ y)]
  rw [pair_eq hε ha x x, pair_eq hε ha y y, sub_self, sub_self] at h1
  linarith

/-- The terms of `siteSum` have the majorant with the two-point function at the smaller mass `a`, for all free laws in finite sets. -/
theorem abs_term_box_le {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hal : a ≤ lam) (Λ : Finset Site) (t : Site × Site × Site) :
    |slopeKernel ε g t.1 * slopeKernel ε g t.2.2 * pairCov (cutBoxLaw ε g lam ⊤ Λ) 0 t.1 t.2.1 (t.2.1 + t.2.2)| ≤
      siteMajorant (slopeKernel ε g) (twoPoint (cutLawTop ε g a ⊤ 0)) t := by
  have hle (x : Site) : cutInteraction ε lam ⊤ x ≤ cutInteraction ε a ⊤ x := by
    rw [Limits.cutInteraction_add ε lam, Limits.cutInteraction_add ε a]
    split_ifs <;> linarith
  have h1 := pairCov_boxLaw_nonneg hlam (kernel hε lam) Λ 0 t.1 t.2.1 (t.2.1 + t.2.2)
  have h2 := pairCov_boxLaw_le hlam (kernel hε lam) (kernel hε a) (neg_le_neg hal) hle Λ 0 t.1 t.2.1 (t.2.1 + t.2.2)
  rw [abs_mul, abs_mul, cutBoxLaw, abs_of_nonneg h1, siteMajorant]
  refine mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pair_le hε ha t.1 (t.2.1 + t.2.2)) (twoPoint_nonneg hε ha t.2.1)
  have h4 := mul_le_mul_of_nonneg_left (pair_le hε ha t.1 t.2.1) (twoPoint_nonneg hε ha (t.2.1 + t.2.2))
  change twoPoint (cutLawTop ε g a ⊤ 0) t.2.1 * pairMoment (cutLawTop ε g a ⊤ 0) t.1 (t.2.1 + t.2.2) +
    twoPoint (cutLawTop ε g a ⊤ 0) (t.2.1 + t.2.2) * pairMoment (cutLawTop ε g a ⊤ 0) t.1 t.2.1 ≤ _
  linarith

omit ha in
private theorem tendsto_pairCov_box {lam : ℝ} (hlam : IsFerroParam g (-lam)) (x y u v : Site) :
    Tendsto (fun Λ : Finset Site => pairCov (cutBoxLaw ε g lam ⊤ Λ) x y u v) atTop (𝓝 (pairCov (cutLawTop ε g lam ⊤ 0) x y u v)) :=
  have h {m : ℕ} (z : Fin m → Site) := FreeInequalities.tendsto_spinMoment hlam (kernel hε lam) univ z
  (h _).sub ((h _).mul (h _))

/-- The same majorant for the free states. -/
theorem abs_term_le {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hal : a ≤ lam) (t : Site × Site × Site) :
    |slopeKernel ε g t.1 * slopeKernel ε g t.2.2 * pairCov (cutLawTop ε g lam ⊤ 0) 0 t.1 t.2.1 (t.2.1 + t.2.2)| ≤
      siteMajorant (slopeKernel ε g) (twoPoint (cutLawTop ε g a ⊤ 0)) t :=
  le_of_tendsto' ((tendsto_pairCov_box hε hlam _ _ _ _).const_mul _).abs fun Λ => abs_term_box_le hε ha hlam hal Λ t

include hχ

theorem summable_majorant : Summable (siteMajorant (slopeKernel ε g) (twoPoint (cutLawTop ε g a ⊤ 0))) := by
  have h0 := twoPoint_nonneg hε ha
  refine summable_siteMajorant (summable_slopeKernel hε) ?_ h0
  exact (ENNReal.summable_toReal hχ.ne).congr fun u => ENNReal.toReal_ofReal (h0 u)

/-- The sums for the free laws in finite sets are bounded, uniformly in the set and in the mass. -/
theorem abs_siteSum_box_le {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hal : a ≤ lam) (Λ : Finset Site) :
    |siteSum (slopeKernel ε g) (cutBoxLaw ε g lam ⊤ Λ)| ≤ ∑' t, siteMajorant (slopeKernel ε g) (twoPoint (cutLawTop ε g a ⊤ 0)) t := by
  rw [siteSum, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (summable_majorant hε ha hχ).hasSum fun t => abs_term_box_le hε ha hlam hal Λ t

/-- The sums converge as `Λ ↑ ℤ³`. -/
theorem tendsto_siteSum_box {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hal : a ≤ lam) :
    Tendsto (fun Λ : Finset Site => siteSum (slopeKernel ε g) (cutBoxLaw ε g lam ⊤ Λ)) atTop (𝓝 (siteSum (slopeKernel ε g) (cutLawTop ε g lam ⊤ 0))) :=
  tendsto_tsum_of_dominated_convergence (summable_majorant hε ha hχ) (fun _ => (tendsto_pairCov_box hε hlam _ _ _ _).const_mul _)
    (.of_forall fun Λ t => abs_term_box_le hε ha hlam hal Λ t)

/-- The sum for the free state is continuous in the mass. -/
theorem continuousAt_siteSum {lam : ℝ} (hlam : IsFerroParam g (-lam)) (hal : a < lam) :
    ContinuousAt (fun l => siteSum (slopeKernel ε g) (cutLawTop ε g l ⊤ 0)) lam := by
  have hev : ∀ᶠ l in 𝓝 lam, IsFerroParam g (-l) ∧ a ≤ l := by
    have h1 : ∀ᶠ l in 𝓝 lam, g = ⊤ → 0 < -l := by
      by_cases hg : g = ⊤
      · filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds (neg_pos.1 (hlam.2 hg))] with l hl _ using neg_pos.2 hl
      · exact .of_forall fun _ h => absurd h hg
    filter_upwards [h1, lt_mem_nhds hal] with l h2 h3 using ⟨⟨hlam.1, h2⟩, h3.le⟩
  have hP : ParamsConverge (𝓝 lam) (fun _ => ε) (fun _ => g) (fun l => l) (fun _ => ⊤) ε g lam ⊤ :=
    UniformLimit.paramsConverge_const (Q := fun l : ℝ => (l, (⊤ : ℝ≥0∞))) (q := (lam, ⊤)) hε (tendsto_id.prodMk_nhds tendsto_const_nhds)
      (hev.mono fun _ hl => ⟨hl.1, ENNReal.zero_lt_top⟩) ⟨hlam, ENNReal.zero_lt_top⟩
  have hχ' : chiTop ε g lam ⊤ < ⊤ :=
    ((freeLawLimitsMonotone ε hε g a ⊤ ha ENNReal.zero_lt_top).2.2.2.2 ⊤ lam ENNReal.zero_lt_top le_rfl hal.le hlam).1.trans_lt hχ
  have hm {m : ℕ} (z : Fin m → Site) := (Limits.limitFamily_lattice hP).tendsto_spinMoment hP hχ' z
  exact tendsto_tsum_of_dominated_convergence (summable_majorant hε ha hχ) (fun _ => ((hm _).sub ((hm _).mul (hm _))).const_mul _)
    (hev.mono fun l hl t => abs_term_le hε ha hl.1 hl.2 t)

end Majorant

end Phi44Eps.Proofs.PressureSecond
