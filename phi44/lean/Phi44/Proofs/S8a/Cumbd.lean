module

public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S8a.Cumbd.Differentiation
import Phi44.Proofs.S8a.Cumbd.Energy
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.S7b.Cumul.Rates
import Phi44.Proofs.S7b.Ord5.Setup
import Mathlib.Order.Filter.Finite

/-! Lemma 8.8, cumulants of the perturbation, paper lines 1932–1947. -/

open Filter Finset MeasureTheory
open scoped Matrix ContDiff Topology

namespace Phi44.Proofs

private theorem cumbd_fderiv_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hd : Differentiable ℝ F) (he : ∀ x, F (-x) = F x) : fderiv ℝ F 0 = 0 := by
  ext v
  have ha := (hd (-0)).hasFDerivAt.comp (0 : E) (hasFDerivAt_id (0 : E)).neg
  have hf : F ∘ (Neg.neg : E → E) = F := funext he
  rw [hf] at ha
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) (ha.unique (hd 0).hasFDerivAt)
  simp only [neg_zero, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at hv
  simp only [zero_apply]
  linarith only [hv]

/-- Lemma 8.8 from the large-base cumulant bound and the conditional-law identities. -/
public theorem perturbationCumulants_of (h1 : Phi44.CumulantBounds.LargeBase.Stmt)
    (h2 : Phi44.JointCumulant.DerivCoarse.Stmt) (h3 : Phi44.InterpolatedStep.Stmt)
    (_h4 : Phi44.EnergyExpansion.Stmt) (h5 : Phi44.GaussianReference.Stmt) :
    Phi44.PerturbationCumulants.Stmt := by
  classical
  have henergy := Cumbd.energy_bounds h5
  obtain ⟨c, hc, hco⟩ := mixtureCoercivity
  unfold CumulantBounds.LargeBase.Stmt at h1
  unfold InterpolatedStep.Stmt at h3
  unfold PerturbationCumulants.Stmt
  obtain ⟨c₀, ⟨hLarge, hCo⟩, hc₀⟩ :=
    ((h1.and hco).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  filter_upwards [hLarge, hCo, h3] with ϱ hLarge hCo hI
  filter_upwards [hLarge, hCo, hI] with κ hLarge hCo hI
  filter_upwards [hLarge, hCo, hI] with δ hLarge hCo hI
  filter_upwards [hLarge, hCo, hI] with Λ hLarge hCo hI
  obtain ⟨ζ, hCo, hζ⟩ := (hCo.and (show ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ from self_mem_nhdsWithin)).exists
  have hρcut : 0 < min 1 (c₀ / 792) := lt_min zero_lt_one (div_pos hc₀.1 (by norm_num))
  filter_upwards [hLarge, hCo, hI, henergy, Ioo_mem_nhdsGT hρcut] with ρ hLarge hCo hI hEnergy hρ
  obtain ⟨εcut, hεcut, hLarge⟩ := hLarge
  obtain ⟨L, hL, hEnergy⟩ := hEnergy
  have hρ1 : ρ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.le.trans (min_le_left _ _)⟩
  have hbCases := Filter.eventually_all.mpr fun i : Fin 9 =>
    Filter.eventually_all.mpr fun j : Fin 8 =>
      hLarge (i.val + 3) (j.val + 1) (by omega) (by omega) 1 le_rfl ρ hρ1
  filter_upwards [hbCases, hCo, hI, eventually_ge_atTop (3 : ℕ)] with b hbCases hCo hI hb
  intro _ hodd
  choose D hD hCumul using hbCases
  let S := ∑ i, ∑ j, D i j
  have hS (i : Fin 9) (j : Fin 8) : D i j ≤ S := by
    exact (single_le_sum (fun j _ => (hD i j).le) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, D i j) (fun i _ => sum_nonneg fun j _ => (hD i j).le) (mem_univ i))
  have hS₀ : 0 ≤ S := (hD 0 0).le.trans (hS 0 0)
  obtain ⟨ε, hCo, hε⟩ := (hCo.and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin)).exists
  let ε₁ := min ε (εcut b)
  have he₁ : 0 < ε₁ := lt_min hε (hεcut b)
  filter_upwards [hI hodd, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hI hθ
  have hθ' : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [hI] with Λ' hI
  filter_upwards [hI] with ς hI
  intro Q _ hQ
  let C := L + S
  have hLC : L ≤ C := le_add_of_nonneg_right hS₀
  refine ⟨C, add_pos_of_pos_of_nonneg hL hS₀, ?_⟩
  intro A hA
  refine ⟨L * (A + 3), by positivity, ?_⟩
  intro K hK K' hK'
  let g₀ := min ((ε₁ / K) ^ 2 / 2) ((K')⁻¹ / 2)
  have hg₀ : 0 < g₀ := lt_min (by positivity) (by positivity)
  filter_upwards [hI Q hQ K hK A hA K' hK', Ioo_mem_nhdsGT hg₀] with g hI hg
  intro M stop m hm H ν r gm a ha haA hw
  let N := levelSide Q b M (m + 1)
  let t := stop.sched m
  have hN : Even N := hQ.2.2.1.mul_right _
  have hgₘ := hw.2.2.2.2.1
  have hg₂ := hw.2.2.2.2.2.1
  have hK'gₘ : K' * gm ≤ 1 := by
    have hg' := hg.2.le.trans (min_le_right ((ε₁ / K) ^ 2 / 2) ((K')⁻¹ / 2))
    have hg'' : gm ≤ (K')⁻¹ := by linarith only [hg₂, hg']
    exact (mul_le_mul_of_nonneg_left hg'' hK'.le).trans_eq (mul_inv_cancel₀ hK'.ne')
  have hεsmall : K * Real.sqrt gm ≤ ε₁ := by
    have hg' := hg.2.le.trans (min_le_left ((ε₁ / K) ^ 2 / 2) ((K')⁻¹ / 2))
    have hsq : gm ≤ (ε₁ / K) ^ 2 := by linarith only [hg₂, hg']
    have hs := (Real.sqrt_le_iff).mpr ⟨(div_pos he₁ hK).le, hsq⟩
    simpa only [mul_comm] using (le_div_iff₀ hK).mp hs
  have hcst := (hI M stop m hm H ν r gm a ha haA hw).2.1.2
  have hcoords := hw.2.2.1
  constructor
  · intro l hl k hk hk8 u hu F Kj hF h₁ h₂
    have hl' : l = 2 ∨ l = 3 := by simpa using hl
    let V := interpEnergy b m (b * N) ν t H u
    have hMix := hcst u hu
    have hMixCo := cumulant_mixture_mono (hεsmall.trans (min_le_left _ _)) hMix
    have ⟨hV, hcoerc⟩ := hCo θ hθ' Λ' ς hodd N hN m V hMixCo
    have hc' : 0 < c * ((b : ℝ) ^ 2)⁻¹ := by positivity
    have hH p := (ordFive_coercive_potential hV.1 hc.le
      (ordFive_unweighted_coercivity hc₀.1.le hζ.le hcoerc) p).2
    have hV₀ : fderiv ℝ V 0 = 0 := by
      apply cumbd_fderiv_even (hV.1.differentiable (by simp))
      intro φ
      simp only [V, interpEnergy, stepV, refQuad, hcoords.1.2.2.2.1,
        Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hFexp j := Cumbd.exp_growth_of_first hρ.1.le (hF j).1 (h₁ j)
    have hdiff := h2 b N V _ hc' hV hH l (by omega) F hFexp
    have hMom (p : TorusField N) : HasJointMoments (conditionalLaw b V p) F := by
      simpa only [Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id] using
        (hdiff.2.2 0 p Fin.elim0).1
    refine ⟨fun p => ⟨hdiff.1 p, hMom p⟩, hdiff.2.1.of_le (by simp), ?_⟩
    intro p ys
    obtain ⟨n, e, G, hlocal, hcontract⟩ := Cumbd.local_family (k := k) F Kj hF h₁ h₂
    let i : Fin 9 := ⟨l + k - 3, by omega⟩
    let j : Fin 8 := ⟨k - 1, by omega⟩
    have hi : i.val + 3 = l + k := by dsimp [i]; omega
    have hj : j.val + 1 = k := by dsimp [j]; omega
    have hOne := hCumul i j (εcut b) ⟨hεcut b, le_rfl⟩ θ hθ' Λ' ς hodd N hN m V
      (cumulant_mixture_mono (hεsmall.trans (min_le_right _ _)) hMix) hV₀
    rw [hi, hj] at hOne
    have hbound := (hOne n e (Fin.append Kj (fun _ : Fin k => 1)) G (fun _ => (blockAvg b N)ᵀ)
      hlocal (fun _ x y => ordFive_block_bound hb hc₀.2.le x y) p ys).2.2
    rw [hcontract, Fin.prod_univ_add] at hbound
    simp only [Fin.append_left, Fin.append_right, prod_const_one, mul_one] at hbound
    have hderiv := Cumbd.iterated_insert h2 hc' hV hH (by omega) F hFexp k p ys
    have hKj j : 0 ≤ Kj j := by
      have hh := hlocal (Fin.castAdd k j)
      simpa only [Fin.append_left] using hh.nonneg
    have hprod : 0 ≤ ∏ j, Kj j := prod_nonneg fun j _ => hKj j
    have hrate : 2 * ρ ≤ cumulantRate c₀ (l + k) k := by
      have hlk : ((l + k : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (show l + k ≤ 11 by omega)
      have hkR : (k : ℝ) + 1 ≤ 9 := by exact_mod_cast (show k + 1 ≤ 9 by omega)
      have hden : 4 * ((l + k : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ 396 := by
        calc
          _ ≤ (4 : ℝ) * 11 * 9 := by gcongr
          _ = _ := by norm_num
      unfold cumulantRate
      calc
        _ ≤ c₀ / 396 := by linarith only [hρ.2.le.trans (min_le_right (1 : ℝ) (c₀ / 792))]
        _ ≤ _ := div_le_div_of_nonneg_left hc₀.1.le (by positivity) hden
    change |derivEntry k (fun q => jointCumulant (conditionalLaw b V q) F) p ys| ≤ _
    rw [hderiv]
    exact hbound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ((hS i j).trans (le_add_of_nonneg_left hL.le)) hprod)
      (Cumbd.envelope_rate hrate ys p) (Cumbd.envelope_nonneg _ _ _)
      (mul_nonneg (hL.le.trans hLC) hprod))
  · intro i hi
    have hrem := hw.2.2.2.1
    obtain ⟨hQ₁, hV₂, hV₄, hVr, hV⟩ := hEnergy b m (b * N) hb hodd
      (hN.mul_left _) θ t ν r gm K' A a H hgₘ hK' hK'gₘ (zero_le_one.trans hA) haA
      hw.2.2.2.2.2.2.2 hrem i hi
    refine ⟨?_, ?_, ?_, ?_, hV⟩
    · exact fun φ ys => (hQ₁ φ ys).trans (mul_le_mul_of_nonneg_right hLC (Cumbd.envelope_nonneg _ _ _))
    · exact fun φ ys => (hV₂ φ ys).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLC (abs_nonneg _)) (Cumbd.envelope_nonneg _ _ _))
    · exact fun φ ys => (hV₄ φ ys).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLC hgₘ.le) (Cumbd.envelope_nonneg _ _ _))
    · exact fun φ ys => (hVr φ ys).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC hK'.le) (sq_nonneg _))
        (Cumbd.envelope_nonneg _ _ _))

end Phi44.Proofs
