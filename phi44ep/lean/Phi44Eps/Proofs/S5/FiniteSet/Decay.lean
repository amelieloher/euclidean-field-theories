module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FiniteSet.Factor
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.FiniteSet.Uniform
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Decay
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.Covariance
import Phi44Eps.Proofs.S5.Lebowitz.Moments
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Lemma 5.7(ii): exponential decay of the cumulants

Paper `paper/phi44eps.tex`, lines 994–1022. By Lemma 5.7(i) for a cube of bounded size, `∑_x G_R(x) e^{s|x|} ≤ K` on `ℤ³` and on every torus of side at least `2L+1`, with `L`, `s`, `K` depending on `R₁` and
`C_χ` only. Two groups of the points at a distance of at least `r/(2n)`, `r = max_i |x_i|`, give `V_n(0,x₂,…,x_{2n}) ≤ C e^{-sr/(2n)}`, and the sum with the weight `e^{cr}`, `c = s/(4n)`, converges. The
argument covers `n = 1` too.

* `finiteSetTestDecay`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FiniteSet

/-- The last step of the proof, on `ℤ³` and on tori: exponential decay of the two-point function gives (e.ferro.decay). -/
private theorem tsum_cumulant_le {X : Type} [AddCommGroup X] {n : X → ℝ} (hn0 : n 0 = 0) (hn : ∀ x, 0 ≤ n x) (hadd : ∀ x y, n (x + y) ≤ n x + n y)
    {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hGr : GriffithsInequalities μ) (hC : CovarianceBound μ) (hG : GaussianMomentBounds μ)
    (hinv : ∀ x y, pairMoment μ x y = twoPoint μ (y - x)) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hdec : ∀ z, twoPoint μ z ≤ K * Real.exp (-(s * n z)))
    {m : ℕ} (hm : 2 ≤ m) :
    ∑' x : PinnedFamily X m, ENNReal.ofReal (signedCumulant μ x.1) * ENNReal.ofReal (Real.exp (s / (2 * m) * ⨆ i, n (x.1 i))) ≤
      ENNReal.ofReal (cumulantConst m K * K) * (∑' y, ENNReal.ofReal (Real.exp (-(s / (2 * m) / m * n y)))) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hD := cumulantConst_nonneg m hK
  refine le_trans ?_ (mul_le_mul_right (tsum_pinned_exp_le n (by omega) (by positivity : 0 ≤ s / (2 * m))) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i => n (x.1 i))
  set r := ⨆ i, n (x.1 i)
  obtain ⟨S, hS, hS', hgap⟩ := exists_groups hm (d := fun i => n (x.1 i)) (fun i => hn _) (i₀ := ⟨0, by omega⟩) (i₁ := i₁) (by rw [x.2 _ rfl, hn0])
  simp only [hi₁] at hgap
  have hM (y : X) : pairMoment μ y y ≤ K := by
    have h := hdec 0
    rwa [hn0, mul_zero, neg_zero, Real.exp_zero, mul_one, ← sub_self y, ← hinv] at h
  have hV := (le_abs_self _).trans (abs_signedCumulant_le hμ hGr hC hG hK hM x.1 hS hS' (δ := K * Real.exp (-(s * (r / m)))) (by positivity) fun i hi j hj => by
    rw [hinv]
    refine (hdec _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs.le))) hK)
    have h1 := hadd (x.1 i) (x.1 j - x.1 i)
    rw [add_sub_cancel] at h1
    linarith [hgap i hi j hj])
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hD hK)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

/-- **(e.ferro.decay) for `n = 1`**, with constants that depend only on `R₁` and `C_χ`. -/
private theorem exists_decay (R₁ Cchi : ℝ) : ∃ s > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ,
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ ENNReal.ofReal Cchi →
      ∑' x : Site, ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) x) * ENNReal.ofReal (Real.exp (s * siteNorm x)) ≤ ENNReal.ofReal K ∧
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∑ x : TorusSite N, ENNReal.ofReal (twoPoint (torusCutLaw N ε g lam R 0) x) * ENNReal.ofReal (Real.exp (s * torusNorm x)) ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC⟩ := interactionDecay 2 R₁
  obtain ⟨L, s, hs, hs1, H⟩ := exists_test (abs_nonneg C) (le_max_right Cchi 0)
  set X := max Cchi 0
  have hX : 0 ≤ X := le_max_right _ _
  refine ⟨s, hs, 4 * (X * Real.exp (3 * L)), by positivity, 2 * L + 1, fun ε hε g lam R hgb hR hR₁ hχ => ?_⟩
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hJ := ((interactionIncreases ε hε lam).1 _ hR').1
  have eJ : cutInteraction ε lam (ENNReal.ofReal R) = interactionKernel ε lam (cutKernel ε R) := by
    simp [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le]
  have hχ' : ∑' x, ENNReal.ofReal (twoPoint (freeState g (-lam) (cutInteraction ε lam (ENNReal.ofReal R)) 0) x) ≤ ENNReal.ofReal X := by
    rw [eJ]
    exact hχ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨h1, h2⟩ := hC ε hε lam 2 R le_rfl hR hR₁
  have hE : ∑' z : Site, (if z = 0 then 0 else ENNReal.ofReal (cutInteraction ε lam (ENNReal.ofReal R) z) * ENNReal.ofReal (Real.exp (2 * siteNorm z))) ≤
      ENNReal.ofReal |C| := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h2.trans (le_abs_self C)))
    rw [← eJ] at h1 ⊢
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z => ?_) h1]
    · refine tsum_congr fun z => ?_
      split_ifs with hz
      · simp
      · rw [ENNReal.ofReal_mul (hJ.2.1 z hz)]
    · split_ifs with hz
      · exact le_rfl
      · exact mul_nonneg (hJ.2.1 z hz) (Real.exp_pos _).le
  obtain ⟨n, hn, hρ⟩ := H g (-lam) _ hgb hJ hχ' hE
  have h0 : (0 : Site) ∈ box n := Fintype.mem_piFinset.2 fun k => by simp
  have hρ1 : exitWeight g (-lam) (cutInteraction ε lam (ENNReal.ofReal R)) (box n) (fun x => Real.exp (s * siteNorm x)) < 1 :=
    hρ.trans_lt (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))
  obtain ⟨-, h3, h4⟩ := finiteSetTestCriterion ε hε g lam (ENNReal.ofReal R) hgb hR' (box n) s h0 hs.le hρ1
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn
  -- the right side of the test
  have hbound : (1 - exitWeight g (-lam) (cutInteraction ε lam (ENNReal.ofReal R)) (box n) (fun x => Real.exp (s * siteNorm x)))⁻¹ *
      ∑ x ∈ box n, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam (ENNReal.ofReal R) (box n)) x) * ENNReal.ofReal (Real.exp (s * siteNorm x)) ≤
        ENNReal.ofReal (4 * (X * Real.exp (3 * L))) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hX]
    refine mul_le_mul' ?_ ?_
    · have h5 : ENNReal.ofReal (1 / 4) ≤ 1 - exitWeight g (-lam) (cutInteraction ε lam (ENNReal.ofReal R)) (box n) (fun x => Real.exp (s * siteNorm x)) := by
        refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hρ 1)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      refine (ENNReal.inv_le_inv.2 h5).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    · calc _ ≤ ∑ x ∈ box n, ENNReal.ofReal (twoPoint (freeState g (-lam) (cutInteraction ε lam (ENNReal.ofReal R)) 0) x) * ENNReal.ofReal (Real.exp (3 * L)) := by
            refine sum_le_sum fun x hx => mul_le_mul' (ENNReal.ofReal_le_ofReal (Sources.pairMoment_boxLaw_le hgb hJ _ 0 x))
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
            have h6 := siteNorm_le_of_mem_box hx
            have h7 := siteNorm_nonneg x
            nlinarith
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_left ((ENNReal.sum_le_tsum _).trans hχ') _
  have eT (N : ℕ) [NeZero N] : torusCutLawTop N ε g lam (ENNReal.ofReal R) 0 = torusCutLaw N ε g lam R 0 := by
    simp [torusCutLawTop, torusCutKernelTop, ENNReal.toReal_ofReal hR.le]
  rw [cutLawTop_ofReal ε g lam hR] at h3
  refine ⟨h3.trans hbound, fun N _ hN => ?_⟩
  have h5 := h4 N (embedsInTorus_of_cube fun x hx => inTorusCube_of_mem_box (by omega) hx)
  rw [eT N] at h5
  exact h5.trans hbound

/-- One term of a sum with an exponential weight. -/
private theorem le_of_weight {a K t : ℝ} (hK : 0 ≤ K) (h : ENNReal.ofReal a * ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal K) : a ≤ K * Real.exp (-t) := by
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff hK] at h
  rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]

end FiniteSet

open FiniteSet

/-- **Lemma 5.7(ii)** (`l.ferro.test`, line 990). -/
theorem finiteSetTestDecay : Phi44Eps.FiniteSetTest.partDecay.Stmt := by
  intro R₁ Cchi n hn
  obtain ⟨s, hs, K, hK, N₀, H⟩ := exists_decay R₁ Cchi
  set m := 2 * n with hm
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set A : ℝ≥0∞ := ENNReal.ofReal (cumulantConst m K * K) * (∑' y : Site, ENNReal.ofReal (Real.exp (-(s / (2 * m) / m * siteNorm y)))) ^ m with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top (tsum_exp_siteNorm_lt_top (by positivity))).ne
  refine ⟨s / (2 * m), by positivity, max N₀ A.toReal, fun ε hε g lam R hgb hR hR₁ hχ => ?_⟩
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hAC : A ≤ ENNReal.ofReal (max N₀ A.toReal) := (ENNReal.ofReal_toReal hAt).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨h1, h2⟩ := H ε hε g lam R hgb hR hR₁ hχ
  have hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
    have h := ((interactionIncreases ε hε lam).1 _ hR').1
    simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le] using h
  obtain ⟨hex, hI⟩ := freeStateInequalities g (-lam) _ hgb hJ
  refine ⟨hex, ?_, fun N _ hN => ?_⟩
  · refine (tsum_cumulant_le siteNorm_zero siteNorm_nonneg Sources.siteNorm_add_le hI.expMoments hI.griffiths hI.covariance hI.gaussian
      (Sources.pairMoment_freeState_eq hgb hJ) hK hs (fun z => ?_) hm2).trans hAC
    exact le_of_weight hK ((ENNReal.le_tsum z).trans h1)
  · have hN₀ : N₀ ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    have h3 := h2 N hN₀
    have hF : IsFerromagnetic (torusCutInteraction N ε lam (ENNReal.ofReal R)) := ((interactionIncreases ε hε lam).2.2 N).1 _ hR'
    have eT : torusCutLaw N ε g lam R 0 = ferroLaw g (-lam) (torusCutInteraction N ε lam (ENNReal.ofReal R)) 0 := by
      simp [torusCutInteraction, torusCutKernelTop, ENNReal.toReal_ofReal hR.le, torusLaw]
    have hinv (x y : TorusSite N) : pairMoment (torusCutLaw N ε g lam R 0) x y = twoPoint (torusCutLaw N ε g lam R 0) (y - x) := by
      rw [eT]
      exact torus_pairMoment_eq x y
    obtain ⟨hμ, hGr⟩ := (correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hgb hF
    have hC := (correlationInequalitiesCovariance (TorusSite N) g (-lam) _ hgb hF).2
    have hG := (correlationInequalitiesMoments (TorusSite N) g (-lam) _ hgb hF).2.2.1
    rw [← eT] at hμ hGr hC hG
    refine (tsum_cumulant_le torusNorm_zero torusNorm_nonneg torusNorm_add_le hμ hGr hC hG hinv hK hs (fun z => ?_) hm2).trans (le_trans ?_ hAC)
    · exact le_of_weight hK ((single_le_sum (f := fun x : TorusSite N => ENNReal.ofReal (twoPoint (torusCutLaw N ε g lam R 0) x) *
        ENNReal.ofReal (Real.exp (s * torusNorm x))) (fun _ _ => zero_le) (mem_univ z)).trans h3)
    · refine mul_le_mul_right (pow_le_pow_left' ?_ m) _
      exact ENNReal.tsum_comp_le_tsum_of_injective torusRep_injective fun y : Site => ENNReal.ofReal (Real.exp (-(s / (2 * m) / m * siteNorm y)))

end Phi44Eps.Proofs
