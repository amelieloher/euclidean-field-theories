module

public import Phi44Eps.Statements.Foundations.FndA.OneSite
import Phi44Eps.Proofs.Foundations.FerroContinuity.OneSpin
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Blocks.Products
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite ferromagnets are continuous in their parameters, up to the Ising model

Paper `paper/phi44eps.tex`, lines 1041–1043. The diagonal of `J` goes into the laws `oneSpin` of the sites. These converge, so their products converge
(`productLimitWithGaussianBound`), and the entries off the diagonal and the field are a change of density by `exp(ferroExponent K h)`, which converges with a Gaussian bound.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FerroContinuity

variable {X : Type} [Fintype X]

/-- The matrix `J` with the diagonal replaced by zero. -/
private noncomputable def offDiag (J : Matrix X X ℝ) : Matrix X X ℝ := open Classical in fun x y => if x = y then 0 else J x y

/-- The product of the laws of the single spins, with the diagonal entries of `J`. -/
private noncomputable def spinProduct (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) : Measure (X → ℝ) := Measure.pi fun x => oneSpin g b (J x x)

private theorem ferroExponent_eq (J : Matrix X X ℝ) (h φ : X → ℝ) :
    ferroExponent J h φ = (∑ x, J x x / 2 * φ x ^ 2) + ferroExponent (offDiag J) h φ := by
  classical
  have h1 : ∀ x, ∑ y, J x y * φ x * φ y = J x x * φ x ^ 2 + ∑ y, offDiag J x y * φ x * φ y := fun x => by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), ← Finset.sum_erase_add (s := Finset.univ) (fun y => offDiag J x y * φ x * φ y) (Finset.mem_univ x)]
    have h2 : ∑ y ∈ Finset.univ.erase x, offDiag J x y * φ x * φ y = ∑ y ∈ Finset.univ.erase x, J x y * φ x * φ y :=
      Finset.sum_congr rfl fun y hy => by simp [offDiag, (Finset.ne_of_mem_erase hy).symm]
    rw [h2]
    simp only [offDiag, ite_true]
    ring
  simp only [ferroExponent, h1, Finset.sum_add_distrib, add_div, Finset.sum_div]
  rw [add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The product of the laws of the single spins is the reference measure with the density `exp(∑ J(x,x)φ(x)²/2)`, normalised. -/
private theorem spinProduct_eq {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) :
    spinProduct g b J = (ferroRef g b X).tilted fun φ => ∑ x, J x x / 2 * φ x ^ 2 := by
  have hp : ∀ x, IsProbabilityMeasure (oneSpin g b (J x x)) := fun x => isProbabilityMeasure_oneSpin hg b _
  refine Measure.pi_eq fun s hs => ?_
  have hZ : ∫ φ : X → ℝ, Real.exp (∑ x, J x x / 2 * φ x ^ 2) ∂ferroRef g b X = ∏ x, ∫ s, Real.exp (J x x / 2 * s ^ 2) ∂singleSpin g b := by
    simp_rw [Real.exp_sum]
    exact integral_fintype_prod_eq_prod fun x s => Real.exp (J x x / 2 * s ^ 2)
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs), hZ, ferroRef, Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum, ← Finset.prod_div_distrib]
  rw [integral_fintype_prod_eq_prod fun x s => Real.exp (J x x / 2 * s ^ 2) / ∫ s, Real.exp (J x x / 2 * s ^ 2) ∂singleSpin g b,
    ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg fun s => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun x _ => (tilted_apply_eq_ofReal_integral' _ (hs x)).symm

/-- The law of the ferromagnet is the product of the laws of the single spins with the density `exp(½⟨φ,Kφ⟩ + ⟨h,φ⟩)`, normalised; `K` is `J` off the diagonal. -/
private theorem integral_ferroLaw_eq {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂ferroLaw g b J h = (∫ φ, F φ * Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct g b J) /
      ∫ φ, Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct g b J := by
  set Z := ∫ φ : X → ℝ, Real.exp (∑ x, J x x / 2 * φ x ^ 2) ∂ferroRef g b X with hZ
  have hd : ∀ φ : X → ℝ, ∑ x, J x x / 2 * φ x ^ 2 = ferroExponent (Matrix.of fun x y => J x y - offDiag J x y) 0 φ := fun φ => by
    have h1 := ferroExponent_eq J 0 φ
    have h2 : ferroExponent (Matrix.of fun x y => J x y - offDiag J x y) 0 φ = ferroExponent J 0 φ - ferroExponent (offDiag J) 0 φ := by
      simp only [ferroExponent, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      ring
    linarith
  have hZ0 : Z ≠ 0 := by
    simp only [hZ, hd]
    exact (integral_exp_ferroExponent_pos hg b _ _).ne'
  have key : ∀ G : (X → ℝ) → ℝ, ∫ φ, G φ * Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct g b J =
      (∫ φ, G φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X) / Z := fun G => by
    rw [spinProduct_eq hg, integral_tilted, ← hZ, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [smul_eq_mul]
    rw [ferroExponent_eq J h φ, Real.exp_add]
    ring
  have k1 := key fun _ => 1
  simp only [one_mul] at k1
  rw [key, k1, integral_ferroLaw hg, div_div_div_cancel_right₀ hZ0]

private theorem abs_exp_sub_exp_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp c := by
  have key : ∀ u v : ℝ, v ≤ u → u ≤ c → Real.exp u - Real.exp v ≤ (u - v) * Real.exp c := fun u v huv hu => by
    have h1 : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h2 : 1 - Real.exp (v - u) ≤ u - v := by linarith [Real.add_one_le_exp (v - u)]
    rw [h1, mul_comm (u - v)]
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (sub_nonneg.mpr huv))
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact key a b h ha
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr h)]
    exact key b a h hb

/-- A bound by `A exp(K ∑(1 + φ²))` is a Gaussian bound in the form of `ProductLimitWithGaussianBound`. -/
private theorem exists_gaussian_bound {G : (X → ℝ) → ℝ} {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hG : ∀ φ, |G φ| ≤ A * Real.exp (K * quadWeight φ)) :
    ∃ C : ℝ, ∀ φ, |G φ| ≤ C * Real.exp (C * ∑ x, φ x ^ 2) := by
  have h0 : 0 ≤ A * Real.exp (K * Fintype.card X) := by positivity
  refine ⟨A * Real.exp (K * Fintype.card X) + K, fun φ => (hG φ).trans ?_⟩
  have hS : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have e : quadWeight φ = Fintype.card X + ∑ x, φ x ^ 2 := by simp [quadWeight, Finset.sum_add_distrib]
  rw [e, mul_add, Real.exp_add, ← mul_assoc]
  gcongr <;> linarith

variable {ι : Type} {l : Filter ι} {gs : ι → ℝ≥0∞} {bs : ι → ℝ} {Js : ι → Matrix X X ℝ} {hs : ι → X → ℝ} {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} {h : X → ℝ}

/-- Continuity of the law of the ferromagnet from that of the laws of the single spins. -/
private theorem tendsto_ferroLaw (hgs : ∀ i, 0 < gs i) (hg : 0 < g)
    (hone : ∀ (x : X) (F : ℝ → ℝ), Continuous F → (∃ C : ℝ, ∀ s, |F s| ≤ C * Real.exp (C * s ^ 2)) →
      Tendsto (fun i => ∫ s, F s ∂oneSpin (gs i) (bs i) (Js i x x)) l (𝓝 (∫ s, F s ∂oneSpin g b (J x x))))
    (hJ : ∀ x y, x ≠ y → Tendsto (fun i => Js i x y) l (𝓝 (J x y))) (hh : ∀ x, Tendsto (fun i => hs i x) l (𝓝 (h x)))
    {F : (X → ℝ) → ℝ} (hF : Continuous F) (hFb : ExpBounded F) :
    Tendsto (fun i => ∫ φ, F φ ∂ferroLaw (gs i) (bs i) (Js i) (hs i)) l (𝓝 (∫ φ, F φ ∂ferroLaw g b J h)) := by
  -- the products of the single spins converge
  have hprod : ∀ {G : (X → ℝ) → ℝ} {A K : ℝ}, Continuous G → 0 ≤ A → 0 ≤ K → (∀ φ, |G φ| ≤ A * Real.exp (K * quadWeight φ)) →
      Integrable G (spinProduct g b J) ∧ (∀ᶠ i in l, Integrable G (spinProduct (gs i) (bs i) (Js i))) ∧
        Tendsto (fun i => ∫ φ, G φ ∂spinProduct (gs i) (bs i) (Js i)) l (𝓝 (∫ φ, G φ ∂spinProduct g b J)) := fun hG hA hK hb =>
    productLimitWithGaussianBound X ι l (fun i x => oneSpin (gs i) (bs i) (Js i x x)) (fun x => oneSpin g b (J x x))
      (fun i x => isProbabilityMeasure_oneSpin (hgs i) _ _) (fun x => isProbabilityMeasure_oneSpin hg _ _)
      (fun x f hf ⟨C, hC⟩ => ⟨integrable_oneSpin hf hC hg _ _, Eventually.of_forall fun i => integrable_oneSpin hf hC (hgs i) _ _, hone x f hf ⟨C, hC⟩⟩)
      _ hG (exists_gaussian_bound hA hK hb)
  -- the distance of the parameters off the diagonal
  let d : ι → ℝ := fun i => (∑ x, ∑ y, |(offDiag (Js i) - offDiag J) x y|) + ∑ x, |(hs i - h) x|
  have hd : Tendsto d l (𝓝 0) := by
    have h1 : ∀ x y, Tendsto (fun i => |(offDiag (Js i) - offDiag J) x y|) l (𝓝 0) := fun x y => by
      by_cases hxy : x = y
      · simpa [offDiag, hxy] using tendsto_const_nhds
      · simpa [offDiag, hxy] using ((hJ x y hxy).sub_const (J x y)).abs
    have h2 : ∀ x, Tendsto (fun i => |(hs i - h) x|) l (𝓝 0) := fun x => by simpa using ((hh x).sub_const (h x)).abs
    have h3 := (tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ fun y _ => h1 x y).add (tendsto_finsetSum Finset.univ fun x _ => h2 x)
    simp only [Finset.sum_const_zero, add_zero] at h3
    exact h3
  have hd0 : ∀ i, 0 ≤ d i := fun i => by positivity
  set M₀ : ℝ := (∑ x, ∑ y, |offDiag J x y|) + ∑ x, |h x| with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hE0 : ∀ φ, ferroExponent (offDiag J) h φ ≤ M₀ * quadWeight φ := fun φ => (le_abs_self _).trans (abs_ferroExponent_le _ _ φ)
  have hdiff : ∀ i φ, |ferroExponent (offDiag (Js i)) (hs i) φ - ferroExponent (offDiag J) h φ| ≤ d i * quadWeight φ := fun i φ => by
    have e : ferroExponent (offDiag (Js i)) (hs i) φ - ferroExponent (offDiag J) h φ = ferroExponent (offDiag (Js i) - offDiag J) (hs i - h) φ := by
      simp only [ferroExponent, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact abs_ferroExponent_le _ _ φ
  -- numerator and denominator
  have key : ∀ G : (X → ℝ) → ℝ, Continuous G → ExpBounded G →
      Tendsto (fun i => ∫ φ, G φ * Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ) ∂spinProduct (gs i) (bs i) (Js i)) l
        (𝓝 (∫ φ, G φ * Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct g b J)) := by
    intro G hG hGb
    obtain ⟨C, hC0, hC⟩ := expBounded_le_quadWeight hGb
    have h1 := hprod (G := fun φ => G φ * Real.exp (ferroExponent (offDiag J) h φ)) (A := C) (K := C + M₀) (by fun_prop) hC0 (by positivity) fun φ => by
      rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
      exact mul_le_mul (hC φ) (Real.exp_le_exp.2 (hE0 φ)) (Real.exp_pos _).le (by positivity)
    let W : (X → ℝ) → ℝ := fun φ => C * Real.exp ((C + 1 + (M₀ + 1)) * quadWeight φ)
    have h2 := hprod (G := W) (A := C) (K := C + 1 + (M₀ + 1)) (by fun_prop) hC0 (by positivity) fun φ => (abs_of_nonneg (by positivity)).le
    have h3 : Tendsto (fun i => d i * ∫ φ, W φ ∂spinProduct (gs i) (bs i) (Js i)) l (𝓝 0) := by simpa using hd.mul h2.2.2
    have h4 : Tendsto (fun i => (∫ φ, G φ * Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ) ∂spinProduct (gs i) (bs i) (Js i)) -
        ∫ φ, G φ * Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct (gs i) (bs i) (Js i)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [h1.2.1, h2.2.1, hd.eventually_le_const one_pos] with i hi1 hi2 hi3
      have hpt : ∀ φ, |G φ * Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ) - G φ * Real.exp (ferroExponent (offDiag J) h φ)| ≤ d i * W φ := fun φ => by
        have hQ := quadWeight_nonneg φ
        have h5 := hdiff i φ
        have h6 : ferroExponent (offDiag (Js i)) (hs i) φ ≤ (M₀ + 1) * quadWeight φ := by
          have := (le_abs_self _).trans h5
          have := mul_le_mul_of_nonneg_right hi3 hQ
          linarith [hE0 φ]
        have h7 : ferroExponent (offDiag J) h φ ≤ (M₀ + 1) * quadWeight φ := by linarith [hE0 φ]
        have h8 : quadWeight φ ≤ Real.exp (1 * quadWeight φ) := by linarith [Real.add_one_le_exp (1 * quadWeight φ)]
        rw [← mul_sub, abs_mul]
        calc |G φ| * |Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ) - Real.exp (ferroExponent (offDiag J) h φ)|
            ≤ C * Real.exp (C * quadWeight φ) * (d i * quadWeight φ * Real.exp ((M₀ + 1) * quadWeight φ)) :=
              mul_le_mul (hC φ) ((abs_exp_sub_exp_le h6 h7).trans (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)) (abs_nonneg _) (by positivity)
          _ ≤ C * Real.exp (C * quadWeight φ) * (d i * Real.exp (1 * quadWeight φ) * Real.exp ((M₀ + 1) * quadWeight φ)) := by
              have := hd0 i
              gcongr
          _ = d i * W φ := by
              simp only [W, add_mul, Real.exp_add]
              ring
      have hWi : Integrable (fun φ => d i * W φ) (spinProduct (gs i) (bs i) (Js i)) := hi2.const_mul _
      have hdi : Integrable (fun φ => G φ * Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ) - G φ * Real.exp (ferroExponent (offDiag J) h φ))
          (spinProduct (gs i) (bs i) (Js i)) :=
        hWi.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ hpt)
      have hi4 : Integrable (fun φ => G φ * Real.exp (ferroExponent (offDiag (Js i)) (hs i) φ)) (spinProduct (gs i) (bs i) (Js i)) := by
        refine (hdi.add hi1).congr (ae_of_all _ fun φ => ?_)
        simp
      rw [← integral_sub hi4 hi1, ← integral_const_mul]
      exact norm_integral_le_of_norm_le hWi (ae_of_all _ fun φ => (Real.norm_eq_abs _).trans_le (hpt φ))
    simpa using h4.add h1.2.2
  have hnum := key F hF hFb
  have hden := key (fun _ => 1) continuous_const (expBounded_const 1)
  simp only [one_mul] at hden
  have hpos : 0 < ∫ φ, Real.exp (ferroExponent (offDiag J) h φ) ∂spinProduct g b J := by
    have hp : ∀ x, IsProbabilityMeasure (oneSpin g b (J x x)) := fun x => isProbabilityMeasure_oneSpin hg b _
    have hp' : IsProbabilityMeasure (spinProduct g b J) := by
      unfold spinProduct
      infer_instance
    refine integral_exp_pos (hprod (A := 1) (K := M₀) (by fun_prop) zero_le_one hM₀0 fun φ => ?_).1
    rw [Real.abs_exp, one_mul]
    exact Real.exp_le_exp.2 (hE0 φ)
  simp_rw [integral_ferroLaw_eq hg, integral_ferroLaw_eq (hgs _)]
  exact hnum.div hden hpos.ne'

end FerroContinuity

open FerroContinuity in
/-- The law of a finite ferromagnet is continuous in its parameters, including the limit `g_i → ∞` in which quartic spins become signs (lines 1041–1043). -/
theorem ferroLawContinuous : Phi44Eps.FerroLawContinuous.Stmt := by
  intro X _ ι l gs bs Js hs g b J h hpar hgb hgs hJ hh hfin htop F hF hFb
  have hg := hgb.1
  refine ⟨integrable_ferroLaw hg b J h hF hFb, hpar.mono fun i hi => integrable_ferroLaw hi.1 _ _ _ hF hFb, ?_⟩
  -- replace the coupling `0`, which does not occur eventually, by `1`
  let gs' : ι → ℝ≥0∞ := fun i => if gs i = 0 then 1 else gs i
  have heq : gs' =ᶠ[l] gs := hpar.mono fun i hi => ite_eq_right hi.1.ne'
  have hpos : ∀ i, 0 < gs' i := fun i => by
    by_cases h0 : gs i = 0
    · simp [gs', h0]
    · simpa [gs', h0] using pos_iff_ne_zero.2 h0
  have hgs' : Tendsto gs' l (𝓝 g) := hgs.congr' heq.symm
  have hmain := tendsto_ferroLaw (bs := bs) (Js := Js) (hs := hs) (b := b) (J := J) (h := h) hpos hg (fun x f hf ⟨C, hC⟩ => ?_) hJ hh hF hFb
  · refine hmain.congr' (heq.mono fun i hi => ?_)
    simp only [hi]
  · by_cases ht : g = ⊤
    · subst ht
      refine tendsto_oneSpin_top (hgb.2 rfl) _ hgs' ((htop rfl x).congr' (heq.mono fun i hi => ?_)) hf hC
      simp only [hi]
    · exact tendsto_oneSpin_finite hg (lt_top_iff_ne_top.2 ht) b hgs' (hfin (lt_top_iff_ne_top.2 ht) x) hf hC

end Phi44Eps.Proofs
