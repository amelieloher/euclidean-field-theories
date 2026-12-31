module

public import Phi44.Statements.S7.FirstEnergyAdmissible
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Entry.Diagonal
import Phi44.Proofs.S7.Entry.FieldEstimates
import Phi44.Proofs.S7.Entry.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 7.5: the first energy, paper lines 899–947. -/

open Filter MeasureTheory Matrix
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

open Entry

private theorem eventually_small {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ d :=
  (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 d from Ioo_mem_nhdsGT hd).mono
    fun _ h => ⟨h.1, h.2.le⟩

private theorem mass_window {mass t Cbar g : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hg : g ≤ 1 / (4 * Cbar)) (hCbar : 1 ≤ Cbar)
    (hb : |mass - t / (1 - t / 64)| ≤ Cbar * g) : |mass| ≤ 1 := by
  have hc : 0 < Cbar := by linarith only [hCbar]
  have h := (le_div_iff₀ (show 0 < 4 * Cbar by positivity)).mp hg
  have hd : 0 < 1 - t / 64 := by linarith only [ht']
  have hq : t / (1 - t / 64) ≤ 3 / 4 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [ht']
  have hs : 0 ≤ t / (1 - t / 64) := div_nonneg ht.le hd.le
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb.1, hb.2, h, hq, hs]

private theorem bare_mass_error {mass t Cbar g : ℝ} (hmass : -1 ≤ mass)
    (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hb : |mass - t / (1 - t / 64)| ≤ Cbar * g) :
    |mass / (1 + mass / 64) - t| ≤ 2 * Cbar * g := by
  have hD : 0 < 1 + mass / 64 := by linarith only [hmass]
  have hd : 0 < 1 - t / 64 := by linarith only [ht']
  have he : mass / (1 + mass / 64) - t =
      (mass - t / (1 - t / 64)) * ((1 - t / 64) / (1 + mass / 64)) := by
    have ha : 64 + mass ≠ 0 := by linarith only [hmass]
    have hb' : 64 - t ≠ 0 := by linarith only [ht']
    field_simp [ha, hb']
    ring
  have hr : (1 - t / 64) / (1 + mass / 64) ≤ 2 := by
    apply (div_le_iff₀ hD).mpr
    linarith only [ht, hmass]
  have hd0 : 0 ≤ (1 - t / 64) / (1 + mass / 64) := div_nonneg hd.le hD.le
  have hcg := (abs_nonneg _).trans hb
  calc
    _ = |mass - t / (1 - t / 64)| * ((1 - t / 64) / (1 + mass / 64)) := by
      rw [he, abs_mul, abs_of_nonneg hd0]
    _ ≤ (Cbar * g) * 2 := mul_le_mul hb hr hd0 hcg
    _ = _ := by ring

/-- The diagonal first energy has the full regularity of Definition 7.3. -/
private theorem firstEnergy_regular (L : ℕ) [NeZero L] (p : Parameters) :
    IsRegularEnergy (firstEnergy L p.mass p.g) := by
  let v := singleSitePotential p.mass p.g
  have hv := sitePotential_contDiff p
  have he := firstEnergy_eq_siteEnergy L p.mass p.g
  refine ⟨?_, fun φ => ?_,
    firstEnergy_latticeSymmetric L p.mass p.g, fun k hk => ?_⟩
  · rw [he]
    exact siteEnergy_contDiff (entryPrecision L) hv
  · rw [he]
    simp only [siteEnergy, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, Pi.neg_apply,
      sitePotential_even]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨C, hC, hc⟩ := siteDerivative_bound j
    rw [he]
    apply siteEnergy_iteratedFDeriv_bound _ hv hk (C * √p.g ^ j) (by positivity)
    intro y
    simpa only [Nat.add_comm] using hc p y

private theorem firstEnergy_admAtField (L : ℕ) [NeZero L] (p : Parameters)
    (A : AdmConstants) (ε : ℝ) (φ : TorusField L)
    (hδ : 0 ≤ A.δ) (hΛ : 0 ≤ A.Λ) (he : 0 ≤ ε)
    (hΛ' : 0 ≤ A.Λ' * ε ^ 2) (hς : 0 ≤ A.ς * ε ^ 2)
    (hcurv : ∀ y, A.γ * siteWeight p.g y ≤
        iteratedDeriv 2 (singleSitePotential p.mass p.g) y -
          iteratedDeriv 2 (singleSitePotential p.mass p.g) 0 ∧
        |iteratedDeriv 2 (singleSitePotential p.mass p.g) y -
          iteratedDeriv 2 (singleSitePotential p.mass p.g) 0| ≤ A.Λ * siteWeight p.g y)
    (h3 : ∀ y, |iteratedDeriv 3 (singleSitePotential p.mass p.g) y| ≤ ε * √(siteWeight p.g y))
    (h4 : ∀ y, |iteratedDeriv 4 (singleSitePotential p.mass p.g) y -
        iteratedDeriv 4 (singleSitePotential p.mass p.g) 0| ≤
          A.Λ' * ε ^ 2 * siteWeight p.g y)
    (h4' : ∀ y, |iteratedDeriv 4 (singleSitePotential p.mass p.g) y -
        iteratedDeriv 4 (singleSitePotential p.mass p.g) 0| ≤
          A.ς * ε ^ 2 * siteWeight p.g y)
    (h5 : ∀ y z,
      let d := iteratedDeriv 5 (singleSitePotential p.mass p.g)
      |(d (z + y) - d (z - y)) / 2| ≤ ε ^ 2 * √ε * √(siteWeight p.g y) ∧
        |(d (z + y) + d (z - y)) / 2 - d z| ≤ ε ^ 2 * √ε * siteWeight p.g y) :
    AdmAtField A ε (firstEnergy L p.mass p.g) φ (fun x => siteWeight p.g (φ x)) := by
  let M := entryPrecision L
  let v := singleSitePotential p.mass p.g
  let w (x : TorusSite L) := siteWeight p.g (φ x)
  have hw (x : TorusSite L) : 0 ≤ w x := le_min (mul_nonneg p.gpos.le (sq_nonneg _)) zero_le_one
  have hv := sitePotential_contDiff p
  have hM : Mᵀ = M := entryPrecision_symm L
  rw [firstEnergy_eq_siteEnergy]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hessian_siteEnergy M hM hv, hessian_siteEnergy M hM hv, diagonal_sub_eq]
    exact diagonal_curvature A.ϱ w _ hw hδ hΛ (fun x => (hcurv (φ x)).1)
      (fun x => (hcurv (φ x)).2)
  · intro xs
    unfold derivEntry
    rw [siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 3)]
    exact diagonalJet_bound A.ϱ' (fun x => √(w x)) _ (fun _ => Real.sqrt_nonneg _) he
      (fun x => h3 (φ x)) xs
  · intro xs
    unfold derivEntry
    rw [siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 4),
      siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 4), ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact diagonalJet_bound A.ϱ' w _ hw hΛ' (fun x => h4 (φ x)) xs
  · intro f
    rw [siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 4),
      siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 4), ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact diagonal_fourth_form A.ϱ' w _ f hw hς (fun x => (le_abs_self _).trans (h4' (φ x)))
  · intro z xs
    have hh := siteEnergy_increment M hv (sitePotential_even p.mass p.g) φ z
      (fun j => Pi.single (xs j) 1)
    have hε₅ : 0 ≤ ε ^ 2 * √ε := by positivity
    unfold derivEntry oddIncrement evenIncrement
    rw [hh.2, hh.1]
    constructor
    · exact (diagonalJet_bound A.ϱ' (fun x => √(w x)) _ (fun _ => Real.sqrt_nonneg _) hε₅
        (fun x => (h5 (φ x) (z x)).1) xs).trans
          (mul_le_mul_of_nonneg_left (env_le_growth A.ϱ' _ (fun _ => Real.sqrt_nonneg _) xs z) hε₅)
    · exact (diagonalJet_bound A.ϱ' w _ hw hε₅ (fun x => (h5 (φ x) (z x)).2) xs).trans
        (mul_le_mul_of_nonneg_left (env_le_growth A.ϱ' w hw xs z) hε₅)

private theorem firstEnergy_admBase (b L : ℕ) [NeZero b] [NeZero L] (p : Parameters)
    (A : AdmConstants) {t ε : ℝ} (ht : t ∈ Set.Ioc 0 A.θ) (hε : 0 ≤ ε)
    (h2 : |iteratedDeriv 2 (singleSitePotential p.mass p.g) 0 - t| ≤ ε)
    (h4 : |iteratedDeriv 4 (singleSitePotential p.mass p.g) 0| ≤ A.ς ^ 2 * ε ^ 2)
    (h5 : ∀ z, |iteratedDeriv 5 (singleSitePotential p.mass p.g) z| ≤ ε ^ 3) :
    AdmBase A b 0 L ε (firstEnergy L p.mass p.g) 1 t := by
  let M := entryPrecision L
  let v := singleSitePotential p.mass p.g
  have hM := entryPrecision_symm L
  have hv := sitePotential_contDiff p
  have href : (refCov b 0 L 1 t)⁻¹ = M + diagonal (fun _ => t) := by
    rw [refPrecision_zero b L ht.1]
    congr 1
    ext x y
    by_cases h : x = y
    · subst y; simp
    · simp [h]
  rw [firstEnergy_eq_siteEnergy]
  refine ⟨⟨by norm_num, by norm_num⟩, ht, ?_, ?_, ?_⟩
  · intro x y
    have he := diagonal_sub_eq M (fun _ => iteratedDeriv 2 v 0) (fun _ => t)
    have hH := hessian_siteEnergy M hM hv (0 : TorusField L)
    have hd := congrFun (congrFun he x) y
    simp only [Pi.zero_apply] at hH
    rw [hH, href, ← Matrix.sub_apply, hd]
    exact diagonal_entry_bound A.ϱ' 1 _ (fun _ => zero_le_one) hε (fun _ => by simpa using h2) x y
  · intro xs
    unfold derivEntry
    rw [siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 4)]
    exact diagonalJet_bound A.ϱ' 1 _ (fun _ => zero_le_one) (by positivity)
      (fun _ => by simpa using h4) xs
  · intro z xs
    unfold derivEntry
    rw [siteEnergy_iteratedFDeriv M hv (by decide : (3 : ℕ) ≤ 5)]
    exact (diagonalJet_bound A.ϱ' 1 _ (fun _ => zero_le_one) (pow_nonneg hε _)
      (fun x => by simpa using h5 (z x)) xs).trans
        (mul_le_mul_of_nonneg_left (env_le_growth A.ϱ' 1 (fun _ => zero_le_one) xs z)
          (pow_nonneg hε _))

public theorem firstEnergyAdmissible_of (h1 : Phi44.FirstObservationPosterior.Stmt)
    (h2 : Phi44.FirstObservationPosterior.site.Stmt) (_h3 : Phi44.LogLaplace.cumulant.Stmt)
    (_h4 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt) (_h5 : Phi44.LeonovShiryaev.Stmt)
    (_h6 : Phi44.GaussianCumulants.Stmt) (_h7 : Phi44.LandauKolmogorov.Stmt)
    (_h8 : Phi44.CompletingSquare.Stmt) : Phi44.FirstEnergyAdmissible.Stmt := by
  obtain ⟨Czero, hCzero, hzero⟩ := curvature_zero_error
  obtain ⟨Ccurv, hCcurv, d, hd, hcurv⟩ := curvature_comparable
  obtain ⟨Cthird, hCthird, hthird⟩ := third_bound
  obtain ⟨Cchange, hCchange, hchange⟩ := fourth_change_bound
  obtain ⟨Cfourth, hCfourth, hfourth⟩ := siteDerivative_bound 2
  obtain ⟨Cfifth, hCfifth, hfifth⟩ := siteDerivative_bound 3
  obtain ⟨Cshift, hCshift, hshift⟩ := fifth_increment_bounds
  let C := 129 + Ccurv + Cthird + Cchange + Cfourth + Cfifth + Cshift
  have hC : 1 ≤ C := by dsimp [C]; linarith
  unfold FirstEnergyAdmissible.Stmt
  refine Eventually.of_forall fun ϱ => ?_
  filter_upwards [eventually_small (show (0 : ℝ) < 1 by norm_num)] with κ hκ
  filter_upwards [eventually_small (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
  filter_upwards [eventually_ge_atTop C] with Λ hΛ
  refine Eventually.of_forall fun ϱ' b _ _ _ => ?_
  filter_upwards [eventually_small (show (0 : ℝ) < 1 / 2 by norm_num)] with θ hθ
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ' hΛ'
  filter_upwards [eventually_small (show (0 : ℝ) < 1 by norm_num)] with ς hς
  filter_upwards [eventually_ge_atTop (max C (C / ς))] with K hK
  intro Cbar hCbar
  let D := Czero + 2 * Cbar
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hKC : C ≤ K := (le_max_left ..).trans hK
  have hK₁ : 1 ≤ K := hC.trans hKC
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hCbar₀ : 0 < Cbar := zero_lt_one.trans_le hCbar
  filter_upwards [eventually_small hd, eventually_small (show (0 : ℝ) < 1 by norm_num),
    eventually_small (show (0 : ℝ) < 1 / (4 * Cbar) by positivity),
    eventually_small (show (0 : ℝ) < (1 / K) ^ 2 by positivity),
    eventually_small (show (0 : ℝ) < (1 / (D + 1)) ^ 2 by positivity)] with g hdg hg hgc hgK hgD
  intro L _ _ t ht mass hb
  have ht' : t ≤ 1 / 2 := ht.2.trans hθ.2
  have hm := mass_window ht.1 ht' hgc.2 hCbar hb
  let p : Parameters := ⟨mass, (abs_le.mp hm).1, g, hg.1, hg.2⟩
  let A : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  let r := √g
  let ε := K * r
  let v := singleSitePotential mass g
  have hr : 0 < r := Real.sqrt_pos.mpr hg.1
  have hr_sq : r ^ 2 = g := Real.sq_sqrt hg.1.le
  have he₀ : 0 < ε := mul_pos hK₀ hr
  have hrK : r ≤ 1 / K := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / K)]
    exact Real.sqrt_le_sqrt hgK.2
  have hrD : r ≤ 1 / (D + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (D + 1))]
    exact Real.sqrt_le_sqrt hgD.2
  have he₁ : ε ≤ 1 := by
    have hh := (le_div_iff₀ hK₀).mp hrK
    simpa only [ε, mul_comm K] using hh
  have hrε : r ≤ ε := by
    simpa only [one_mul, ε] using mul_le_mul_of_nonneg_right hK₁ hr.le
  have hr₁ : r ≤ 1 := hrε.trans he₁
  have hm2 : |iteratedDeriv 2 v 0 - t| ≤ ε := by
    have hh := siteDerivative_eq_scaled p 0 0
    simp only [pow_zero, one_mul, mul_zero, iteratedDeriv_zero] at hh
    change iteratedDeriv 2 v 0 = scaledCurvature p 0 at hh
    rw [hh]
    have h₀ := hzero p
    have h₁ := bare_mass_error p.lower ht.1 ht' hb
    have hdiff : |scaledCurvature p 0 - t| ≤ D * g := by
      rw [show scaledCurvature p 0 - t = (scaledCurvature p 0 - mass / (1 + mass / 64)) +
        (mass / (1 + mass / 64) - t) by ring]
      exact (abs_add_le ..).trans (by have h := add_le_add h₀ h₁; dsimp [D] at *; linarith only [h])
    have hhD : D * r ≤ 1 := by
      have hh := (le_div_iff₀ (by positivity : 0 < D + 1)).mp hrD
      nlinarith only [hh, hr]
    exact hdiff.trans (by rw [← hr_sq]; nlinarith only [mul_le_mul_of_nonneg_right hhD hr.le, hrε])
  have hςK : C ≤ ς * K := by
    exact ((div_le_iff₀ hς.1).mp ((le_max_right C (C / ς)).trans hK)).trans_eq (mul_comm K ς)
  have hCK₂ : C ≤ K ^ 2 := hKC.trans (by nlinarith only [hK₁, sq_nonneg (K - 1)])
  have hCK₃ : C ≤ K ^ 3 := hKC.trans (by
    have h := mul_le_mul_of_nonneg_left hK₁ (sq_nonneg K)
    nlinarith only [h, hK₁, sq_nonneg (K - 1)])
  have hς₂ : C ≤ ς ^ 2 * K ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ ς * K from hC.trans hςK) (mul_nonneg hς.1.le hK₀.le)
    nlinarith only [hh, hςK]
  have hς' : C ≤ ς * K ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hK₁ (mul_nonneg hς.1.le hK₀.le)
    nlinarith only [hh, hςK]
  have hΛ'K : C ≤ Λ' * K ^ 2 := hCK₂.trans (by nlinarith only [mul_le_mul_of_nonneg_right hΛ' (sq_nonneg K)])
  have hshiftε : C * r ^ 3 ≤ ε ^ 2 * √ε := by
    have hrs : r ≤ √ε := by
      rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt ((show r ^ 2 ≤ r by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]).trans hrε)
    calc
      _ = C * r ^ 2 * r := by ring
      _ ≤ (K ^ 2 * r ^ 2) * √ε := mul_le_mul (mul_le_mul_of_nonneg_right hCK₂ (sq_nonneg _)) hrs
        hr.le (by positivity)
      _ = _ := by dsimp only [ε]; rw [mul_pow]
  have hbase : AdmBase A b 0 L ε (firstEnergy L mass g) 1 t := by
    refine firstEnergy_admBase b L p A ht he₀.le hm2 ?_ ?_
    · have hC4 : Cfourth ≤ C := by dsimp [C]; linarith
      have hh := mul_le_mul_of_nonneg_right (hC4.trans hς₂) (sq_nonneg r)
      exact (hfourth p 0).trans (by simpa only [A, ε, mul_pow, mul_assoc] using hh)
    · intro z
      have hC5 : Cfifth ≤ C := by dsimp [C]; linarith
      have hh := mul_le_mul_of_nonneg_right (hC5.trans hCK₃) (pow_nonneg hr.le 3)
      exact (hfifth p z).trans (by simpa only [ε, mul_pow] using hh)
  obtain ⟨hint, hlaw⟩ := firstObservation_marginal h1 h2 L mass g hg.1
  refine ⟨(h1 L mass g hg.1).1, fun u => (h2.1 L mass g hg.1 (fun _ => u) 0).1,
    hint, hlaw, ⟨⟨he₀, he₁⟩, firstEnergy_regular L p, ⟨1, t, hbase⟩, fun φ => ?_⟩, hbase⟩
  let w (x : TorusSite L) := siteWeight g (φ x)
  refine ⟨w, fun x => ⟨le_min (mul_nonneg hg.1.le (sq_nonneg _)) zero_le_one, min_le_right _ _⟩, ?_⟩
  refine firstEnergy_admAtField L p A ε φ hδ.1.le (zero_le_one.trans (hC.trans hΛ))
    he₀.le (mul_nonneg (zero_le_one.trans hΛ') (sq_nonneg _)) (mul_nonneg hς.1.le (sq_nonneg _))
    (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y => ?_) (fun y z => ?_)
  · have hh (y : ℝ) : iteratedDeriv 2 v y = scaledCurvature p (√g * y) := by
      simpa only [pow_zero, one_mul, iteratedDeriv_zero] using siteDerivative_eq_scaled p 0 y
    change A.γ * siteWeight p.g y ≤ iteratedDeriv 2 v y - iteratedDeriv 2 v 0 ∧ _
    rw [hh, hh, mul_zero]
    have hw := siteWeight_eq p y
    have hcomp := hcurv p (abs_le.mp hm).2 hdg.2 (r * y)
    rw [← hw] at hcomp
    have hγ : A.γ ≤ 1 / 8 := by
      change κ * δ ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right hκ.2 hδ.1.le, hδ.2]
    have hW : 0 ≤ siteWeight p.g y := le_min (mul_nonneg hg.1.le (sq_nonneg _)) zero_le_one
    constructor
    · exact (mul_le_mul_of_nonneg_right hγ hW).trans hcomp.1
    · rw [abs_of_nonneg ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hW).trans hcomp.1)]
      exact hcomp.2.trans
        (mul_le_mul_of_nonneg_right ((show 128 + Ccurv ≤ C by dsimp [C]; linarith).trans hΛ) hW)
  · have hh : Cthird ≤ K := (show Cthird ≤ C by dsimp [C]; linarith).trans hKC
    refine (hthird p y).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hr.le) (Real.sqrt_nonneg _)
  · have hh : Cchange ≤ Λ' * K ^ 2 := (show Cchange ≤ C by dsimp [C]; linarith).trans hΛ'K
    refine (hchange p y).trans ?_
    dsimp only [A, ε]
    rw [mul_pow, hr_sq]
    exact mul_le_mul_of_nonneg_right (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hg.1.le)
      (le_min (mul_nonneg hg.1.le (sq_nonneg _)) zero_le_one)
  · have hh : Cchange ≤ ς * K ^ 2 := (show Cchange ≤ C by dsimp [C]; linarith).trans hς'
    refine (hchange p y).trans ?_
    dsimp only [A, ε]
    rw [mul_pow, hr_sq]
    exact mul_le_mul_of_nonneg_right (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hg.1.le)
      (le_min (mul_nonneg hg.1.le (sq_nonneg _)) zero_le_one)
  · intro _d
    obtain ⟨ho, he⟩ := hshift p y z
    have hh := (mul_le_mul_of_nonneg_right (show Cshift ≤ C by dsimp [C]; linarith)
      (pow_nonneg hr.le 3)).trans hshiftε
    exact ⟨ho.trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)),
      he.trans (mul_le_mul_of_nonneg_right hh
        (le_min (mul_nonneg hg.1.le (sq_nonneg _)) zero_le_one))⟩

end Phi44.Proofs
