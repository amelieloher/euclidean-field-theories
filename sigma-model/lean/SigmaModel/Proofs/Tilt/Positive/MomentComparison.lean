module

public import SigmaModel.Proofs.Entropy.Cumulant.Triangular
public import SigmaModel.Proofs.Entropy.Cumulant.LogLower
public import SigmaModel.Proofs.Entropy.KL.BoundedTests
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Lower-moment errors in the cumulant polynomials (P2:L5353, P2:L5370)
-/

public section

open Finset MeasureTheory

namespace SigmaModel.TiltPositive

theorem moment_root_one_le {s : ℕ} (hs : 0 < s) {Q : ℝ} (hQ : 1 ≤ Q) :
    let B := Q ^ (1 / (s : ℝ))
    1 ≤ B ∧ B ^ s = Q := by
  dsimp
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨Real.one_le_rpow hQ (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Q)]
  rw [one_div_mul_cancel hs'.ne', Real.rpow_one]

theorem abs_moment_le_two_mul_pow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M) {k s : ℕ} (hk : k ≤ s)
    {B : ℝ} (hB : 0 < B) (hQ : (∫ x, |f x| ^ s ∂μ) ≤ B ^ s) :
    |∫ x, f x ^ k ∂μ| ≤ 2 * B ^ k := by
  let g := fun x => f x / B
  have hg : Measurable g := hf.div_const B
  have hb x : |g x| ≤ M / B := by
    rw [show g x = f x / B from rfl, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (hM x) hB.le
  have hi (a : ℕ) : Integrable (fun x => |g x| ^ a) μ :=
    EntropyKL.integrable_bounded μ ((continuous_abs.measurable.comp hg).pow_const a)
      (fun x => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x) a)
  have he : (∫ x, |g x| ^ s ∂μ) ≤ 1 := by
    simp only [g, abs_div, abs_of_pos hB, div_pow, integral_div]
    exact (div_le_one (pow_pos hB s)).mpr hQ
  have hp (x : X) : |g x| ^ k ≤ 1 + |g x| ^ s := by
    by_cases h : |g x| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans (le_add_of_nonneg_left zero_le_one)
  have h : |∫ x, g x ^ k ∂μ| ≤ 2 := calc
    _ ≤ ∫ x, |g x| ^ k ∂μ := by
      simpa only [Real.norm_eq_abs, abs_pow] using
        norm_integral_le_integral_norm (μ := μ) (fun x => g x ^ k)
    _ ≤ ∫ x, (1 + |g x| ^ s) ∂μ :=
      integral_mono (hi k) ((integrable_const _).add (hi s)) hp
    _ ≤ _ := by rw [integral_add (integrable_const _) (hi s)]; simp; linarith
  simp only [g, div_pow, integral_div, abs_div, abs_of_pos (pow_pos hB k)] at h
  exact (div_le_iff₀ (pow_pos hB k)).mp h

noncomputable def weightedCoeffBound {I : Type*} (P : MvPolynomial I ℝ) : ℝ :=
  ∑ a ∈ P.support, |P.coeff a| * 2 ^ a.degree

theorem weightedCoeffBound_nonneg {I : Type*} (P : MvPolynomial I ℝ) :
    0 ≤ weightedCoeffBound P := sum_nonneg fun _ _ => by positivity

theorem weighted_eval_bound {I : Type*} (P : MvPolynomial I ℝ) (w : I → ℕ) (d : ℕ)
    (hP : ∀ a ∈ P.support, (∑ i ∈ a.support, w i * a i) = d)
    {B : ℝ} (_hB : 0 ≤ B) (u : I → ℝ) (hu : ∀ i, |u i| ≤ 2 * B ^ w i) :
    |MvPolynomial.eval u P| ≤ weightedCoeffBound P * B ^ d := by
  classical
  rw [MvPolynomial.eval_eq, weightedCoeffBound, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  simp only [abs_mul, abs_prod, abs_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ a.support, (2 * B ^ w i) ^ a i :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hu i) _)
    _ = 2 ^ a.degree * B ^ d := by
      simp only [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, hP a ha]
      rfl

private theorem polynomial_difference_on_box {I : Type*} [Fintype I] (P : MvPolynomial I ℝ)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : I → ℝ,
      (∀ i, |u i| ≤ R) → (∀ i, |v i| ≤ R) →
      |MvPolynomial.eval u P - MvPolynomial.eval v P| ≤ η + K * (∑ i, |u i-v i|) := by
  classical
  let S : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Icc (-R) R)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont := (MvPolynomial.continuous_eval P).continuousOn (s := S)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hcont) η hη
  let B := ∑ a ∈ P.support, |P.coeff a| * R ^ a.degree
  have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  have hb (u : I → ℝ) (hu : ∀ i, |u i| ≤ R) : |MvPolynomial.eval u P| ≤ B := by
    rw [MvPolynomial.eval_eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    simp only [abs_mul, abs_prod, abs_pow]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    change _ ≤ R ^ (∑ i ∈ a.support, a i)
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hu i) _)
  refine ⟨2*B/δ, by positivity, fun u v hu hv => ?_⟩
  let e := ∑ i, |u i-v i|
  have he : 0 ≤ e := sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : e < δ
  · have hm (f : I → ℝ) (hf : ∀ i, |f i| ≤ R) : f ∈ S :=
      fun i _ => abs_le.mp (hf i)
    have hd : dist u v < δ := (dist_pi_lt_iff hδ).2 fun i => by
      rw [Real.dist_eq]
      exact (single_le_sum (fun j _ => abs_nonneg (u j-v j)) (mem_univ i)).trans_lt h
    exact (le_of_lt (by simpa only [Real.dist_eq] using hδ' u (hm u hu) v (hm v hv) hd)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*B/δ * e))
  · calc
      _ ≤ |MvPolynomial.eval u P| + |MvPolynomial.eval v P| := by
        simpa using abs_sub_le (MvPolynomial.eval u P) 0 (MvPolynomial.eval v P)
      _ ≤ 2*B := by linarith [hb u hu, hb v hv]
      _ ≤ η + 2*B/δ * e := by
        have hle := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ 2*B/δ by positivity)
        rw [div_mul_cancel₀ _ hδ.ne'] at hle
        linarith

theorem weighted_eval_difference {I : Type*} [Fintype I]
    (P : MvPolynomial I ℝ) (w : I → ℕ) (d s : ℕ) (hds : d < s)
    (hP : ∀ a ∈ P.support, (∑ i ∈ a.support, w i * a i) = d)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 1 ≤ B → ∀ u v : I → ℝ,
      (∀ i, |u i| ≤ 2 * B ^ w i) → (∀ i, |v i| ≤ 2 * B ^ w i) →
      |MvPolynomial.eval u P - MvPolynomial.eval v P| ≤
        η * B ^ s + K * (∑ i, |u i-v i|) := by
  classical
  let C := weightedCoeffBound P
  let A := 1 + 2*C/η
  have hC : 0 ≤ C := weightedCoeffBound_nonneg P
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  let R := ∑ i, 2*A ^ w i
  have hR : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  obtain ⟨K, hK, hK'⟩ := polynomial_difference_on_box P hR hη
  refine ⟨K, hK, fun B hB u v hu hv => ?_⟩
  by_cases hBA : B ≤ A
  · have hbox (u : I → ℝ) (hu : ∀ i, |u i| ≤ 2*B^w i) (i : I) : |u i| ≤ R := by
      calc
        _ ≤ 2*B^w i := hu i
        _ ≤ 2*A^w i := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) hBA _) (by norm_num)
        _ ≤ R := single_le_sum (f := fun j => (2 : ℝ)*A^w j)
          (fun j _ => by positivity) (mem_univ i)
    have hp : η ≤ η * B ^ s := le_mul_of_one_le_right hη.le (one_le_pow₀ hB)
    exact (hK' u v (hbox u hu) (hbox v hv)).trans (add_le_add_left hp _)
  · have hBA' : A ≤ B := le_of_not_ge hBA
    have hm : 2*C ≤ η * B := by
      have h := mul_le_mul_of_nonneg_left hBA' hη.le
      have he : η * A = η + 2*C := by dsimp [A]; field_simp
      rw [he] at h
      linarith
    calc
      _ ≤ |MvPolynomial.eval u P| + |MvPolynomial.eval v P| := by
        simpa using abs_sub_le (MvPolynomial.eval u P) 0 (MvPolynomial.eval v P)
      _ ≤ C * B ^ d + C * B ^ d :=
        add_le_add (weighted_eval_bound P w d hP (by linarith) u hu)
          (weighted_eval_bound P w d hP (by linarith) v hv)
      _ = (2*C) * B ^ d := by ring
      _ ≤ (η*B) * B ^ d := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = η * B ^ (d+1) := by rw [pow_succ]; ring
      _ ≤ η * B ^ s + K * (∑ i, |u i-v i|) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hds) hη.le).trans
          (le_add_of_nonneg_right (mul_nonneg hK (sum_nonneg fun _ _ => abs_nonneg _)))

universe u

theorem cumulant_difference (m a : ℕ) (ha : 0 < a) (ham : a ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (X Z : Type u) [MeasurableSpace X] [MeasurableSpace Z]
      (μ : Measure X) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (Y : X → ℝ) (V : Z → ℝ), Measurable Y → Measurable V →
      ∀ (My Mv : ℝ), (∀ x, |Y x| ≤ My) → (∀ x, |V x| ≤ Mv) →
      let s := 2*m+2
      let dy := fun k : ℕ => (∫ x, Y x ^ k ∂μ) - ∫ x, V x ^ k ∂ν
      let Q := 1 + (∫ x, |Y x| ^ s ∂μ) + ∫ x, |V x| ^ s ∂ν
      |Bg.jointCumulant μ (fun _ : Fin a => Y) - Bg.jointCumulant ν (fun _ : Fin a => V) -
          dy a| ≤ η * Q + K * ∑ k ∈ Icc 1 (a-1), |dy k| := by
  obtain ⟨P, hP, he⟩ := EntropyCumulantTriangular.proof a ha
  let w := fun i : Fin (a-1) => i.val+1
  obtain ⟨K, hK, hb⟩ := weighted_eval_difference P w a (2*m+2) (by omega) hP hη
  refine ⟨K, hK, ?_⟩
  intro X Z _ _ μ ν _ _ Y V hy hv My Mv hMy hMv s dy Q
  have hY : 0 ≤ ∫ x, |Y x| ^ s ∂μ := integral_nonneg fun _ => by positivity
  have hV : 0 ≤ ∫ x, |V x| ^ s ∂ν := integral_nonneg fun _ => by positivity
  let B := Q ^ (1 / (s : ℝ))
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  obtain ⟨hB, hBs⟩ := moment_root_one_le (s := s) (by dsimp [s]; omega) hQ
  have hk (i : Fin (a-1)) : w i ≤ s := by dsimp [w, s]; have := i.isLt; omega
  have hqY : (∫ x, |Y x| ^ s ∂μ) ≤ B ^ s := by rw [hBs]; dsimp [Q]; linarith
  have hqV : (∫ x, |V x| ^ s ∂ν) ≤ B ^ s := by rw [hBs]; dsimp [Q]; linarith
  have hd := hb B hB _ _
    (fun i => abs_moment_le_two_mul_pow μ hy My hMy (hk i) (by linarith) hqY)
    (fun i => abs_moment_le_two_mul_pow ν hv Mv hMv (hk i) (by linarith) hqV)
  rw [hBs] at hd
  rw [he X μ Y hy ⟨My, hMy⟩, he Z ν V hv ⟨Mv, hMv⟩]
  have hsum : (∑ i : Fin (a-1), |dy (w i)|) = ∑ k ∈ Icc 1 (a-1), |dy k| := by
    refine sum_bij (fun i _ => w i) (fun i _ => mem_Icc.mpr ?_) ?_ ?_ (fun _ _ => rfl)
    · dsimp [w]; have := i.isLt; omega
    · intro i _ j _ h; exact Fin.ext (Nat.succ.inj h)
    · intro k hk
      have hk' := mem_Icc.mp hk
      exact ⟨⟨k-1, by omega⟩, mem_univ _, by dsimp [w]; omega⟩
  have hswap : (∫ x, Y x ^ a ∂μ) + MvPolynomial.eval (fun i => ∫ x, Y x ^ w i ∂μ) P -
      ((∫ x, V x ^ a ∂ν) + MvPolynomial.eval (fun i => ∫ x, V x ^ w i ∂ν) P) - dy a =
      MvPolynomial.eval (fun i => ∫ x, Y x ^ w i ∂μ) P -
        MvPolynomial.eval (fun i => ∫ x, V x ^ w i ∂ν) P := by dsimp [dy]; ring
  rw [hswap, ← hsum]
  exact hd

@[expose] noncomputable def cumulantSum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Y : X → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 m, t ^ a / (a.factorial : ℝ) * Bg.jointCumulant μ (fun _ : Fin a => Y)

theorem log_mgf_lower_linear_moment (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (Y : X → ℝ), Measurable Y → (∃ M : ℝ, ∀ x, |Y x| ≤ M) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      cumulantSum μ Y m t - C * t^(m+1) * (1 + ∫ x, |Y x| ^ (2*m+2) ∂μ) ≤
        Real.log (∫ x, Real.exp (t*Y x) ∂μ) := by
  obtain ⟨C, hC, hh⟩ := EntropyLogLower.proof m hm
  refine ⟨C, hC, fun X _ μ _ Y hY hM t ht ht1 => ?_⟩
  let Q := 1 + ∫ x, |Y x| ^ (2*m+2) ∂μ
  let B := Q ^ (1 / ((2*m+2 : ℕ) : ℝ))
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)
  obtain ⟨hB, hBs⟩ := moment_root_one_le (s := 2*m+2) (by omega) hQ
  have h := hh X μ Y hY hM t ht ht1
  change _ - C*(t*B)^(m+1) ≤ _ at h
  have hsum : cumulantSum μ Y m t =
      ∑ a ∈ Icc 1 m, Bg.jointCumulant μ (fun _ : Fin a => Y) * t^a / (a.factorial : ℝ) := by
    unfold cumulantSum
    exact sum_congr rfl fun a _ => by ring
  rw [← hsum] at h
  have hB' : B ^ (m+1) ≤ Q := (pow_le_pow_right₀ hB (by omega : m+1 ≤ 2*m+2)).trans_eq hBs
  refine le_trans ?_ h
  rw [mul_pow, ← mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hB' (by positivity)) _

/-- In the difference of the two expansions, the top moment has its Taylor coefficient,
while the error only uses lower moments and the high-moment budget. -/
theorem cumulantSum_compare (m : ℕ) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (X Z : Type u) [MeasurableSpace X] [MeasurableSpace Z]
      (μ : Measure X) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (Y : X → ℝ) (V : Z → ℝ), Measurable Y → Measurable V →
      ∀ (My Mv : ℝ), (∀ x, |Y x| ≤ My) → (∀ x, |V x| ≤ Mv) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      let dy := fun k : ℕ => (∫ x, Y x ^ k ∂μ) - ∫ x, V x ^ k ∂ν
      let Q := 1 + (∫ x, |Y x| ^ (2*m+2) ∂μ) + ∫ x, |V x| ^ (2*m+2) ∂ν
      t^m/(m.factorial : ℝ) * dy m ≤ cumulantSum μ Y m t - cumulantSum ν V m t +
        η * Q + K * ∑ k ∈ Icc 1 (m-1), |dy k| := by
  classical
  let d : ℝ := η / m
  have hd : 0 < d := div_pos hη (by exact_mod_cast hm)
  let A := Icc 1 m
  have hi (a : A) := cumulant_difference m a (by have := (mem_Icc.mp a.2).1; omega)
    (mem_Icc.mp a.2).2 hd
  choose C hC hcmp using hi
  refine ⟨∑ a : A, (C a + 1), sum_nonneg (fun a _ => by linarith [hC a]), ?_⟩
  intro X Z _ _ μ ν _ _ Y V hY hV My Mv hbY hbV t ht ht1 dy Q
  let e := ∑ k ∈ Icc 1 (m-1), |dy k|
  have he : 0 ≤ e := sum_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    linarith [integral_nonneg (μ := μ) (f := fun x => |Y x|^(2*m+2)) (fun x => by positivity),
      integral_nonneg (μ := ν) (f := fun x => |V x|^(2*m+2)) (fun x => by positivity)]
  let c := fun a : ℕ => Bg.jointCumulant μ (fun _ : Fin a => Y) -
    Bg.jointCumulant ν (fun _ : Fin a => V)
  let w := fun a : ℕ => t^a/(a.factorial : ℝ)
  have hw₀ a : 0 ≤ w a := by dsimp [w]; positivity
  have hw₁ a : w a ≤ 1 := (div_le_one (by positivity)).mpr
    ((pow_le_one₀ ht.le ht1).trans (by exact_mod_cast (Nat.factorial_pos a)))
  have hs (a : A) : (if (a : ℕ) = m then w a * dy a else 0) ≤
      w a * c a + d * Q + (C a + 1) * e := by
    have hp := hcmp a X Z μ ν Y V hY hV My Mv hbY hbV
    change |c a - dy a| ≤ d*Q + C a * ∑ k ∈ Icc 1 ((a : ℕ)-1), |dy k| at hp
    have hsub : Icc 1 ((a : ℕ)-1) ⊆ Icc 1 (m-1) :=
      Icc_subset_Icc le_rfl (Nat.sub_le_sub_right (mem_Icc.mp a.2).2 _)
    have hsum : (∑ k ∈ Icc 1 ((a : ℕ)-1), |dy k|) ≤ e :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _)
    have hh := (abs_le.mp (hp.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsum (hC a)) (d*Q)))).1
    have hw := mul_le_mul_of_nonneg_left hh (hw₀ a)
    have hunit := mul_le_mul_of_nonneg_right (hw₁ a)
      (add_nonneg (mul_nonneg hd.le hQ) (mul_nonneg (hC a) he))
    have hh' : w a * dy a ≤ w a * c a + d*Q + C a * e := by
      linarith only [hw, hunit]
    split_ifs with h
    · nlinarith
    · have ha : (a : ℕ) ∈ Icc 1 (m-1) := mem_Icc.mpr
        ⟨(mem_Icc.mp a.2).1, by have := (mem_Icc.mp a.2).2; omega⟩
      have hle' : |dy a| ≤ e := single_le_sum (f := fun k => |dy k|)
        (fun k _ => abs_nonneg _) ha
      have hle : -dy a ≤ e := (neg_le_abs _).trans hle'
      have hwe := mul_le_mul_of_nonneg_left hle (hw₀ a)
      have hwe' := mul_le_mul_of_nonneg_right (hw₁ a) he
      linarith
  have hsum := sum_le_sum (s := (univ : Finset A)) (fun a _ => hs a)
  have e₁ : (∑ a : A, if (a : ℕ) = m then w a * dy a else 0) = w m * dy m := by
    rw [Finset.sum_coe_sort A (fun k => if k = m then w k * dy k else 0)]
    simp [A, Nat.one_le_iff_ne_zero.mpr hm.ne']
  have e₂ : (∑ a : A, w a * c a) = cumulantSum μ Y m t - cumulantSum ν V m t := by
    rw [Finset.sum_coe_sort A (fun k => w k * c k)]
    simp only [A, c, w, cumulantSum, mul_sub, sum_sub_distrib]
  simp only [e₁, sum_add_distrib, e₂] at hsum
  have e₃ : (∑ _ : A, d*Q) = η*Q := by
    rw [sum_const, card_univ, Fintype.card_coe, show A.card = m by simp [A], nsmul_eq_mul]
    dsimp [d]
    field_simp
  rw [e₃, ← sum_mul] at hsum
  exact hsum

end SigmaModel.TiltPositive
