module

public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Split.Growth
import Phi44.Proofs.S7b.Split.Partition
import Phi44.Proofs.S7b.Split.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Split bound for the cumulant of local functions

Proposition 7.11, Steps 1 and 2, paper lines 1332–1353.
-/

open Filter Finset MeasureTheory Real
open scoped Topology

namespace Phi44.Proofs

open Split

private theorem growth_threshold {ζ C A : ℝ} (hζ : 0 < ζ) (_hC : 0 ≤ C) (_hA : 0 ≤ A) :
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], ∀ l : ℕ, 1 ≤ l → ∀ N : ℝ, 1 ≤ N →
      ((2 * l : ℕ) : ℝ) * (N + 1) * C * (b : ℝ) ^ (-ζ) * A ≤ cumulantGrowth ζ l b N := by
  have ht := (tendsto_rpow_atTop (show 0 < ζ / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * C * A))] with b hb
  intro _ l hl N hN
  have hp : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  let t := (b : ℝ) ^ (-ζ / 2)
  have ht₀ : 0 ≤ t := rpow_nonneg hp.le _
  have hb' : 2 * C * A ≤ (b : ℝ) ^ (ζ / 2) := hb
  have h₁ : 2 * C * A * t ≤ 1 := by
    dsimp only [t]
    rw [show -ζ / 2 = -(ζ / 2) by ring, rpow_neg hp.le, ← div_eq_mul_inv]
    exact (div_le_one (rpow_pos_of_pos hp _)).mpr hb'
  have hbζ : (b : ℝ) ^ (-ζ) = t * t := by
    dsimp only [t]
    rw [← rpow_add hp]
    congr 1
    ring
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hN' : 0 ≤ N + 1 := by linarith only [hN]
  have hprod : 0 ≤ (l : ℝ) * (N + 1) * t := by positivity
  calc
    _ = (2 * C * A * t) * ((l : ℝ) * (N + 1) * t) := by rw [hbζ]; push_cast; ring
    _ ≤ (1 : ℝ) * ((l : ℝ) * (N + 1) * t) := mul_le_mul_of_nonneg_right h₁ hprod
    _ ≤ (l : ℝ) ^ 2 * (N + 1) * t := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith only [hl', sq_nonneg ((l : ℝ) - 1)] : (l : ℝ) ≤ (l : ℝ) ^ 2) hN') ht₀
    _ ≤ _ := le_max_right _ _

private theorem cumulant_from_split_moments {M l : ℕ} [NeZero M] (hl : 1 ≤ l)
    (h2 : PartitionCumulant.eq_zero_of_split.Stmt)
    {μ : Measure (TorusField M)} [IsProbabilityMeasure μ]
    {f : Fin l → TorusField M → ℝ} (hMoments : HasJointMoments μ f)
    (x : Fin l → TorusSite M) (v : Fin l → ℝ) (hv : ∀ i, 0 ≤ v i)
    {r K : ℝ} (hK : 4 ≤ K)
    (hm : ∀ Q : Finset (Fin l), |∫ φ, ∏ i ∈ Q, f i φ ∂μ| ≤ 2 * ∏ i ∈ Q, v i)
    (herror : ∀ (d : ℝ) (S : Finset (Fin l)), S.Nonempty →
      (∀ a ∈ S, ∀ b ∉ S, d ≤ torusDist (x a) (x b)) →
      ∀ Q : Finset (Fin l),
        |(∫ φ, ∏ i ∈ Q, f i φ ∂μ) -
          (∫ φ, ∏ i ∈ Q ∩ S, f i φ ∂μ) * (∫ φ, ∏ i ∈ Q \ S, f i φ ∂μ)| ≤
          K * exp (-r * d) * ∏ i ∈ Q, v i) :
    ∀ i j : Fin l, |jointCumulant μ f| ≤
      (2 + partitionSplitConstant l K) * (∏ i, v i) * exp (-r * torusDist (x i) (x j) / l) := by
  classical
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hpart : 0 ≤ partitionSplitConstant l K := partitionSplitConstant_nonneg l hK₀
  rcases eq_or_lt_of_le hl with h | h
  · subst l
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    rw [hij, dist_self, mul_zero, zero_div, exp_zero, mul_one, jointCumulant_fin_one]
    have h := hm univ
    simp only [Fin.prod_univ_one] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hpart]) (hv 0))
  intro i j
  let _ : Nonempty (Fin l) := ⟨i⟩
  let d := torusDist (x i) (x j) / (l : ℝ)
  obtain ⟨S, hS, hS', hsep⟩ := separating_set (by omega) x i j
  let m (Q : Finset (Fin l)) := ∫ φ, ∏ k ∈ Q, f k φ ∂μ
  let mS (Q : Finset (Fin l)) := m (Q ∩ S) * m (Q \ S)
  have hm₀ : m ∅ = 1 := by simp [m]
  have hz : partitionCumulant mS = 0 := by
    apply h2 (Fin l) mS S hS hS'
    · simp [mS, hm₀]
    · intro Q
      have h₁ : (Q ∩ S) ∩ S = Q ∩ S := by simp [inter_assoc]
      have h₂ : (Q ∩ S) \ S = ∅ := by ext a; simp
      have h₃ : (Q \ S) ∩ S = ∅ := by ext a; simp
      have h₄ : (Q \ S) \ S = Q \ S := by ext a; simp
      simp only [mS, h₁, h₂, h₃, h₄, hm₀, mul_one, one_mul]
  have hprod (Q : Finset (Fin l)) : 0 ≤ ∏ i ∈ Q, v i := prod_nonneg fun i _ => hv i
  have hm' (Q : Finset (Fin l)) : |m Q| ≤ K * ∏ i ∈ Q, v i :=
    (hm Q).trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) (hprod Q))
  have hmS (Q : Finset (Fin l)) : |mS Q| ≤ K * ∏ i ∈ Q, v i := by
    have hd : Disjoint (Q ∩ S) (Q \ S) := disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp hi').2 (mem_inter.mp hi).2
    have hu : (Q ∩ S) ∪ (Q \ S) = Q := by ext i; simp; tauto
    calc
      _ = |m (Q ∩ S)| * |m (Q \ S)| := abs_mul _ _
      _ ≤ (2 * ∏ i ∈ Q ∩ S, v i) * (2 * ∏ i ∈ Q \ S, v i) :=
        mul_le_mul (hm _) (hm _) (abs_nonneg _) (mul_nonneg (by norm_num) (hprod _))
      _ = 4 * ∏ i ∈ Q, v i := by
        calc
          _ = 4 * ((∏ i ∈ Q ∩ S, v i) * (∏ i ∈ Q \ S, v i)) := by ring
          _ = _ := by rw [← prod_union hd, hu]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (hprod Q)
  have h := partition_difference_bound m mS v hK₀ (exp_pos (-r * d)).le hv hm' hmS
    (herror d S hS hsep)
  rw [hz, sub_zero, ← jointCumulant_eq_partitionCumulant μ f inferInstance hMoments] at h
  calc
    _ ≤ partitionSplitConstant l K * exp (-r * d) * ∏ k, v k := h
    _ ≤ (2 + partitionSplitConstant l K) * exp (-r * d) * ∏ k, v k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (exp_pos _).le) (hprod univ)
    _ = _ := by
      rw [mul_right_comm]
      dsimp only [d]
      rw [mul_div_assoc]

/-- Proposition 7.11, Steps 1 and 2 (paper lines 1332–1353). -/
public theorem cumulantBoundsSplit_of (h1 : Phi44.ConditionalLawBounds.Stmt)
    (h2 : Phi44.PartitionCumulant.eq_zero_of_split.Stmt) : Phi44.CumulantBounds.Split.Stmt := by
  classical
  unfold CumulantBounds.Split.Stmt
  unfold ConditionalLawBounds.Stmt at h1
  filter_upwards [h1, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with c hc hc₀
  filter_upwards [hc] with ϱ hϱ
  filter_upwards [hϱ] with κ hκ
  filter_upwards [hκ] with δ hδ
  filter_upwards [hδ] with Λ hΛ
  filter_upwards [hΛ, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ζ hζ hζ₀
  filter_upwards [hζ] with ϱ' hϱ'
  obtain ⟨C, hC, hCev⟩ := hϱ'
  obtain ⟨A, hA, hArow⟩ := coarse_weight_upper hc₀
  filter_upwards [hCev, growth_threshold hζ₀ hC.le hA.le] with b hb hsmall
  filter_upwards [hb] with ε₀ hε
  intro l hl N hN rs hrs
  obtain ⟨D, hD, hDrow⟩ := fine_weight_upper (show 0 < rs / 2 by linarith only [hrs.1])
  let p : ℝ := ((2 * l : ℕ) : ℝ) * (N + 1)
  let K := max 4 (2 * (l : ℝ) ^ 2 * (C + 1))
  let J := exp (4 * c) + ((l : ℝ) * D) ^ (2 * l) * (2 * exp (C * p ^ 2 + p + 4 * c)) * D
  have hK : 4 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hP₀ : 0 ≤ partitionSplitConstant l K := partitionSplitConstant_nonneg l hK₀
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨(2 + partitionSplitConstant l K) * J, by positivity, ?_⟩
  intro θ hθ Λ' ς hb₀ hbOdd M hM hEven m V hV hV₀ f x s hf ψ
  obtain ⟨hDensity, hProb, hExp, hCov, hMGF, hMean⟩ :=
    hε θ hθ Λ' ς hbOdd M hEven m V hV ψ
  let μ := conditionalLaw b V ψ
  let _ : IsProbabilityMeasure μ := hProb
  let r := min (c / (b : ℝ)) (rs / 4)
  let B := cumulantGrowth ζ l b N
  let T := ∑ i, coarseGrowth b r B (x i) ψ
  let G (φ : TorusField (b * M)) := ∑ i, localGrowth rs N (x i) φ
  have hr : 0 ≤ r := le_min (div_nonneg hc₀.le (Nat.cast_nonneg _)) (by linarith only [hrs.1])
  have hrc : r ≤ c / b := min_le_left _ _
  have hrr : r ≤ rs := (min_le_right _ _).trans (by linarith only [hrs.1])
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hN' : 0 ≤ N + 1 := by linarith only [hN]
  obtain ⟨R, hR, hRbound, hInt, hMom⟩ :=
    local_envelope_moments hl hExp hc₀.le hrs.1 hr hrr hrc hN' hB hC.le hA hD (hsmall l hl N hN)
      (hArow b M) (hDrow (b * M)) ψ x hMGF (hMean hV₀)
  have hv (i : Fin l) : 0 ≤ s i * R :=
    mul_nonneg (local_size_nonneg hf i) (zero_le_one.trans hR)
  have hs : 0 ≤ ∏ i, s i := prod_nonneg fun i _ => local_size_nonneg hf i
  have hJM : HasJointMoments μ f := fun Q => local_product_integrable hf Q (hInt _)
  have hgrad (Q : Finset (Fin l)) : HasExpGradient (fun φ => ∏ i ∈ Q, f i φ) := by
    apply local_product_exp_gradient hf hrs.1.le Q
      (D := (l : ℝ) * Fintype.card (TorusSite (b * M))) (a := N + 1) (by positivity)
    intro φ
    calc
      _ ≤ ∑ _ : Fin l, Fintype.card (TorusSite (b * M)) * exp ((N + 1) * ‖φ‖) :=
        sum_le_sum fun i _ => localGrowth_exp_bound hrs.1.le hN' (x i) φ
      _ = _ := by simp [mul_assoc]
  have hMom' (Q : Finset (Fin l)) : |∫ φ, ∏ i ∈ Q, f i φ ∂μ| ≤ 2 * ∏ i ∈ Q, s i * R := by
    let W := ∏ i ∈ Q, s i
    have hW : 0 ≤ W := prod_nonneg fun i _ => local_size_nonneg hf i
    have hq : Q.card ≤ 2 * l := (Q.card_le_univ.trans_eq (Fintype.card_fin l)).trans (by omega)
    have h' := integral_mono (hJM Q).abs ((hInt Q.card).const_mul W) (local_product_value hf Q)
    calc
      _ ≤ ∫ φ, |∏ i ∈ Q, f i φ| ∂μ := by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun φ => ∏ i ∈ Q, f i φ) (μ := μ))
      _ ≤ ∫ φ, W * G φ ^ Q.card ∂μ := h'
      _ = W * ∫ φ, G φ ^ Q.card ∂μ := integral_const_mul _ _
      _ ≤ W * (2 * R ^ Q.card) := mul_le_mul_of_nonneg_left (hMom _ hq) hW
      _ = _ := by rw [prod_mul_distrib, prod_const]; dsimp [W]; ring
  refine ⟨hDensity, hJM, fun i j => ?_⟩
  have h := cumulant_from_split_moments hl h2 hJM x (fun k => s k * R) hv hK hMom'
    (fun d S hS hsep Q => (split_moment_error hζ₀.le hr hrc hrr hC.le
      (zero_le_one.trans hR) hf hgrad hInt hMom hCov S hS hsep Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos (-r * d)).le)
        (prod_nonneg fun k _ => hv k))) i j
  let e := exp (-r * torusDist (x i) (x j) / l)
  have he : 0 ≤ e := (exp_pos _).le
  change |jointCumulant μ f| ≤ _ * (∏ i, s i) * e * T
  calc
    _ ≤ (2 + partitionSplitConstant l K) * ((∏ i, s i) * R ^ l) * e := by
      simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using h
    _ ≤ (2 + partitionSplitConstant l K) * ((∏ i, s i) * (J * T)) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRbound hs) (by positivity)) he
    _ = _ := by ring

end Phi44.Proofs
