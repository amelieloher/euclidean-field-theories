module

public import Phi44Eps.Proofs.S6.Removal.Predictor
import Phi44Eps.Proofs.S6.Removal.PairCoupling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# The minimum is largest without the couplings that meet the set (paper, proof of Lemma 6.6, lines 1376–1399)

`F(K)` is the minimum of `E_K[X_a²]` over `a ≥ 0` with support in `𝒯`. The couplings `K` run over the symmetric matrices between `isolatedMatrix J T`, where the couplings of
all pairs that meet `𝒯` are zero, and `J`. As in the paper, for `η > 0` a point `K` is taken at which `F(K) - η ∑ K` is largest, and it is shown that there all couplings that
meet `𝒯` vanish.

The paper differentiates `F`. Here (`cov_pos_of_max`) one coupling is lowered by `t`, the minimisers `a_t` for the lowered couplings give the covariance bound at `K` by the
exact formula of `PairCoupling.lean`, and `a_t → a` along a sequence by compactness and uniqueness.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.SetRemoval

open Signs

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- The couplings `J` with zero at all pairs of distinct sites that meet `T`. -/
@[expose] def isolatedMatrix (J : Matrix V V ℝ) (T : Finset V) : Matrix V V ℝ := fun a b => if a ≠ b ∧ (a ∈ T ∨ b ∈ T) then 0 else J a b

/-- The symmetric couplings between `isolatedMatrix J T` and `J`. -/
private def between (J : Matrix V V ℝ) (T : Finset V) : Set (V → V → ℝ) := {K | ∀ a b, K a b = K b a} ∩ Set.Icc (isolatedMatrix J T) J

omit [Fintype V] in
private theorem isCompact_between (J : Matrix V V ℝ) (T : Finset V) : IsCompact (between J T) := by
  refine isCompact_Icc.inter_left ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop)

omit [Fintype V] in
private theorem isolated_nonneg (hJ : IsFerromagnetic J) (T : Finset V) {a b : V} (hab : a ≠ b) : 0 ≤ isolatedMatrix J T a b := by
  unfold isolatedMatrix
  split_ifs
  · exact le_rfl
  · exact hJ.2 a b hab

omit [Fintype V] in
private theorem isolated_le (hJ : IsFerromagnetic J) (T : Finset V) (a b : V) : isolatedMatrix J T a b ≤ J a b := by
  unfold isolatedMatrix
  split_ifs with h
  · exact hJ.2 a b h.1
  · exact le_rfl

omit [Fintype V] in
private theorem isolated_symm (hJ : IsFerromagnetic J) (T : Finset V) (a b : V) : isolatedMatrix J T a b = isolatedMatrix J T b a := by
  simp only [isolatedMatrix, ne_comm (a := a), or_comm (a := a ∈ T), hJ.1.apply b a]

omit [Fintype V] in
private theorem ferro_of_between (hJ : IsFerromagnetic J) {T : Finset V} {K : V → V → ℝ} (hK : K ∈ between J T) : IsFerromagnetic (X := V) K :=
  ⟨Matrix.IsSymm.ext fun a b => hK.1 b a, fun a b hab => (isolated_nonneg hJ T hab).trans (hK.2.1 a b)⟩

/-- The minimum of `E_K[X_a²]` over the box. -/
private noncomputable def minLoss (T : Finset V) (M : ℝ) (K : V → V → ℝ) : ℝ := sInf ((fun a => predictLoss K a) '' predictBox T M)

variable {T : Finset V} {M : ℝ}

private theorem exists_minimiser (hM : 0 ≤ M) (K : V → V → ℝ) :
    ∃ a ∈ predictBox T M, minLoss T M K = predictLoss K a ∧ ∀ b ∈ predictBox T M, predictLoss K a ≤ predictLoss K b := by
  refine isCompact_Icc.exists_sInf_image_eq_and_le ⟨0, mem_predictBox.2 ⟨fun _ => le_rfl, fun v => ?_⟩⟩
    (continuous_loss.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [Pi.zero_apply]
  split_ifs
  exacts [hM, le_rfl]

private theorem continuous_minLoss : Continuous (minLoss T M) :=
  IsCompact.continuous_sInf (f := fun (K : V → V → ℝ) (a : V → ℝ) => predictLoss K a) isCompact_Icc continuous_loss

/-- At a maximum, `cov(X_a², σ(x)σ(y)) > 0` for every pair that meets `T` and has a positive coupling (the left part of (e.bubble.rr)). -/
private theorem cov_pos_of_max (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) {K : V → V → ℝ} (hK : K ∈ between J T)
    (hmax : ∀ L ∈ between J T, minLoss T M L - η * ∑ a, ∑ b, L a b ≤ minLoss T M K - η * ∑ a, ∑ b, K a b)
    {x y : V} (hx : x ∈ T) (hxy : x ≠ y) (hpos : 0 < K x y) {a : V → ℝ} (ha : a ∈ predictBox T M)
    (hmin : ∀ b ∈ predictBox T M, predictLoss K a ≤ predictLoss K b) :
    0 < signMean K (fun s => signSum (fun v => 1 - a v) s ^ 2 * (signField 1 s x * signField 1 s y)) - predictLoss K a * signTwoPoint K x y := by
  let δ := min (K x y) (1 / 2)
  have hδ : 0 < δ := lt_min hpos (by norm_num)
  let t (n : ℕ) : ℝ := δ * (1 / ((n : ℝ) + 1))
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have htδ (n : ℕ) : t n ≤ δ := by
    refine mul_le_of_le_one_right hδ.le ?_
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have ht : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rwa [mul_zero] at this
  let L (n : ℕ) : V → V → ℝ := fun p q => K p q - t n * pairMatrix x y p q
  have hD0 (p q : V) : 0 ≤ pairMatrix x y p q := by
    unfold pairMatrix
    split_ifs <;> norm_num
  have hL (n : ℕ) : L n ∈ between J T := by
    refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩
    · have : pairMatrix x y p q = pairMatrix x y q p := by
        simp only [pairMatrix, and_comm (a := p = x), and_comm (a := p = y)]
        exact add_comm _ _
      change K p q - _ = K q p - _
      rw [hK.1 p q, this]
    · change _ ≤ K p q - t n * pairMatrix x y p q
      have hle : t n ≤ K x y := (htδ n).trans (min_le_left _ _)
      by_cases h₁ : p = x ∧ q = y
      · obtain ⟨rfl, rfl⟩ := h₁
        have e₁ : isolatedMatrix J T p q = 0 := ite_eq_left ⟨hxy, .inl hx⟩
        have e₂ : pairMatrix p q p q = 1 := by simp [pairMatrix, hxy]
        rw [e₁, e₂, mul_one]
        exact sub_nonneg.2 hle
      · by_cases h₂ : p = y ∧ q = x
        · obtain ⟨rfl, rfl⟩ := h₂
          have e₁ : isolatedMatrix J T p q = 0 := ite_eq_left ⟨hxy.symm, .inr hx⟩
          have e₂ : pairMatrix q p p q = 1 := by simp [pairMatrix, hxy.symm]
          rw [e₁, e₂, mul_one]
          exact sub_nonneg.2 (hle.trans (hK.1 q p).le)
        · simp only [pairMatrix, h₁, h₂, ite_false, add_zero, mul_zero, sub_zero]
          exact hK.2.1 p q
    · exact (sub_le_self _ (mul_nonneg (ht0 n).le (hD0 p q))).trans (hK.2.2 p q)
  have hsum (n : ℕ) : ∑ p, ∑ q, L n p q = ∑ p, ∑ q, K p q - 2 * t n := by
    have h := sum_pairMatrix x y fun _ _ => (1 : ℝ)
    simp only [mul_one] at h
    simp only [L, sum_sub_distrib, ← mul_sum, h]
    ring
  choose b hb hbeq hbmin using fun n => exists_minimiser (T := T) hM (L n)
  obtain ⟨a₀, _, haeq, ha₀⟩ := exists_minimiser (T := T) hM K
  have hcov (n : ℕ) : η / 2 ≤ signMean K (fun s => signSum (fun v => 1 - b n v) s ^ 2 * (signField 1 s x * signField 1 s y)) -
      predictLoss K (b n) * signTwoPoint K x y := by
    refine covariance_of_decrease K x y _ hη (ht0 n) ((htδ n).trans (min_le_right _ _)) ?_
    have h1 := hmax (L n) (hL n)
    rw [hsum, hbeq, haeq] at h1
    have h2 := ha₀ (b n) (hb n)
    change predictLoss (L n) (b n) + _ ≤ predictLoss K (b n)
    linarith
  obtain ⟨a', ha', φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hLlim : Tendsto (fun n => L (φ n)) atTop (𝓝 K) := by
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => ?_
    have := ((ht.comp hφ.tendsto_atTop).mul_const (pairMatrix x y p q)).const_sub (K p q)
    rwa [zero_mul, sub_zero] at this
  have hmin' : ∀ c ∈ predictBox T M, predictLoss K a' ≤ predictLoss K c := fun c hc =>
    le_of_tendsto_of_tendsto' ((continuous_loss.tendsto (K, a')).comp (hLlim.prodMk_nhds hlim))
      ((continuous_loss.tendsto (K, c)).comp (hLlim.prodMk_nhds tendsto_const_nhds)) fun n => hbmin (φ n) c hc
  rw [minimiser_unique ha ha' hmin hmin']
  exact (half_pos hη).trans_le (ge_of_tendsto' (((continuous_lossCov K x y).tendsto a').comp hlim) fun n => hcov (φ n))

/-- At a maximum no pair that meets `T` has a positive coupling (lines 1393–1399). -/
private theorem coupling_eq_zero_of_max (hJ : IsFerromagnetic J) (hM : 2 * (Fintype.card V : ℝ) ^ 2 < M) {η : ℝ} (hη : 0 < η) {K : V → V → ℝ}
    (hK : K ∈ between J T) (hmax : ∀ L ∈ between J T, minLoss T M L - η * ∑ a, ∑ b, L a b ≤ minLoss T M K - η * ∑ a, ∑ b, K a b)
    {x y : V} (hx : x ∈ T) (hxy : x ≠ y) : K x y = 0 := by
  have hM0 : 0 ≤ M := le_trans (by positivity) hM.le
  have hF := ferro_of_between hJ hK
  obtain ⟨a, ha, _, hmin⟩ := exists_minimiser (T := T) hM0 K
  have hrr {x y : V} (hx : x ∈ T) (hxy : x ≠ y) (hpos : 0 < K x y) : 0 < predictCorr K a x * predictCorr K a y := by
    have h1 := cov_pos_of_max hM0 hη hK hmax hx hxy hpos ha hmin
    have h2 := covariance_sq_le hF (fun v => 1 - a v) x y
    exact pos_of_mul_pos_right (h1.trans_le h2) zero_le_two
  obtain ⟨h0, h1⟩ := mem_predictBox.1 ha
  have hzero {v : V} (hv : v ∈ T) (hav : 0 < a v) : predictCorr K a v = 0 :=
    le_antisymm (corr_nonpos hF hM ha hmin hv) (corr_nonneg_of_pos ha hmin hv hav)
  have hle (v : V) : a v ≤ 1 := by
    by_cases hv : v ∈ T
    · rcases (h0 v).eq_or_lt with hav | hav
      · rw [← hav]; exact zero_le_one
      · have hr := hzero hv hav
        have hiso : ∀ w, w ≠ v → K v w = 0 := fun w hw => by
          by_contra hne
          have h := hrr hv hw.symm (lt_of_le_of_ne (hF.2 v w hw.symm) (Ne.symm hne))
          rw [hr, zero_mul] at h
          exact lt_irrefl _ h
        rw [predictCorr_eq K, sum_eq_single v (fun w _ hw => ?_) fun h => absurd (mem_univ v) h, signTwoPoint_self K, mul_one] at hr
        · exact (sub_eq_zero.1 hr).ge
        · have hs : signTwoPoint K w v = signTwoPoint K v w := by
            simp only [signTwoPoint, ferroTwoPoint, mul_comm]
          rw [hs, signTwoPoint_isolated hF.1 hw.symm hiso, mul_zero]
    · have := h1 v
      rw [ite_eq_right hv] at this
      exact this.trans zero_le_one
  have hr0 : predictCorr K a x = 0 := by
    refine le_antisymm (corr_nonpos hF hM ha hmin hx) ?_
    rw [predictCorr_eq K]
    exact sum_nonneg fun w _ => mul_nonneg (sub_nonneg.2 (hle w)) (signTwoPoint_nonneg hF w x)
  by_contra hne
  have h := hrr hx hxy (lt_of_le_of_ne (hF.2 x y hxy) (Ne.symm hne))
  rw [hr0, zero_mul] at h
  exact lt_irrefl _ h

/-- (e.bubble.FJ): some `a ≥ 0` with support in `T` has `E[X_a²] ≤ E₀[X_{1_T}²]`, where `E₀` has no couplings that meet `T`. -/
theorem exists_predictor (hJ : IsFerromagnetic J) (T : Finset V) : ∃ a : V → ℝ, (∀ v, 0 ≤ a v) ∧ (∀ v, v ∉ T → a v = 0) ∧
    predictLoss J a ≤ predictLoss (isolatedMatrix J T) fun v => if v ∈ T then 1 else 0 := by
  set M : ℝ := 2 * (Fintype.card V : ℝ) ^ 2 + 1 with hMdef
  have hM : 2 * (Fintype.card V : ℝ) ^ 2 < M := lt_add_one _
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  set P := predictLoss (isolatedMatrix J T) fun v => if v ∈ T then 1 else 0 with hP
  have hJ₀ : (isolatedMatrix J T : V → V → ℝ) ∈ between J T := ⟨isolated_symm hJ T, le_rfl, isolated_le hJ T⟩
  have hJ₁ : (J : V → V → ℝ) ∈ between J T := ⟨fun a b => hJ.1.apply b a, isolated_le hJ T, le_rfl⟩
  have hP₀ : minLoss T M (isolatedMatrix J T) ≤ P := by
    obtain ⟨a, _, e, hmin⟩ := exists_minimiser (T := T) hM0 (isolatedMatrix J T)
    rw [e]
    refine hmin _ (mem_predictBox.2 ⟨fun v => ?_, fun v => ?_⟩) <;> split_ifs
    exacts [zero_le_one, le_rfl, hM1, le_rfl]
  have key (η : ℝ) (hη : 0 < η) : minLoss T M J ≤ P + η * (∑ a, ∑ b, J a b - ∑ a, ∑ b, isolatedMatrix J T a b) := by
    have hc : Continuous fun K : V → V → ℝ => minLoss T M K - η * ∑ a, ∑ b, K a b := continuous_minLoss.sub (by fun_prop)
    obtain ⟨K, hK, hmax⟩ := (isCompact_between J T).exists_isMaxOn ⟨_, hJ₀⟩ hc.continuousOn
    have hmax' : ∀ L ∈ between J T, minLoss T M L - η * ∑ a, ∑ b, L a b ≤ minLoss T M K - η * ∑ a, ∑ b, K a b := fun L hL => hmax hL
    have hKeq : K = isolatedMatrix J T := by
      funext a b
      by_cases h : a ≠ b ∧ (a ∈ T ∨ b ∈ T)
      · rw [isolatedMatrix, ite_eq_left h]
        rcases h.2 with ha | hb
        · exact coupling_eq_zero_of_max hJ hM hη hK hmax' ha h.1
        · rw [hK.1 a b]
          exact coupling_eq_zero_of_max hJ hM hη hK hmax' hb h.1.symm
      · refine le_antisymm ?_ (hK.2.1 a b)
        rw [isolatedMatrix, ite_eq_right h]
        exact hK.2.2 a b
    have h := hmax' J hJ₁
    rw [hKeq] at h
    linarith
  obtain ⟨a, ha, e, _⟩ := exists_minimiser (T := T) hM0 J
  obtain ⟨h0, h1⟩ := mem_predictBox.1 ha
  refine ⟨a, h0, fun v hv => le_antisymm ?_ (h0 v), ?_⟩
  · have := h1 v
    rwa [ite_eq_right hv] at this
  rw [← e]
  refine le_of_forall_pos_le_add fun r hr => ?_
  set S := ∑ a, ∑ b, J a b - ∑ a, ∑ b, isolatedMatrix J T a b
  have hS : 0 < |S| + 1 := by positivity
  refine (key (r / (|S| + 1)) (by positivity)).trans (add_le_add_right ?_ P)
  rw [div_mul_eq_mul_div, div_le_iff₀ hS]
  exact mul_le_mul_of_nonneg_left ((le_abs_self S).trans (le_add_of_nonneg_right zero_le_one)) hr.le

end Phi44Eps.Proofs.SetRemoval
