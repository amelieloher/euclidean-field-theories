module

public import SigmaModel.Proofs.Gap.PairsFail.Geometry
public import SigmaModel.Proofs.Gap.PairsFail.Local
public import SigmaModel.Proofs.Gap.GoodRing.BadSide
public import SigmaModel.Proofs.Gap.EntropyAcross.Parallel
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# GapPairsFail: all pairs fail with probability at most `e^(-s)` (P2:L5982–5987, L6001–6010)

There are `8 n` pairs. If all fail, one of the eight side positions is bad for `n` pairs. The
windows at one position are separated bands, so their joint law is close to the product of the
marginals (`GapParallelProduct`), and each is bad with small probability (`GapBadSide`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapPairsFail

/-- Among `8 n` trials which all fail in one of eight ways, one way occurs `n` times. -/
theorem measure_all_fail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (E : ℕ → Fin 8 → Set Ω) (B : ℝ≥0∞)
    (h : ∀ τ, ∀ I ∈ (Finset.range (8 * n)).powersetCard n,
      μ {z | ∀ i ∈ I, z ∈ E i τ} ≤ B) :
    μ {z | ∀ i < 8 * n, ∃ τ, z ∈ E i τ} ≤ 8 * 2 ^ (8 * n) * B := by
  have cover : {z | ∀ i < 8 * n, ∃ τ, z ∈ E i τ} ⊆
      ⋃ τ : Fin 8, ⋃ I ∈ (Finset.range (8 * n)).powersetCard n, {z | ∀ i ∈ I, z ∈ E i τ} := by
    intro z hz
    have : ∀ i, ∃ τ, i < 8 * n → z ∈ E i τ := by
      intro i
      by_cases hi : i < 8 * n
      · obtain ⟨τ, hτ⟩ := hz i hi
        exact ⟨τ, fun _ => hτ⟩
      · exact ⟨0, fun hi' => absurd hi' hi⟩
    choose f hf using this
    obtain ⟨τ, -, hτ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := Finset.range (8 * n)) (t := Finset.univ) (f := f) (n := n)
      (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simp)
    obtain ⟨I, hI, hIc⟩ := Finset.exists_subset_card_eq hτ
    refine Set.mem_iUnion.2 ⟨τ, Set.mem_iUnion₂.2 ⟨I, ?_, fun i hi => ?_⟩⟩
    · exact Finset.mem_powersetCard.2 ⟨hI.trans (Finset.filter_subset _ _), hIc⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 (hI hi)
      exact hi2 ▸ hf i (Finset.mem_range.1 hi1)
  have hcard : ((Finset.range (8 * n)).powersetCard n).card ≤ 2 ^ (8 * n) := by
    rw [Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_le_two_pow _ _
  have one : ∀ τ : Fin 8, μ (⋃ I ∈ (Finset.range (8 * n)).powersetCard n,
      {z | ∀ i ∈ I, z ∈ E i τ}) ≤ 2 ^ (8 * n) * B := by
    intro τ
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (h τ)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hcard) _
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun τ _ => one τ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  norm_num

/-- The numerical estimate, P2:L6008–6010. -/
theorem numbers {C c A α δ s r κ t L : ℝ} {n B : ℕ} (hC : 0 < C) (hc : 0 < c) (hA : 1 ≤ A)
    (hα : 1 ≤ α) (hδ1 : δ ≤ 1) (hr : 1 ≤ r) (hL0 : 0 ≤ L)
    (hL : L ≤ 3 * A * r ^ α) (hs0 : 0 ≤ s) (hsr : Real.log r ≤ s)
    (hsα : 4 * α * Real.log r ≤ c * δ * s) (hκ : δ * s ≤ κ + 1) (ht : (B : ℝ) * s / 2 ≤ t)
    (hn : 4 ≤ c * δ * n) (hB : 4 ≤ c * ((B : ℝ) - 1))
    (hM : 8 * 2 ^ (8 * n) * ((66 * (25 * A ^ 2 * C) * Real.exp c) ^ n +
      8 * n * (25 * A ^ 2 * C)) ≤ r) :
    8 * 2 ^ (8 * n) * ((66 * (C * (2 + L) ^ 2 * Real.exp (-c * κ))) ^ n +
      ((8 * n : ℕ) : ℝ) * (C * (2 + L) ^ 2 * Real.exp (-c * t))) ≤ Real.exp (-s) := by
  have hr0 : 0 < r := by linarith
  set K := 25 * A ^ 2 * C with hK
  have hK0 : 0 < K := by positivity
  have hrα : 1 ≤ r ^ α := Real.one_le_rpow hr (by linarith)
  have hsq : (2 + L) ^ 2 ≤ 25 * A ^ 2 * Real.exp (c * δ * s / 2) := by
    have h1 : 2 + L ≤ 5 * A * r ^ α := by nlinarith
    have h2 : (r ^ α) ^ 2 ≤ Real.exp (c * δ * s / 2) := by
      rw [Real.rpow_def_of_pos hr0, sq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc (2 + L) ^ 2 ≤ (5 * A * r ^ α) ^ 2 := by gcongr
      _ = 25 * A ^ 2 * (r ^ α) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hCsq : C * (2 + L) ^ 2 ≤ K * Real.exp (c * δ * s / 2) := by
    calc C * (2 + L) ^ 2 ≤ C * (25 * A ^ 2 * Real.exp (c * δ * s / 2)) := by gcongr
      _ = _ := by rw [hK]; ring
  have hp : 66 * (C * (2 + L) ^ 2 * Real.exp (-c * κ)) ≤
      66 * K * Real.exp c * Real.exp (-(c * δ * s / 2)) := by
    have h1 : Real.exp (-c * κ) ≤ Real.exp c * Real.exp (-(c * δ * s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc 66 * (C * (2 + L) ^ 2 * Real.exp (-c * κ))
        ≤ 66 * (K * Real.exp (c * δ * s / 2) * (Real.exp c * Real.exp (-(c * δ * s)))) := by
          gcongr
      _ = 66 * K * Real.exp c * (Real.exp (c * δ * s / 2) * Real.exp (-(c * δ * s))) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hpn : (66 * (C * (2 + L) ^ 2 * Real.exp (-c * κ))) ^ n ≤
      (66 * K * Real.exp c) ^ n * Real.exp (-(2 * s)) := by
    refine (pow_le_pow_left₀ (by positivity) hp n).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hn hs0]
  have he : C * (2 + L) ^ 2 * Real.exp (-c * t) ≤ K * Real.exp (-(2 * s)) := by
    refine (mul_le_mul_of_nonneg_right hCsq (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 := mul_le_mul_of_nonneg_left ht hc.le
    have h2 := mul_le_mul_of_nonneg_right hB hs0
    have h3 : c * δ * s ≤ c * s := by
      have := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hc.le hs0)
      linarith
    linarith
  have hMs : 8 * 2 ^ (8 * n) * ((66 * K * Real.exp c) ^ n + 8 * n * K) ≤ Real.exp s := by
    refine hM.trans ?_
    rw [← Real.exp_log hr0]
    exact Real.exp_le_exp.2 hsr
  calc 8 * 2 ^ (8 * n) * ((66 * (C * (2 + L) ^ 2 * Real.exp (-c * κ))) ^ n +
        ((8 * n : ℕ) : ℝ) * (C * (2 + L) ^ 2 * Real.exp (-c * t)))
      ≤ 8 * 2 ^ (8 * n) * ((66 * K * Real.exp c) ^ n * Real.exp (-(2 * s)) +
          ((8 * n : ℕ) : ℝ) * (K * Real.exp (-(2 * s)))) := by gcongr
    _ = 8 * 2 ^ (8 * n) * ((66 * K * Real.exp c) ^ n + 8 * n * K) * Real.exp (-(2 * s)) := by
        push_cast; ring
    _ ≤ Real.exp s * Real.exp (-(2 * s)) := by gcongr
    _ = Real.exp (-s) := by rw [← Real.exp_add]; ring_nf

/-- The radius of the ring of pair `i` which carries side `τ`. -/
def radius (l b σ κ i : ℕ) (τ : Fin 8) : ℕ :=
  if τ.val < 4 then l + (i + 1) * σ else l + b - (i + 1) * σ - κ

/-- The side of the rectangle of the strip `τ`. -/
def side (τ : Fin 8) : Fin 4 := ⟨τ.val % 4, Nat.mod_lt _ (by norm_num)⟩

theorem pairStrips_eq {w : ℕ} (D : Rectangle w) (l b σ κ i : ℕ) (τ : Fin 8) :
    D.pairStrips l b σ κ i τ = D.ringSide (radius l b σ κ i τ) κ κ (side τ) := by
  unfold Rectangle.pairStrips Rectangle.ringStrips radius side
  by_cases h : τ.val < 4
  · simp only [dite_eq_left h, ite_eq_left h]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h).symm
  · simp only [dite_eq_right h, ite_eq_right h]
    congr 1
    refine Fin.ext ?_
    change τ.val - 4 = τ.val % 4
    omega

theorem ringAxis_eq (τ : Fin 8) : ringAxis τ = nfirst (side τ) := by
  unfold ringAxis nfirst side
  rfl

theorem radius_bounds {l b σ κ i m : ℕ} (τ : Fin 8) (hσ : 10 * κ ≤ σ) (hl : 3 * κ ≤ l)
    (hb : (m + 2) * σ ≤ b) (hi : i < m) :
    3 * κ ≤ radius l b σ κ i τ ∧ l + 2 * κ ≤ radius l b σ κ i τ ∧
      radius l b σ κ i τ + 3 * κ ≤ l + b := by
  have h1 : (i + 1) * σ ≤ m * σ := Nat.mul_le_mul_right σ (by omega)
  have h2 : σ ≤ (i + 1) * σ := Nat.le_mul_of_pos_left σ (by omega)
  have h3 : (m + 2) * σ = m * σ + 2 * σ := by ring
  unfold radius
  split_ifs <;> omega

/-- All pairs fail with small probability, at fixed radius and step. -/
theorem law_all_fail_le {X : Type} [MeasurableSpace X] (v : VertexLaw X) {C c : ℝ} (hC : 0 < C)
    (hc : 0 < c) (hinc : v.increments C c) (hpar : v.parallel C c) (D : Rectangle v.w)
    {κ σ l b r n : ℕ} (hκ : 1 ≤ κ) (hσ : 10 * κ ≤ σ) (hl : 3 * κ ≤ l)
    (hb : (8 * n + 2) * σ ≤ b) (hlr : l + b ≤ r) (hw : D.longest + 4 * r ≤ v.w) :
    v.law {z | ∀ i < 8 * n, ∃ τ : Fin 8, v.badSide (D.pairStrips l b σ κ i τ).sites
        ((D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ) z} ≤
      ENNReal.ofReal (8 * 2 ^ (8 * n) *
        ((66 * (C * (2 + ((D.longest + 2 * r : ℕ) : ℝ)) ^ 2 * Real.exp (-c * κ))) ^ n +
          ((8 * n : ℕ) : ℝ) * (C * (2 + ((D.longest + 2 * r : ℕ) : ℝ)) ^ 2 *
            Real.exp (-c * ((σ - 5 * κ : ℕ) : ℝ))))) := by
  set L := D.longest + 2 * r with hL
  set p := 66 * (C * (2 + (L : ℝ)) ^ 2 * Real.exp (-c * κ)) with hp
  set e := C * (2 + (L : ℝ)) ^ 2 * Real.exp (-c * ((σ - 5 * κ : ℕ) : ℝ)) with he
  have hp0 : 0 ≤ p := by positivity
  have he0 : 0 ≤ e := by positivity
  have : IsProbabilityMeasure v.law := GapAnnulus.Bounded.isProbability_law ⟨C, hinc.1⟩
  have hlb : 1 ≤ l := by omega
  have hr : 1 ≤ r := by omega
  set o := (D.expand (l + b - 1)).origin with ho
  have hsq : ∀ i < 8 * n, ∀ τ : Fin 8,
      window D (radius l b σ κ i τ) κ (side τ) ⊆ square o L := by
    intro i hi τ
    obtain ⟨h1, h2, h3⟩ := radius_bounds τ hσ hl hb hi
    exact (window_subset_ring D h1 hκ hlb h2 h3 hlr hw _).trans (ring_subset_square D hlr)
  let E : ℕ → Fin 8 → Set v.Array := fun i τ => {z | v.badSide
    (D.ringSide (radius l b σ κ i τ) κ κ (side τ)).sites
    ((D.ringSide (radius l b σ κ i τ) κ κ (side τ)).outerStrips (nfirst (side τ)) κ) z}
  have hone : ∀ i < 8 * n, ∀ τ, v.law (E i τ) ≤ ENNReal.ofReal p := by
    intro i hi τ
    obtain ⟨h1, -, -⟩ := radius_bounds τ hσ hl hb hi
    have hsep := bands_piece D h1 hκ (by omega) (side τ)
    have hdis := disjoint_of_bands hκ hsep
    refine (GapBadSide.proof X v C c hC hc hinc _ _ hdis).2.trans ?_
    refine (mul_le_mul_right (hpar _ _ hdis o L κ (by omega) (by omega) hκ (hsq i hi τ)
      hsep) 66).trans_eq ?_
    rw [hp, ENNReal.ofReal_mul (p := 66) (by norm_num), ENNReal.ofReal_ofNat]
  have hmany : ∀ τ, ∀ I ∈ (Finset.range (8 * n)).powersetCard n,
      v.law {z | ∀ i ∈ I, z ∈ E i τ} ≤ ENNReal.ofReal (p ^ n + ((8 * n : ℕ) : ℝ) * e) := by
    intro τ I hI
    obtain ⟨hI, hIc⟩ := Finset.mem_powersetCard.1 hI
    have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    let W : ℕ → v.Sites := fun i => window D (radius l b σ κ i τ) κ (side τ)
    let A : ∀ i, Set (W i → X) := fun i => {f | i ∈ I → ext (W i) x₀ f ∈ E i τ}
    have hA : ∀ i, MeasurableSet (A i) := by
      intro i
      by_cases hi : i ∈ I
      · have hm : MeasurableSet (E i τ) := by
          obtain ⟨h1, -, -⟩ := radius_bounds τ hσ hl hb (Finset.mem_range.1 (hI hi))
          exact (GapBadSide.proof X v C c hC hc hinc _ _
            (disjoint_of_bands hκ (bands_piece D h1 hκ (by omega) (side τ)))).1
        have : A i = ext (W i) x₀ ⁻¹' E i τ := by
          ext f
          exact ⟨fun h => h hi, fun h _ => h⟩
        rw [this]
        exact measurable_ext _ _ hm
      · have : A i = Set.univ := Set.eq_univ_of_forall fun f h => absurd h hi
        rw [this]
        exact MeasurableSet.univ
    have hAE : ∀ (i : ℕ) (z : v.Array), (fun x : W i => z x) ∈ A i ↔ (i ∈ I → z ∈ E i τ) := by
      intro i z
      exact imp_congr_right fun _ => badSide_ext v (Finset.Subset.refl _) x₀ z
    have hsep : ∀ i < 8 * n, Disjoint (W i) ((Finset.Ico (i + 1) (8 * n)).biUnion W) ∧
        CountBandsSeparated (σ - 5 * κ) (W i) ((Finset.Ico (i + 1) (8 * n)).biUnion W) := by
      intro i hi
      have h : CountBandsSeparated (σ - 5 * κ) (W i)
          ((Finset.Ico (i + 1) (8 * n)).biUnion W) := by
        by_cases hτ : τ.val < 4
        · simp only [W, radius, ite_eq_left hτ]
          exact bands_inner D (side τ) hκ hσ hl hb hlr (by omega) hi
        · simp only [W, radius, ite_eq_right hτ]
          exact bands_outer D (side τ) hκ hσ hl hb hlr (by omega) hi
      exact ⟨disjoint_of_bands (by omega) h, h⟩
    have key := GapParallelProduct.proof X v C c hC hc hinc hpar (8 * n) W o L (σ - 5 * κ)
      (by omega) (by omega) (by omega) (fun i hi => hsq i hi τ) hsep A hA
    have hset : {z : v.Array | ∀ i ∈ I, z ∈ E i τ} =
        {z | ∀ i < 8 * n, (fun x : W i => z x) ∈ A i} := by
      ext z
      simp only [Set.mem_ofPred_eq, hAE]
      exact ⟨fun h i _ hi => h i hi, fun h i hi => h i (Finset.mem_range.1 (hI hi)) hi⟩
    rw [hset]
    refine key.trans ?_
    rw [ENNReal.ofReal_add (pow_nonneg hp0 _) (mul_nonneg (Nat.cast_nonneg _) he0)]
    refine add_le_add ?_ le_rfl
    have hprod : ∀ i ∈ Finset.range (8 * n),
        v.law {z | (fun x : W i => z x) ∈ A i} ≤ if i ∈ I then ENNReal.ofReal p else 1 := by
      intro i hi
      split_ifs with hiI
      · refine (measure_mono fun z hz => ?_).trans (hone i (Finset.mem_range.1 hi) τ)
        exact (hAE i z).1 hz hiI
      · exact prob_le_one
    refine (Finset.prod_le_prod hprod).trans_eq ?_
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hI, Finset.prod_const, hIc,
      ENNReal.ofReal_pow hp0]
  have hall := measure_all_fail_le v.law n E _ hmany
  have hset : {z : v.Array | ∀ i < 8 * n, ∃ τ : Fin 8,
        v.badSide (D.pairStrips l b σ κ i τ).sites
          ((D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ) z} =
      {z | ∀ i < 8 * n, ∃ τ, z ∈ E i τ} := by
    simp only [pairStrips_eq, ringAxis_eq, E, Set.mem_ofPred_eq]
  rw [hset]
  refine hall.trans_eq ?_
  rw [ENNReal.ofReal_mul (p := 8 * 2 ^ (8 * n)) (by positivity),
    ENNReal.ofReal_mul (p := 8) (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

end GapPairsFail

open GapPairsFail

/-- All pairs fail with probability at most `e^(-s)`, P2:L5982–5987, L6001–6010. -/
theorem GapPairsFail.proof : GapPairsFail.Stmt := by
  intro X _ _ F hF A α δ hA hα hδ hδ1
  obtain ⟨C, c, hC, hc, hreg⟩ := hF
  set n := ⌈4 / (c * δ)⌉₊ with hn
  set B₁ := max 10 (⌈4 / c⌉₊ + 1) with hB₁
  set A₀ := max 1 (max (4 * α / (c * δ)) (1 / δ)) with hA₀
  set M := 8 * 2 ^ (8 * n) * ((66 * (25 * A ^ 2 * C) * Real.exp c) ^ n +
    8 * n * (25 * A ^ 2 * C)) with hM
  set N := 16 * (8 * n + 2) * B₁ with hN
  have hn1 : 1 ≤ n := Nat.ceil_pos.2 (by positivity)
  have hB10 : 10 ≤ B₁ := le_max_left _ _
  have hN0 : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hA₀1 : 1 ≤ A₀ := le_max_left _ _
  refine ⟨8 * n, B₁, A₀, 1 / N, max N (max 12 ⌈M⌉₊), by omega, by omega, by linarith,
    div_pos one_pos (by exact_mod_cast hN0), ?_⟩
  intro j r v hr D hD hw hlen l b hl hlb hb s hs1 hs2 κ σ
  have hrN : N ≤ r := (le_max_left _ _).trans hr
  have hr12 : 12 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hrM : M ≤ r :=
    (Nat.le_ceil M).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hr)
  have hrR : (12 : ℝ) ≤ r := by exact_mod_cast hr12
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le hr0]
    have := Real.exp_one_lt_three
    linarith
  have hsr : Real.log r ≤ s :=
    (le_mul_of_one_le_left (by linarith) hA₀1).trans hs1
  have hs0 : 0 ≤ s := by linarith
  have hsα : 4 * α * Real.log r ≤ c * δ * s := by
    have h1 : 4 * α / (c * δ) * Real.log r ≤ s :=
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (by linarith)).trans hs1
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hc hδ)] at h1
    linarith
  have hδs : 1 ≤ δ * s := by
    have h1 : 1 / δ * Real.log r ≤ s :=
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (by linarith)).trans hs1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hδ] at h1
    linarith
  have hκ1 : 1 ≤ κ := Nat.le_floor (by exact_mod_cast hδs)
  have hκδ : δ * s ≤ κ + 1 := (Nat.lt_floor_add_one _).le
  have hceil : (⌈s⌉₊ : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs0).le
  have hκceil : κ ≤ ⌈s⌉₊ :=
    (Nat.floor_le_floor (mul_le_of_le_one_left hs0 hδ1)).trans (Nat.floor_le_ceil s)
  have hσ : 10 * κ ≤ σ := Nat.mul_le_mul hB10 hκceil
  have hσr : 8 * ((8 * n + 2) * σ) ≤ r := by
    have h1 : s * N ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by exact_mod_cast hN0)] at hs2
      exact hs2
    have h2 : (N : ℝ) ≤ r := by exact_mod_cast hrN
    have h3 : (σ : ℝ) ≤ B₁ * (s + 1) := by
      simp only [σ, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
    have h4 : (N : ℝ) = 16 * (8 * n + 2) * B₁ := by simp [hN]
    have h5 : (8 : ℝ) * ((8 * n + 2) * σ) ≤ r := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 8 * (8 * n + 2) by positivity)
      rw [h4] at h1 h2
      linarith
    exact_mod_cast h5
  have hbσ : (8 * n + 2) * σ ≤ b := by omega
  have hσ2 : 2 * σ ≤ (8 * n + 2) * σ := Nat.mul_le_mul_right σ (by omega)
  have hl3 : 3 * κ ≤ l := by omega
  have hlr : l + b ≤ r := by omega
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let Y : ℕ → Fin 8 → v.Sites := fun i τ => (D.pairStrips l b σ κ i τ).sites
  let U : ℕ → Fin 8 → v.Sites := fun i τ =>
    (D.pairStrips l b σ κ i τ).outerStrips (ringAxis τ) κ
  have hsub : ∀ i < 8 * n, ∀ τ, Y i τ ∪ U i τ ⊆ D.ring l b := by
    intro i hi τ
    obtain ⟨h1, h2, h3⟩ := radius_bounds τ hσ hl3 hbσ hi
    simp only [Y, U, pairStrips_eq, ringAxis_eq]
    exact window_subset_ring D h1 hκ1 (by omega) h2 h3 hlr hw _
  have hinc := (hreg j).2.1
  have hmeas : ∀ i < 8 * n, ∀ τ, MeasurableSet {q | v.badSide (Y i τ) (U i τ) q} := by
    intro i hi τ
    obtain ⟨h1, -, -⟩ := radius_bounds τ hσ hl3 hbσ hi
    refine (GapBadSide.proof X v C c hC hc hinc _ _ ?_).1
    simp only [Y, U, pairStrips_eq, ringAxis_eq]
    exact disjoint_of_bands hκ1 (bands_piece D h1 hκ1 (by omega) (side τ))
  let Bad : Set (D.ring l b → X) :=
    {f | ∀ i < 8 * n, ∃ τ, v.badSide (Y i τ) (U i τ) (ext (D.ring l b) x₀ f)}
  have hBad : MeasurableSet Bad := by
    have : Bad = ⋂ i, ⋂ (_ : i < 8 * n), ⋃ τ,
        ext (D.ring l b) x₀ ⁻¹' {q | v.badSide (Y i τ) (U i τ) q} := by
      ext f
      simp only [Bad, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      MeasurableSet.iUnion fun τ => measurable_ext _ _ (hmeas i hi τ)
  have hiff : ∀ z : v.Array, (fun x : D.ring l b => z x) ∈ Bad ↔
      ∀ i < 8 * n, ∃ τ, v.badSide (Y i τ) (U i τ) z := by
    intro z
    exact forall₂_congr fun i hi => exists_congr fun τ => badSide_ext v (hsub i hi τ) x₀ z
  refine ⟨Bad, hBad, ?_, fun z hz => ?_⟩
  · have hres : Measurable fun (z : v.Array) (x : D.ring l b) => z x :=
      measurable_pi_iff.2 fun x => measurable_pi_apply _
    rw [marginal, Measure.map_apply hres hBad]
    have : (fun (z : v.Array) (x : D.ring l b) => z x) ⁻¹' Bad =
        {z | ∀ i < 8 * n, ∃ τ, v.badSide (Y i τ) (U i τ) z} := Set.ext hiff
    rw [this]
    refine (law_all_fail_le v hC hc hinc (hreg j).2.2 D hκ1 hσ hl3 hbσ hlr hw).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hrα : (r : ℝ) ≤ (r : ℝ) ^ α := Real.self_le_rpow_of_one_le (by linarith) hα
    have hLr : ((D.longest + 2 * r : ℕ) : ℝ) ≤ 3 * A * (r : ℝ) ^ α := by
      have h1 : (r : ℝ) ^ α ≤ A * (r : ℝ) ^ α :=
        le_mul_of_one_le_left (by positivity) hA
      push_cast
      linarith
    have ht : (B₁ : ℝ) * s / 2 ≤ ((σ - 5 * κ : ℕ) : ℝ) := by
      have h1 : σ ≤ 2 * (σ - 5 * κ) := by omega
      have h2 : (σ : ℝ) ≤ 2 * ((σ - 5 * κ : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : (B₁ : ℝ) * s ≤ (σ : ℝ) := by
        simp only [σ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      linarith
    have hncδ : 4 ≤ c * δ * n := by
      have h1 : 4 / (c * δ) ≤ n := Nat.le_ceil _
      rw [div_le_iff₀ (mul_pos hc hδ)] at h1
      linarith
    have hBc : 4 ≤ c * ((B₁ : ℝ) - 1) := by
      have h1 : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈4 / c⌉₊ + 1 : ℕ) : ℝ) ≤ B₁ := by exact_mod_cast le_max_right 10 _
      push_cast at h2
      rw [div_le_iff₀ hc] at h1
      have := mul_le_mul_of_nonneg_left (show (⌈4 / c⌉₊ : ℝ) ≤ (B₁ : ℝ) - 1 by linarith) hc.le
      linarith
    exact numbers hC hc hA hα hδ1 (by linarith) (Nat.cast_nonneg _) hLr hs0 hsr hsα hκδ ht
      hncδ hBc hrM
  · rw [hiff] at hz
    push Not at hz
    exact hz

end SigmaModel
