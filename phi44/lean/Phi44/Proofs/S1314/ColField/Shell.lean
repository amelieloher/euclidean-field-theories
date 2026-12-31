module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Off-diagonal shell sum

Use graph-distance rings of width (a), with an inner ball of radius
(a/2). The graph distance is bounded by twice the Euclidean distance,
which gives the separation needed in paper lines 5204–5206.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.ColField

private theorem inv_exp_gap {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have he : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm 1 x] using Real.add_one_le_exp x)
  have hl : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hh : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    ring
  have hr : x / (1 + x) ≤ 1 - Real.exp (-x) := by rw [hh]; linarith only [he]
  refine (inv_anti₀ (by positivity) hr).trans_eq ?_
  rw [inv_div, add_div, div_self hx.ne', one_div, add_comm]

/-- At scale (a), the total exponential weight on a torus
is bounded uniformly in its side. -/
public theorem exponential_mass {L : ℕ} [NeZero L] {c a : ℝ} (hc : 0 < c) (ha : 1 ≤ a)
    (x : TorusSite L) :
    ∑ y, Real.exp (-(c * torusDist x y / a)) ≤ (2 + 8 / c) ^ 4 * a ^ 4 := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 < c / a := div_pos hc ha₀
  calc
    _ = ∑ y, Real.exp (-(c / a) * torusDist x y) := Finset.sum_congr rfl fun y _ => by
      congr 1
      ring
    _ ≤ coerciveExpMass (c / a) := coercive_sum_exp _ hr _
    _ ≤ _ := by
      unfold coerciveExpMass
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by
        exact mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))) _ _
      calc
        _ ≤ 2 * (1 + ((c / a) / 4)⁻¹) := mul_le_mul_of_nonneg_left (inv_exp_gap (by positivity)) (by norm_num)
        _ = 2 + (8 / c) * a := by field_simp; ring
        _ ≤ _ := by linarith only [ha]

private theorem shell_card {L : ℕ} [NeZero L] {a : ℝ} (ha : 1 ≤ a)
    (k : ℕ) (S : Finset (TorusSite L))
    (hS : ∀ x ∈ S, (torusDist1 x 0 : ℝ) ≤ ((k : ℝ) + 1) * a) :
    (S.card : ℝ) ≤ (Real.exp 1 * 10 ^ 4) * (((k : ℝ) + 1) * a) ^ 4 := by
  let t := ((k : ℝ) + 1) * a
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg k)) ha
  have ht₀ := zero_lt_one.trans_le ht
  have he (x : TorusSite L) (hx : x ∈ S) : 1 ≤ Real.exp 1 * Real.exp (-(torusDist 0 x / t)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have h : torusDist 0 x ≤ t := (torusDist_le_dist1 0 x).trans
      (by rw [torusDist1_symm 0 x]; exact hS x hx)
    linarith only [(div_le_one₀ ht₀).2 h]
  calc
    _ = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, Real.exp 1 * Real.exp (-(torusDist 0 x / t)) := Finset.sum_le_sum he
    _ ≤ Real.exp 1 * ∑ x : TorusSite L, Real.exp (-(torusDist 0 x / t)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      have hh := exponential_mass (by norm_num : (0 : ℝ) < 1) ht (0 : TorusSite L)
      simp only [one_mul, div_one] at hh
      rw [mul_assoc]
      have hh' : ∑ y : TorusSite L, Real.exp (-(torusDist 0 y / t)) ≤ 10 ^ 4 * t ^ 4 := by
        convert hh using 1
        norm_num
      exact mul_le_mul_of_nonneg_left hh' (Real.exp_nonneg _)

public theorem add_resolvent {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    {mass g R : ℝ} {a b u v : TorusField L → TorusSite L → ℂ}
    {U V : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : IsHResolvent μ mass g R a u U) (hv : IsHResolvent μ mass g R b v V) :
    IsHResolvent μ mass g R (fun φ x => a φ x + b φ x) (fun φ x => u φ x + v φ x)
      (fun x φ y => U x φ y + V x φ y) := by
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  have hu' := hu.2.2.1
  have hv' := hv.2.2.1
  refine ⟨hu.1, fun x => (hu.2.1 x).add (hv.2.1 x), ?_, ?_⟩
  · simpa only [one_mul] using TwoGrad.hVecDomain_lincomb hu' hv' 1 1
  · intro w W hw
    have hh := TwoGrad.hForm_lincomb mass g hw hu' hv' 1 1
    have hl := TwoGrad.l2InnerField_lincomb (fun i => (hw i).1.1) (fun i => (hu' i).1.1)
      (fun i => (hv' i).1.1) 1 1
    have hL := TwoGrad.l2InnerField_lincomb (fun i => (hw i).1.1) hu.2.1 hv.2.1 1 1
    simp only [one_mul] at hh hl hL
    rw [hh, hl, hL, mul_add s, mul_add s]
    change hForm μ mass g w W u U + hForm μ mass g w W v V +
        (s * l2InnerField μ w u + s * l2InnerField μ w v) =
      s * l2InnerField μ w a + s * l2InnerField μ w b
    exact (by linear_combination hu.2.2.2 w W hw + hv.2.2.2 w W hw)

private theorem resolvent_sum {L ι : ℕ} [NeZero L] {μ : Measure (TorusField L)} {mass g R : ℝ}
    (hR : 0 < R) (S : Finset (Fin ι))
    (f u : Fin ι → TorusField L → TorusSite L → ℂ) (U : Fin ι → TorusSite L → TorusField L → TorusSite L → ℂ)
    (h : ∀ k ∈ S, IsHResolvent μ mass g R (f k) (u k) (U k)) :
    IsHResolvent μ mass g R (fun φ x => ∑ k ∈ S, f k φ x) (fun φ x => ∑ k ∈ S, u k φ x)
      (fun x φ y => ∑ k ∈ S, U k x φ y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : IsWeakGrad μ (fun _ => 0) (fun _ _ => 0) :=
      ⟨MemLp.zero, fun _ => MemLp.zero, fun _ _ _ _ => by simp⟩
    refine ⟨hR, fun _ => MemLp.zero, fun _ => ⟨h0, by simp⟩, ?_⟩
    intro w W hw
    simp [hForm, l2InnerField]
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact add_resolvent (h k (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem restricted_sq {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    (A : Finset (TorusSite L)) (u : TorusField L → TorusSite L → ℂ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) :
    let V := fun φ => WithLp.toLp 2 (fun x : A => u φ x)
    (∫⁻ φ, ∑ x ∈ A, ‖u φ x‖ₑ ^ 2 ∂μ) = eLpNorm V 2 μ ^ 2 := by
  intro V
  have hV : MemLp V 2 μ := MemLp.of_eval_piLp (fun x : A => hu x)
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num)
    hV.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at he
  rw [he]
  apply lintegral_congr
  intro φ
  rw [← Finset.sum_attach A]
  symm
  have htop : (∑ x : A, ‖u φ x‖ₑ ^ 2) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top (by simp)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (by simp)) htop).mp
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.pow_ne_top (by simp))]
  simp only [ENNReal.toReal_pow, toReal_enorm, V, PiLp.norm_sq_eq_of_L2]

private theorem shell_series :
    ∃ B > (0 : ℝ), ∀ S : Finset ℕ,
      ∑ k ∈ S, ((k : ℝ) + 1) ^ 2 * Real.exp (-(k : ℝ) / 64) ≤ B := by
  have hS : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * Real.exp (-(k : ℝ) / 64)) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 2 (show (0 : ℝ) < 1 / 64 by norm_num)
    refine ((h.comp_injective Nat.succ_injective).mul_left (Real.exp (1 / 64))).congr ?_
    intro k
    simp only [Function.comp_apply, Nat.cast_succ]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  let B := 1 + ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.exp (-(k : ℝ) / 64)
  refine ⟨B, by exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun _ => by positivity), fun S => ?_⟩
  exact (hS.sum_le_tsum S (fun _ _ => by positivity)).trans (le_add_of_nonneg_left zero_le_one)

/-- The inner-ball error after replacing the constant datum by a
cutoff that agrees with it inside radius (a). -/
public theorem shell_resolvent_bound (hCol : Corrector.Stmt) (hRes : HResolventExistsUnique.Stmt) :
    ∃ B > (0 : ℝ), ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ {mass g : ℝ}, 0 < g →
      IsProbabilityMeasure (torusGibbs L mass g) → ∀ {R a : ℝ}, 1 ≤ R → R ≤ a →
      ∀ (f : TorusSite L → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x, (torusDist1 x 0 : ℝ) < a → f x = 0) →
      ∀ u U, IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => f x) u U →
        ∫⁻ φ, ∑ x ∈ Finset.univ.filter (fun x : TorusSite L => (torusDist1 x 0 : ℝ) ≤ a / 2),
          ‖u φ x‖ₑ ^ 2 ∂torusGibbs L mass g ≤ ENNReal.ofReal (B * a ^ 4 * Real.exp (-(a / (32 * R)))) := by
  classical
  obtain ⟨H, hH, hseries⟩ := shell_series
  let K := Real.exp 1 * 10 ^ 4
  let B := (2 * Real.sqrt K * H) ^ 2
  have hK : 0 < K := by positivity
  refine ⟨B, by positivity, ?_⟩
  intro L _ hL mass g hg hprob R a hR hRa f hf hzero u U hu
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hprob
  let A := Finset.univ.filter (fun x : TorusSite L => (torusDist1 x 0 : ℝ) ≤ a / 2)
  have ha := hR.trans hRa
  have ha₀ := zero_lt_one.trans_le ha
  have hR₀ := zero_lt_one.trans_le hR
  let index (x : TorusSite L) := ⌊(torusDist1 x 0 : ℝ) / a⌋₊
  let S := (Finset.univ.image index).erase 0
  let V (k : ℕ) := Finset.univ.filter fun x => index x = k
  let F (k : ℕ) (_ : TorusField L) (x : TorusSite L) := if x ∈ V k then f x else 0
  have hF (k : ℕ) (x : TorusSite L) : MemLp (fun φ => F k φ x) 2 μ := memLp_const _
  choose v W hVW using fun k => (hRes L mass g hg R hR₀ (F k) (hF k)).1
  let e := S.equivFin
  have hsum : IsHResolvent μ mass g R (fun φ x => ∑ k ∈ S, F k φ x)
      (fun φ x => ∑ k ∈ S, v k φ x) (fun x φ y => ∑ k ∈ S, W k x φ y) := by
    have h' := resolvent_sum hR₀ Finset.univ (fun i => F (e.symm i)) (fun i => v (e.symm i))
      (fun i => W (e.symm i)) (fun i _ => hVW (e.symm i))
    have he (b : ℕ → ℂ) : (∑ i, b (e.symm i)) = ∑ k ∈ S, b k :=
      (Equiv.sum_comp e.symm (fun i : S => b i)).trans (Finset.sum_attach S b)
    rw [show (fun φ x => ∑ i, F (e.symm i) φ x) = _ from funext fun φ => funext fun x => he (fun k => F k φ x),
      show (fun φ x => ∑ i, v (e.symm i) φ x) = _ from funext fun φ => funext fun x => he (fun k => v k φ x),
      show (fun x φ y => ∑ i, W (e.symm i) x φ y) = _ from
        funext fun x => funext fun φ => funext fun y => he (fun k => W k x φ y)] at h'
    exact h'
  have hfSum (φ : TorusField L) (x : TorusSite L) : (∑ k ∈ S, F k φ x) = f x := by
    by_cases h : index x = 0
    · have hlt : (torusDist1 x 0 : ℝ) / a < 1 := by
        have hlt := Nat.lt_floor_add_one ((torusDist1 x 0 : ℝ) / a)
        change _ < (index x : ℝ) + 1 at hlt
        simpa only [h, Nat.cast_zero, zero_add] using hlt
      have hz := hzero x (by simpa only [one_mul] using (div_lt_iff₀ ha₀).mp hlt)
      simp [F, hz]
    · have hmem : index x ∈ S := Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      rw [Finset.sum_eq_single_of_mem (index x) hmem]
      · simp [F, V]
      · intro k _ hne
        simp [F, V, Ne.symm hne]
  simp_rw [hfSum] at hsum
  have he := (hRes L mass g hg R hR₀ (fun _ x => f x) hu.2.1).2 u U _ _ hu hsum
  have hEA : ∀ᵐ φ ∂μ, ∀ x, u φ x = ∑ k ∈ S, v k φ x := ae_all_iff.mpr he
  have hlin : (∫⁻ φ, ∑ x ∈ A, ‖u φ x‖ₑ ^ 2 ∂μ) =
      ∫⁻ φ, ∑ x ∈ A, ‖∑ k ∈ S, v k φ x‖ₑ ^ 2 ∂μ :=
    lintegral_congr_ae (hEA.mono fun φ hf => Finset.sum_congr rfl fun x _ => by rw [hf])
  have hv (k : ℕ) (x : TorusSite L) : MemLp (fun φ => v k φ x) 2 μ := ((hVW k).2.2.1 x).1.1
  have hDat (k : ℕ) : sqNormField μ (F k) ≤ ENNReal.ofReal ((V k).card : ℝ) := by
    change (∫⁻ φ, ∑ x, ‖F k φ x‖ₑ ^ 2 ∂μ) ≤ _
    have hh (φ : TorusField L) : ∑ x, ‖F k φ x‖ₑ ^ 2 ≤ ∑ x ∈ V k, (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ V k
      · simp only [F, ite_eq_left hx, ite_eq_left (Finset.mem_filter.mp hx).2]
        exact (pow_le_pow_left' (by simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf x)) 2).trans_eq (one_pow _)
      · simp [F, hx]
    refine (lintegral_mono hh).trans_eq ?_
    simp
  have hdist (k : ℕ) (hk : k ∈ S) (hV : (A ×ˢ V k).Nonempty) :
      (k : ℝ) * a / 4 ≤ siteSetDist A (V k) := by
    rw [siteSetDist, dite_eq_left hV, Finset.le_inf'_iff]
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hfloor := Nat.floor_le (show 0 ≤ (torusDist1 y 0 : ℝ) / a by positivity)
    change (index y : ℝ) ≤ _ at hfloor
    rw [hy'] at hfloor
    have hdist₁ := (le_div_iff₀ ha₀).mp hfloor
    have htr : (torusDist1 y 0 : ℝ) ≤ (torusDist1 y x : ℝ) + (torusDist1 x 0 : ℝ) := by
      exact_mod_cast torusDist1_triangle y x 0
    have ht := torusDist1_le_two_dist x y
    rw [torusDist1_symm x y] at ht
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    nlinarith only [hdist₁, hx', htr, ht, mul_nonneg (sub_nonneg.mpr hk₁) ha₀.le]
  let w (k : ℕ) (φ : TorusField L) := WithLp.toLp 2 (fun x : A => v k φ x)
  have hnorm (k : ℕ) (hk : k ∈ S) :
      eLpNorm (w k) 2 μ ≤ ENNReal.ofReal
        (2 * Real.sqrt K * a ^ 2 * Real.exp (-(a / (64 * R))) *
          (((k : ℝ) + 1) ^ 2 * Real.exp (-(k : ℝ) / 64))) := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
    have hcard := shell_card ha k (V k) (fun x hx => by
      have hd := Nat.lt_floor_add_one ((torusDist1 x 0 : ℝ) / a)
      change _ < (index x : ℝ) + 1 at hd
      rw [(Finset.mem_filter.mp hx).2] at hd
      exact ((div_lt_iff₀ ha₀).mp hd).le)
    have hdist' : ∫⁻ φ, ∑ x ∈ A, ‖v k φ x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal ((2 * Real.exp (-((k : ℝ) * a / (32 * R)))) ^ 2) * sqNormField μ (F k) := by
      by_cases hV : (A ×ˢ V k).Nonempty
      · have ho := (hCol L hL mass g hg R hR).1 A (V k) _ _ _
          (fun φ x hx => by simp [F, hx]) (hVW k)
        apply ho.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have h := hdist k hk hV
        have hd := div_le_div_of_nonneg_right h (show 0 ≤ 8 * R by positivity)
        linarith only [hd, show (k : ℝ) * a / 4 / (8 * R) = (k : ℝ) * a / (32 * R) by ring]
      · have hh : sqNormField μ (F k) = 0 := by
          have hA : (0 : TorusSite L) ∈ A := by simp [A, torusDist1, cdist]; positivity
          have hV' : V k = ∅ := by
            by_contra hn
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
            exact hV ⟨(0, x), Finset.mem_product.mpr ⟨hA, hx⟩⟩
          simp [sqNormField, F, hV']
        have ho := (hCol L hL mass g hg R hR).1 A (V k) _ _ _
          (fun φ x hx => by simp [F, hx]) (hVW k)
        change sqNormField (torusGibbs L mass g) (F k) = 0 at hh
        change (∫⁻ φ, ∑ x ∈ A, ‖v k φ x‖ₑ ^ 2 ∂torusGibbs L mass g) ≤
          _ * sqNormField (torusGibbs L mass g) (F k)
        rw [hh, mul_zero]
        simpa only [hh, mul_zero] using ho
    have he : Real.exp (-((k : ℝ) * a / (32 * R))) ≤
        Real.exp (-(a / (64 * R))) * Real.exp (-(k : ℝ) / 64) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : a / R ≥ 1 := (le_div_iff₀ hR₀).mpr (by simpa only [one_mul] using hRa)
      have he : (k : ℝ) * (a / R) ≥ a / R + k - 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk₁) (sub_nonneg.mpr hh)]
      have h' : (k : ℝ) * (a / R) ≥ (a / R + k) / 2 := by linarith only [he, hk₁, hh]
      convert (neg_le_neg (div_le_div_of_nonneg_right h' (by norm_num : (0 : ℝ) ≤ 32))) using 1 <;> ring
    have hsq := hdist'.trans (mul_le_mul' le_rfl ((hDat k).trans (ENNReal.ofReal_le_ofReal hcard)))
    rw [restricted_sq A (v k) (hv k), ← ENNReal.ofReal_mul (sq_nonneg _)] at hsq
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simp only [ENNReal.rpow_two]
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine hsq.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpoly : K * (((k : ℝ) + 1) * a) ^ 4 = (Real.sqrt K * (((k : ℝ) + 1) * a) ^ 2) ^ 2 := by
      calc
        _ = (Real.sqrt K) ^ 2 * (((k : ℝ) + 1) * a) ^ 4 := by rw [Real.sq_sqrt hK.le]
        _ = _ := by ring
    rw [hpoly, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (2 * (Real.exp (-(a / (64 * R))) * Real.exp (-(k : ℝ) / 64))) *
          (Real.sqrt K * (((k : ℝ) + 1) * a) ^ 2) := by gcongr
      _ = _ := by ring
  have hsumLp : eLpNorm (fun φ => WithLp.toLp 2 (fun x : A => ∑ k ∈ S, v k φ x)) 2 μ ≤
      ENNReal.ofReal (2 * Real.sqrt K * a ^ 2 * Real.exp (-(a / (64 * R))) * H) := by
    have hE : (fun φ => WithLp.toLp 2 (fun x : A => ∑ k ∈ S, v k φ x)) = ∑ k ∈ S, w k := by
      funext φ
      apply WithLp.ofLp_injective
      funext x
      simp only [Finset.sum_apply, WithLp.ofLp_sum, w, Finset.sum_apply]
    rw [hE]
    refine (eLpNorm_sum_le (f := w) (s := S) (p := 2) (by norm_num)).trans ?_
    refine (Finset.sum_le_sum hnorm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hseries S) (by positivity))
  rw [show (∫⁻ φ, ∑ x ∈ A, ‖u φ x‖ₑ ^ 2 ∂μ) = _ from hlin,
    restricted_sq A _ (fun x => memLp_finsetSum _ fun k _ => hv k x)]
  refine (pow_le_pow_left' hsumLp 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [show Real.exp (-(a / (32 * R))) = Real.exp (-(a / (64 * R))) ^ 2 by
    rw [pow_two, ← Real.exp_add]; congr 1; ring]
  dsimp only [B]
  ring

end Phi44.Proofs.ColField
