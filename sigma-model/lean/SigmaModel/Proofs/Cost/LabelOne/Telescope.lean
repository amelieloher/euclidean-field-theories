module

public import SigmaModel.Proofs.Cost.LabelOne.Layer
public import SigmaModel.Proofs.Cost.LabelOne.Averages
public import SigmaModel.Proofs.Cost.LabelOne.Summation

/-! The resampling telescope for one fixed rotation plane, L4876–L4913. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

open FormCalc

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
  {β r m p : ℝ} {Q : Finset (Site (t 0) (t 0))}

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "ν" => torusLaw β (t 0) (t 0) n

/-- The one-plane coefficients, their parent norms, and the resampling decay. -/
structure PlaneData (n L J k : ℕ) (φ : ℝ → ℝ) (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (β p m : ℝ) (Q : Finset (Site (t 0) (t 0))) (C : ℝ) where
  f : Site (t 0) (t 0) → Config (Site (t 0) (t 0)) n → ℝ
  N : Site (t 0) (t 0) → ℝ
  norm_nonneg : ∀ x, 0 ≤ N x
  moment : ∀ x, Measurable (f x) ∧
    MemLp (f x) (ENNReal.ofReal (coefficientOrder p m)) (torusLaw β (t 0) (t 0) n) ∧
    lpNorm (f x) (ENNReal.ofReal (coefficientOrder p m)) (torusLaw β (t 0) (t 0) n) ≤ N x
  constant_on_parent : ∀ x y, (rectChain t t).liftAncestor (fun _ => ordinaryGrid φ L) 0 k x =
    (rectChain t t).liftAncestor (fun _ => ordinaryGrid φ L) 0 k y → f x = f y
  support : ∀ x, ¬ cell φ L t k
    ((rectChain t t).liftAncestor (fun _ => ordinaryGrid φ L) 0 k x) ⊆ Q → f x = 0
  decay : ∀ l ≤ k, ∀ x, lpNorm (f x - liftExteriorAvg β
    (cell φ L t l ((rectChain t t).liftAncestor (fun _ => ordinaryGrid φ L) 0 l x)) (f x))
      (ENNReal.ofReal (coefficientOrder p m)) (torusLaw β (t 0) (t 0) n) ≤
    C * (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 3 * N x

variable {C : ℝ} (P : PlaneData n L J k φ t β p m Q C)

@[expose] noncomputable def PlaneData.avg (l : ℕ) (x : Site (t 0) (t 0)) : Ω → ℝ :=
  liftExteriorAvg β (cell φ L t l ((rectChain t t).liftAncestor g 0 l x)) (P.f x)

@[expose] noncomputable def PlaneData.delta (l : ℕ) (x : Site (t 0) (t 0)) : Ω → ℝ :=
  if l = k then P.avg l x else P.avg l x - P.avg (l + 1) x

@[expose] noncomputable def PlaneData.err (x : Site (t 0) (t 0)) : Ω → ℝ := P.f x - P.avg 0 x

theorem avg_bounds (hn : 0 < n) (hm : 1 < m) (hmp : m < p)
    (l : ℕ) (x : Site (t 0) (t 0)) :
    Measurable (P.avg l x) ∧
    DependsOn (P.avg l x) ((cell φ L t l ((rectChain t t).liftAncestor g 0 l x) :
      Set (Site (t 0) (t 0)))ᶜ) ∧
    MemLp (P.avg l x) (ENNReal.ofReal (coefficientOrder p m)) ν ∧
    lpNorm (P.avg l x) (ENNReal.ofReal (coefficientOrder p m)) ν ≤ P.N x := by
  obtain ⟨h1, h2, h3, h4⟩ := exteriorAvg_bounds hn β _ (P.f x) (P.moment x).1
    (by linarith [coefficientOrder_ge hm hmp]) (P.moment x).2.1
  exact ⟨h1, h2, h3, h4.trans (P.moment x).2.2⟩

private theorem avg_constant (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J) (hk : k ≤ J)
    (l i : ℕ) (hli : l ≤ i) (hik : i ≤ k) {x y : Site (t 0) (t 0)}
    (hxy : (rectChain t t).liftAncestor g 0 l x = (rectChain t t).liftAncestor g 0 l y) :
    P.avg i x = P.avg i y := by
  have eq_at (j : ℕ) (hlj : l ≤ j) (hj : j ≤ J) :
      (rectChain t t).liftAncestor g 0 j x = (rectChain t t).liftAncestor g 0 j y := by
    rw [ancestor_nested hL hX hlj hj x, ancestor_nested hL hX hlj hj y, hxy]
  rw [PlaneData.avg, PlaneData.avg, eq_at i hli (hik.trans hk),
    P.constant_on_parent _ _ (eq_at k (hli.trans hik) hk)]

private theorem avg_zero (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    (hk : k ≤ J) {l : ℕ} (hl : l ≤ k) (i : ℕ) (x : Site (t 0) (t 0))
    (hx : ¬ cell φ L t l ((rectChain t t).liftAncestor g 0 l x) ⊆ Q) :
    P.avg i x = 0 := by
  have hbad : ¬ cell φ L t k ((rectChain t t).liftAncestor g 0 k x) ⊆ Q :=
    fun h => hx ((cell_subset hL hX hl hk x).trans h)
  rw [PlaneData.avg, P.support x hbad, exteriorAvg_zero]

theorem delta_bounds (hn : 0 < n) (hL : 0 < L)
    (hX : (rectChain t t).IsCompatible g J) (hk : k ≤ J)
    (hm : 1 < m) (hmp : m < p) (l : ℕ) (hl : l ≤ k) (x : Site (t 0) (t 0)) :
    Measurable (P.delta l x) ∧ MemLp (P.delta l x) (ENNReal.ofReal (coefficientOrder p m)) ν ∧
      DependsOn (P.delta l x) ((cell φ L t l ((rectChain t t).liftAncestor g 0 l x) :
        Set (Site (t 0) (t 0)))ᶜ) := by
  obtain ⟨h1, h2, h3, _⟩ := avg_bounds P hn hm hmp l x
  by_cases hlk : l = k
  · simpa [PlaneData.delta, hlk] using And.intro h1 (And.intro h3 h2)
  obtain ⟨h1', h2', h3', _⟩ := avg_bounds P hn hm hmp (l + 1) x
  refine ⟨by simpa [PlaneData.delta, hlk] using h1.sub h1',
    by simpa [PlaneData.delta, hlk] using h3.sub h3', ?_⟩
  intro ω ω' hw
  have hsub := cell_subset hL hX (Nat.le_succ l) (by omega : l + 1 ≤ J) x
  have hw' : ∀ z ∈ (↑(cell φ L t (l + 1)
    ((rectChain t t).liftAncestor g 0 (l + 1) x)) : Set (Site (t 0) (t 0)))ᶜ, ω z = ω' z :=
    fun z hz => hw z (fun h => hz (hsub h))
  simp [PlaneData.delta, hlk, h2 hw, h2' hw']

theorem delta_const (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    (hk : k ≤ J) (l : ℕ) (hl : l ≤ k) (x y : Site (t 0) (t 0))
    (hxy : (rectChain t t).liftAncestor g 0 l x = (rectChain t t).liftAncestor g 0 l y) :
    P.delta l x = P.delta l y := by
  by_cases hlk : l = k
  · rw [PlaneData.delta, PlaneData.delta, ite_eq_left hlk, ite_eq_left hlk]
    exact avg_constant P hL hX hk l l le_rfl hl hxy
  simp [PlaneData.delta, hlk, avg_constant P hL hX hk l l le_rfl hl hxy,
    avg_constant P hL hX hk l (l + 1) (Nat.le_succ _) (by omega) hxy]

theorem delta_zero (hL : 0 < L) (hX : (rectChain t t).IsCompatible g J)
    (hk : k ≤ J) (l : ℕ) (hl : l ≤ k) (x : Site (t 0) (t 0))
    (hx : ¬ cell φ L t l ((rectChain t t).liftAncestor g 0 l x) ⊆ Q) :
    P.delta l x = 0 := by
  simp [PlaneData.delta, avg_zero P hL hX hk hl l x hx,
    avg_zero P hL hX hk hl (l + 1) x hx]

theorem delta_norm (hn : 0 < n) (hm : 1 < m) (hmp : m < p) (hC : 0 ≤ C)
    (l : ℕ) (hl : l ≤ k) (x : Site (t 0) (t 0)) :
    lpNorm (P.delta l x) (ENNReal.ofReal (coefficientOrder p m)) ν ≤
      (if l = k then 1 else 9 * C * (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 3) * P.N x := by
  let q := ENNReal.ofReal (coefficientOrder p m)
  have hq : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal (coefficientOrder p m)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [coefficientOrder_ge hm hmp])
  by_cases hlk : l = k
  · simpa [PlaneData.delta, hlk] using (avg_bounds P hn hm hmp l x).2.2.2
  let a := P.f x - P.avg l x
  let b := P.f x - P.avg (l + 1) x
  have hb : MemLp b q ν := (P.moment x).2.1.sub (avg_bounds P hn hm hmp (l + 1) x).2.2.1
  have he : P.delta l x = b - a := by
    rw [PlaneData.delta, ite_eq_right hlk]
    dsimp [a, b]
    abel
  have hl' : l + 1 ≤ k := by omega
  have h1 := P.decay l hl x
  have h2 := P.decay (l + 1) hl' x
  have hs : (1 + ((k - (l + 1) : ℕ) : ℝ))⁻¹ ≤
      2 * (1 + ((k - l : ℕ) : ℝ))⁻¹ := by
    have heq : k - l = k - (l + 1) + 1 := by omega
    rw [heq, Nat.cast_add, Nat.cast_one]
    have hx : 0 ≤ ((k - (l + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    field_simp
    linarith
  rw [he, ite_eq_right hlk]
  calc
    _ ≤ lpNorm b q ν + lpNorm a q ν := by
      exact lpNorm_sub_le hb hq
    _ ≤ _ := by
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hs 3
      have ht := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC) (P.norm_nonneg x)
      change lpNorm a q ν ≤ _ at h1
      change lpNorm b q ν ≤ _ at h2
      have hh := add_le_add (h2.trans ht) h1
      convert hh using 1; ring

/-- The last resampling error has the direct weighted Cauchy–Schwarz bound of L4890. -/
theorem error_bound (hn : 3 ≤ n) (hm : 1 < m) (hmp : m < p) (_hC : 0 ≤ C)
    (S : OneTest n (t 0) β r m Q) (τ : Bg.RotPlane n) :
    |costBoxPairing β Q S.v (planeField τ P.err) S.V| ^ 2 ≤
      ((n : ℝ) - 1) * (C * (1 + (k : ℝ))⁻¹ ^ 3) ^ 2 * ∑ x, (P.N x) ^ 2 := by
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β (t 0) (t 0)
  let q := ENNReal.ofReal (coefficientOrder p m)
  have hmE (x : Site (t 0) (t 0)) : Measurable (P.err x) ∧ MemLp (P.err x) q ν :=
    ⟨(P.moment x).1.sub (avg_bounds P hn0 hm hmp 0 x).1,
      (P.moment x).2.1.sub (avg_bounds P hn0 hm hmp 0 x).2.2.1⟩
  have h2 (x : Site (t 0) (t 0)) : MemLp (P.err x) 2 ν :=
    (hmE x).2.mono_exponent (by
      calc
        (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        _ ≤ q := ENNReal.ofReal_le_ofReal (coefficientOrder_ge hm hmp))
  have hU := planeField_memLp τ P.err h2
  have hLocal : MemLp (fun η => arr (fun I : Idx Q n 1 =>
      planeField τ P.err η fun j => ((I j).1.val, (I j).2))) 2 ν := by
    apply MemLp.of_eval_piLp
    intro I
    simpa [arr] using hU.eval_piLp (fun j => ((I j).1.val, (I j).2))
  have hpair := (S.pair_bound hn0 _ (planeField_measurable τ P.err (fun x => (hmE x).1)) hLocal).2
  have hvLp : MemLp S.v (ENNReal.ofReal (m / (m - 1))) ν :=
    memLp_iff.mpr (S.hv.norm_le.trans_lt ENNReal.one_lt_top)
  have hv1 : lpNorm S.v (ENNReal.ofReal (m / (m - 1))) ν ≤ 1 := by
    simpa [← toReal_eLpNorm] using ENNReal.toReal_mono ENNReal.one_ne_top S.hv.norm_le
  have hZ : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) ν := memLp_const _
  have hd : 0 ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hInt (x : Site (t 0) (t 0)) : Integrable (fun η => S.v η * P.err x η ^ 2) ν := by
    simpa using (weighted_square hm hmp hvLp hv1 (hmE x).2 hZ).1
  have hB (x : Site (t 0) (t 0)) :
      (∫ η, S.v η * P.err x η ^ 2 ∂ν) ≤
        (C * (1 + (k : ℝ))⁻¹ ^ 3 * P.N x) ^ 2 := by
    have he := (weighted_square hm hmp hvLp hv1 (hmE x).2 hZ).2
    have hLp1 : lpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) ν = 1 := by
      have hp : 0 < p := by linarith
      simp [hp]
    rw [hLp1, mul_one] at he
    simp only [mul_one] at he
    refine he.trans (pow_le_pow_left₀ lpNorm_nonneg ?_ 2)
    simpa [PlaneData.err, PlaneData.avg] using P.decay 0 (Nat.zero_le _) x
  apply hpair.trans
  calc
    _ ≤ ∫ η, ((n : ℝ) - 1) * ∑ x, S.v η * P.err x η ^ 2 ∂ν := by
      apply integral_mono_of_nonneg (.of_forall fun η => mul_nonneg (S.hv.nonneg η) (sq_nonneg _))
        ((integrable_finsetSum _ (fun x _ => hInt x)).const_mul _)
      exact .of_forall fun η => by
        have hh := mul_le_mul_of_nonneg_left (planeField_local_sq τ P.err Q η) (S.hv.nonneg η)
        simpa [Finset.mul_sum, mul_left_comm] using hh
    _ = ((n : ℝ) - 1) * ∑ x, ∫ η, S.v η * P.err x η ^ 2 ∂ν := by
      rw [integral_const_mul, integral_finsetSum _ (fun x _ => hInt x)]
    _ ≤ ((n : ℝ) - 1) * ∑ x, (C * (1 + (k : ℝ))⁻¹ ^ 3 * P.N x) ^ 2 := by
      gcongr; exact hB _
    _ = _ := by simp_rw [mul_pow, ← Finset.mul_sum, mul_assoc]

end SigmaModel.CostLabelOne
