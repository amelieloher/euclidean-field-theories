module

public import KPZ.Statements.Sec05.Interval
public import KPZ.Statements.Sec05.Energy
public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Sec05.Interval.Estimate
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Sec05.Trial.Bounds
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Proposition 5.15, one interval

The trial bounds, cancellation, comparison and energy estimates follow
Steps 1 to 4 of the proof of Proposition 5.15. The value identity is used in mild form.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open _root_.KPZ.Interval

private theorem norm'_of_bound {A E : Type*} [MeasurableSpace A] [TopologicalSpace E] [ENorm E]
    {μ : Measure A} {f : A → E} {p : ℝ} (hp : 0 < p) {C : ℝ}
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    eLpNorm' f p μ ≤ ENNReal.ofReal C := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne
  rwa [eLpNorm_real_eq hp hm] at h

/-- Proposition 5.15 from the four indicated inputs. -/
public theorem oneInterval_of (h1 : ValueAlongFlow.Stmt) (h2 : MultiplierComparison.Stmt)
    (h3 : HeightChange.Stmt) (h4 : MaximiserEnergy.Stmt) : OneInterval.Stmt := by
  classical
  intro η J n k _ p hp
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₂ : 1 ≤ 2*p := by linarith
  have hpheight : 1 ≤ 2*p*((k : ℝ)+1) := by
    exact hp₂.trans (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hcmp j := h2 η (n+2*j) (2*p) hp₂
  choose σ uc Cc hCmp using hcmp
  obtain ⟨α, ha0, ha, hAbsorb⟩ := chooseCutoffs σ (fun j => (hCmp j).1)
  obtain ⟨ut, Ct₀, hut, hTrial⟩ := trialBounds η J n α ha0 ha
  obtain ⟨uh, Ch₀, huh, hHeight⟩ := h3 η (2*p*((k : ℝ)+1)) hpheight
  obtain ⟨ue, Ce₀, hue, hEnergy⟩ := h4 η (2*p) hp₂
  let Ct := max 1 Ct₀
  let Ch := max 1 Ch₀
  let Ce := max 1 Ce₀
  let H : ℝ := ((k : ℝ)+1) * (1 + Ch^(k+1))
  let L (j : ℕ) := Trial.insertionConstant (n+2*j)
  let A := max 1 (max Ct (max Ce (max H
    (∑ j ∈ Finset.range (J+1), max 1 (max (L j) (Cc j))))))
  let C := max (3 * ((k : ℝ)+1) * ((J : ℝ)+1) * A^4) (J : ℝ)
  have hcne : (Finset.range (J+1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let Uc := (Finset.range (J+1)).inf' hcne uc
  have hucomp : 0 < Uc := (Finset.lt_inf'_iff hcne).2 (fun j _ => (hCmp j).2.1)
  let u₀ := min 1 (min ut (min uh (min ue Uc)))
  have hu₀ : 0 < u₀ := lt_min (by norm_num) (lt_min hut (lt_min huh (lt_min hue hucomp)))
  refine ⟨α, u₀, C, ha0, ha, hu₀, ?_⟩
  intro d v hw l hl hlt μ hμ Ω _ P _ ξ hξ M hM s T hT hT₁ hs i hi
  let : IsProbabilityMeasure μ := hμ.1
  let u := referenceCoupling η d v
  have hu : 0 < u := hw.coupling_pos
  have hu₁ : u ≤ 1 := hw.coupling_le.trans (min_le_left ..)
  have hwt : WeakCoupling η ut d v := weakCoupling_mono hw
    ((min_le_right ..).trans (min_le_left ..))
  have hwh : WeakCoupling η uh d v := weakCoupling_mono hw
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hwe : WeakCoupling η ue d v := weakCoupling_mono hw
    ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hwc (j : ℕ) (hj : j ≤ J) : WeakCoupling η (uc j) d v := weakCoupling_mono hw
    ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))))))
  have hs₁ : 1 ≤ s := hs.elim (fun h => h.ge) And.right
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hw.d_le_one).trans_eq ENNReal.ofReal_one).trans hl
  have hAdm {t : ℝ} (ht : t ∈ Icc 0 T) : IsAdmissibleTime l (s+T-t) := by
    refine ⟨by linarith [ht.2], ?_⟩
    rcases hs with rfl | ⟨hl', _⟩
    · exact Or.inl (by linarith [ht.1])
    · exact Or.inr hl'
  have hShort {t : ℝ} (ht : t ∈ Icc 0 T) : s+T-t ≤ 2 ∨ l = 1 := by
    rcases hs with rfl | ⟨hl', _⟩
    · exact Or.inl (by linarith [ht.1])
    · exact Or.inr hl'
  let D := trialCutoff α M
  have hD (j : ℕ) : 0 < D j := Real.exp_pos _
  let R (j : ℕ) := if j = 0 then 0 else 2 * α (j-1) + 1
  let B (j : ℕ) := Ct*u^j*(1+M)^j
  let K (j : ℕ) := Ct*u^j*Real.exp (R j*M)
  have hCt : 0 < Ct := zero_lt_one.trans_le (le_max_left ..)
  have hCh : 0 ≤ Ch := zero_le_one.trans (le_max_left ..)
  have hCe : 0 ≤ Ce := zero_le_one.trans (le_max_left ..)
  have hH : 0 ≤ H := by unfold H; positivity
  have hA : 1 ≤ A := le_max_left ..
  have hCtA : Ct ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hCeA : Ce ≤ A := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hHA : H ≤ A :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hA_sum (j : ℕ) (hj : j ≤ J) : max (L j) (Cc j) ≤ A := by
    refine (le_max_right (1 : ℝ) _).trans ?_
    have hsum : max 1 (max (L j) (Cc j)) ≤ ∑ j ∈ Finset.range (J+1), max 1 (max (L j) (Cc j)) :=
      Finset.single_le_sum (f := fun j => max 1 (max (L j) (Cc j)))
        (fun j _ => zero_le_one.trans (le_max_left ..))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hsum.trans ((le_max_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..))))
  have hTb (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) (j b : ℕ) (hj : j ≤ J) :=
    hTrial d v hwt l hl hlt M hM s hs f hf j b hj
  have hb (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) (j : ℕ) (hj : j ≤ i)
      (b : ℕ) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (X : Fin (n+2*j) → Plane) :
      |trialTest η d v l s D f j τ b X| ≤ B j :=
    ((hTb f hf j b (hj.trans hi)).2.1 τ hτ).2 X |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
        (by positivity))
  have hreg (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) (j : ℕ) (hj : j ≤ i) (b : ℕ) :
      Measurable (Function.uncurry (fun τ => trialTest η d v l s D f j τ b)) :=
    (hTb f hf j b (hj.trans hi)).1
  have hstar (f : (Fin n → Plane) → ℝ) (hf : f ∈ unitTests l n) (j : ℕ) (hj : j < i)
      (b : ℕ) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      let g := trialTest η d v l s D f j τ b
      ContDiff ℝ 1 g ∧ IsPeriodicTest l g ∧ starNorm l g ≤
        ENNReal.ofReal (K j * timeWeight T (T-τ)) := by
    have hh := hTb f hf j b (hj.le.trans hi)
    refine ⟨(hh.2.2 τ hτ).1, (hh.2.1 τ ⟨hτ.1.le,hτ.2⟩).1,
      (hh.2.2 τ hτ).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    simp only [timeWeight, sub_sub_cancel]
    apply mul_le_mul_of_nonneg_right _ (show (0 : ℝ) ≤ 1 + (Real.sqrt τ)⁻¹ by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.exp_pos _).le
  have hy (t : ℝ) (ht : t ∈ Ioo 0 T) :
      eLpNorm' (fun q : Height × Ω => coefficientWeight k
        (valueAlong η d v ξ (s+T) t q.1 0 q.2)) (2*p) (μ.prod P) ≤ ENNReal.ofReal H := by
    have hY₀ := measurable_flow_value (η := η) hw.d_pos hw.v_pos.le hdl hξ (s+T)
    have hY : Measurable (fun q : Height × Ω => valueAlong η d v ξ (s+T) t q.1 0 q.2) := by
      have hsection : Measurable (fun q : Height × Ω => (t, q)) := measurable_prodMk_left
      have hh := hY₀.comp hsection
      change Measurable (fun q : Height × Ω =>
        valueAlong η d v ξ (s+T) (max 0 t) q.1 0 q.2) at hh
      rwa [max_eq_right ht.1.le] at hh
    have hstart : IsAdmissibleTime l (s+T-T) := hAdm ⟨hT, le_rfl⟩
    have hend : IsAdmissibleTime l (s+T) := by simpa only [sub_zero] using hAdm ⟨le_rfl, hT⟩
    have hHb := hHeight d v hwh l hl hlt μ hμ Ω P ξ hξ (s+T) T hT hT₁ hstart hend 0 t
      ⟨ht.1.le, ht.2.le⟩
    have huT : u*T ≤ 1 := (mul_le_mul_of_nonneg_right hu₁ hT).trans (by simpa only [one_mul] using hT₁)
    have hsqrt : Real.sqrt (u*T) ≤ 1 :=
      (Real.sqrt_le_sqrt huT).trans_eq Real.sqrt_one
    have hChb := norm'_of_bound (by positivity : 0 < 2*p*((k : ℝ)+1)) hHb
    have hCb : eLpNorm' (fun q : Height × Ω => valueAlong η d v ξ (s+T) t q.1 0 q.2)
          (2*p*((k : ℝ)+1)) (μ.prod P) ≤ ENNReal.ofReal Ch :=
      hChb.trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)).trans
          (mul_le_of_le_one_right hCh hsqrt)))
    refine (coefficientWeight_bound hY hp₂ k hCb).trans_eq ?_
    unfold H
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_pow hCh, ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) :
      eLpNorm' (fun h : Height =>
        pairing η d v l (maximiser (s+T-t) h 0) (maximiser (s+T-t) h 0)) (2*p) μ ≤
        ENNReal.ofReal (Ce*u) :=
    (norm'_of_bound (by positivity) (hEnergy d v hwe l hl hlt μ hμ _ (hAdm ⟨ht.1.le,ht.2.le⟩)).2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hu.le))
  have hco (j : ℕ) (hj : j < i) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      eLpNorm' (fun h : Height => comparisonDefect η d v l (D j) (n+2*j)
        (maximiser (s+T-t) h 0)) (2*p) μ ≤ ENNReal.ofReal (A*u*(D j)^σ j) := by
    by_cases hcut : 2*d ≤ D j
    · have hpos := (hAdm ⟨ht.1.le, ht.2.le⟩).1
      have h := (hCmp j).2.2 d v (hwc j (hj.le.trans hi)) l hl hlt μ hμ (D j) (s+T-t)
        hcut (cutoff_le ha0 ha hM j) hpos (hShort ⟨ht.1.le,ht.2.le⟩)
      exact (norm'_of_bound (by positivity) h).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right ..).trans (hA_sum j (hj.le.trans hi))) hu.le)
          (Real.rpow_nonneg (hD j).le _)))
    · simp only [comparisonDefect_small (η := η) (v := v) (not_le.mp hcut), eLpNorm'_eq_lintegral_enorm,
        enorm_eq_self, ENNReal.zero_rpow_of_pos (show 0 < 2*p by positivity),
        lintegral_zero, ENNReal.zero_rpow_of_pos (show 0 < 1 / (2*p) by positivity), zero_le]
  have hEst := interval_estimate h1 hw.d_pos hw.v_pos.le hl hdl hlt hμ hξ hs₀ hT hT₁ hD
    n i k hp (fun j => by unfold B; positivity) (fun j _ => by unfold K; positivity)
    hb hreg hstar (ENNReal.ofReal H) (ENNReal.ofReal (Ce*u))
    (fun j => ENNReal.ofReal (A*u*(D j)^σ j)) hy he hco
  exact hEst.trans (collect_rates (i := i) (J := J) (k := k) (M := M)
    hi hu.le hu₁ hA hH hHA hCt.le hCtA hCe hCeA
    (fun j _ => Trial.insertionConstant_nonneg _) (fun j hj => (le_max_left ..).trans (hA_sum j (hj.trans hi)))
    (fun _ _ => zero_le_one.trans hA) (fun _ _ => le_rfl) (fun j _ => hAbsorb j))

end KPZ
