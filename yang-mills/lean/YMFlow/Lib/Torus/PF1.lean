module

public import YMFlow.Paper.Defs.S13
public import YMFlow.Lib.Series.Series07
public import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Haar.Haar03
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Torus.Torus13
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.PF1

/-!
# YMFlow.Lib.Torus.PF1

Shared with M4-M6 QuadApprox, moved unchanged except for the namespace,
from `YMFlow.M456.Proofs.LinearSolution`:
* `LinearSolution/Four.lean`: ℓ¹ fields `L1` (`add`, `smul`, `neg`, `sub`, `sum`, `memℓ2`), kernels with bounded row and
  column sums `KGood` (`kgood_of_inClass`, `act_L1`, `row_summable`, `iterate_L1`), `(Kⁿ A)^ = K̂ⁿ Â` (`KGood.ff_iterate`),
  `continuous_ff`, `integrableOn_of_continuous`;
* `LinearSolution/TestF.lean`: the transform of `curl* 1_p` (`ff_curlTest_eq`, `dot_ff_curlTest`, `vsq_ff_curlTest_le`,
  `L1_curlTest`);
* `LinearSolution/Eig.lean`: `ae_eig_le`, a.e. on `kbox` every eigenvalue of `K̂(k)` is `≤ ‖K‖`, with its helpers;
* `LinearSolution/Point.lean`: the clauses of l.km at one momentum `PtHyp` (`psd`, `M_h`, `low`, `piM`, `Mpi`,
  `C_nonneg`, …); `LinearSolution/Bound.lean`: `KData`; `LinearSolution/Consts.lean`: `op_toReal_le` (`‖K_m‖ ≤ λ*`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Resolvent

/-- `Σ_e |A_e| < ∞`. -/
def L1 (A : Field ℤ ℝ) : Prop := Summable fun e => |A e|

theorem L1.add {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) : L1 (A + B) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => abs_add_le (A e) (B e)) (Summable.add hA hB)

theorem L1.smul {A : Field ℤ ℝ} (hA : L1 A) (c : ℝ) : L1 (c • A) :=
  (hA.mul_left |c|).congr fun e => by simp [abs_mul]

theorem L1.neg {A : Field ℤ ℝ} (hA : L1 A) : L1 (-A) := hA.congr fun e => by simp

theorem L1.sub {A B : Field ℤ ℝ} (hA : L1 A) (hB : L1 B) : L1 (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem L1.sum {ι : Type} (s : Finset ι) (f : ι → Field ℤ ℝ) (hf : ∀ i ∈ s, L1 (f i)) :
    L1 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (summable_zero).congr fun e => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem L1.memℓ2 {A : Field ℤ ℝ} (hA : L1 A) : Memℓ2 A := YMFlow.Lib.Series.memℓ2_of_summable hA

/-- Bounded absolute row and column sums, translation invariance. -/
structure KGood (K : Kern) (S : ℝ) : Prop where
  row : YMFlow.Lib.Misc.RowB K S
  col : YMFlow.Lib.Series.ColB K S
  ti : K.TransInv

theorem kgood_of_inClass {K : Kern} {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (h : InClass c ν K) :
    KGood K c⁻¹ where
  row := YMFlow.Lib.Misc.rowB_of_wnorm hν.le (inv_nonneg.2 hc.le) h.wnorm_le
  col := YMFlow.Lib.Misc.colB_of_wnorm hν.le (inv_nonneg.2 hc.le) h.wnorm_le
  ti := h.transInv

variable {K : Kern} {S : ℝ}

theorem KGood.act_L1 (hK : KGood K S) {A : Field ℤ ℝ} (hA : L1 A) : L1 (K.act A) :=
  (hK.col.act_norm A hA).1

theorem KGood.row_summable (hK : KGood K S) {A : Field ℤ ℝ} (hA : L1 A) (e : Link ℤ) :
    Summable fun f => K e f * A f :=
  (hK.col.act_summable A hA e).of_abs

theorem KGood.iterate_L1 (hK : KGood K S) {A : Field ℤ ℝ} (hA : L1 A) (n : ℕ) :
    L1 ((K.act (M := ℝ))^[n] A) := by
  induction n with
  | zero => exact hA
  | succ n ih => rw [Function.iterate_succ_apply']; exact hK.act_L1 ih

theorem KGood.ff_act (hK : KGood K S) {A : Field ℤ ℝ} (hA : L1 A) (k : Dir → ℝ) :
    fourierField (K.act A) k = K.symbolK k *ᵥ fourierField A k :=
  YMFlow.Lib.Series.l1_conv A hA K hK.ti (fun e => (hK.row e).1) k

theorem KGood.ff_iterate (hK : KGood K S) {A : Field ℤ ℝ} (hA : L1 A) (k : Dir → ℝ) (n : ℕ) :
    fourierField ((K.act (M := ℝ))^[n] A) k = (K.symbolK k ^ n) *ᵥ fourierField A k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hK.ff_act (hK.iterate_L1 hA n), ih, mulVec_mulVec, ← pow_succ']

theorem continuous_ff {A : Field ℤ ℝ} (hA : L1 A) (i : Dir) : Continuous fun k => fourierField A k i :=
  YMFlow.Lib.Haar.continuous_fourierField A hA i

theorem integrableOn_of_continuous {E : Type} [NormedAddCommGroup E] {f : (Dir → ℝ) → E}
    (hf : Continuous f) : IntegrableOn f kbox :=
  hf.continuousOn.integrableOn_compact YMFlow.Lib.Misc.isCompact_kbox

end

section

open Matrix YMFlow.Lib.Resolvent

theorem ff_curlTest_eq (p : Plaq ℤ) (k : Dir → ℝ) :
    fourierField (curlTest p) k = star (ewave k p.1) •
      (Pi.single p.2.1.1 (-star (hvec k p.2.1.2)) + Pi.single p.2.1.2 (star (hvec k p.2.1.1))) := by
  have hab : p.2.1.1 ≠ p.2.1.2 := p.2.2.ne
  rw [YMFlow.Lib.Torus.fourierField_curlTest]
  funext i
  simp only [Finset.sum_apply, Fin.sum_univ_four, Plaq.links, plaqSign, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, YMFlow.Lib.Misc.hvec_eq, ewave_add, star_mul', star_sub, star_one]
  by_cases ha : i = p.2.1.1
  · subst ha
    simp [hab, ewave_add]; ring
  · by_cases hb : i = p.2.1.2
    · subst hb
      simp [Ne.symm hab, ewave_add]; ring
    · simp [ha, hb]

theorem dot_ff_curlTest (p : Plaq ℤ) (k : Dir → ℝ) : star (hvec k) ⬝ᵥ fourierField (curlTest p) k = 0 := by
  rw [ff_curlTest_eq, dotProduct_smul, dotProduct_add, dotProduct_single, dotProduct_single]
  simp only [Pi.star_apply, smul_eq_mul]
  ring

theorem vsq_ff_curlTest_le (p : Plaq ℤ) (k : Dir → ℝ) : vsq (fourierField (curlTest p) k) ≤ hsq k := by
  have hab : p.2.1.1 ≠ p.2.1.2 := p.2.2.ne
  have hpt : ∀ i, ‖fourierField (curlTest p) k i‖ ^ 2 =
      (if i = p.2.1.1 then Complex.normSq (hvec k p.2.1.2) else 0) +
        (if i = p.2.1.2 then Complex.normSq (hvec k p.2.1.1) else 0) := by
    intro i
    rw [ff_curlTest_eq]
    by_cases ha : i = p.2.1.1
    · subst ha
      simp [hab, norm_ewave, Complex.sq_norm]
    · by_cases hb : i = p.2.1.2
      · subst hb
        simp [Ne.symm hab, norm_ewave, Complex.sq_norm]
      · simp [ha, hb]
  unfold vsq
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold hsq
  rw [← Finset.sum_pair (f := fun i => Complex.normSq (hvec k i)) (Ne.symm hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => Complex.normSq_nonneg _

theorem L1_curlTest (p : Plaq ℤ) : L1 (curlTest p) :=
  summable_of_ne_finset_zero fun e he => by rw [YMFlow.Lib.Torus.curlTest_support p e he, abs_zero]

end

section

open MeasureTheory Matrix Filter Topology YMFlow.Lib.Resolvent

variable {K : Kern} {S : ℝ}

theorem act_smul_real (t : ℝ) (A : Field ℤ ℝ) : K.act (t • A) = t • K.act A := by
  funext e
  simp only [Kern.act, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun f => by ring

theorem l2sq_smul (t : ℝ) (A : Field ℤ ℝ) : l2sq (t • A) = t ^ 2 * l2sq A := by
  unfold l2sq
  rw [← tsum_mul_left]
  exact tsum_congr fun e => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `‖K A‖² ≤ ‖K‖²‖A‖²` for an ℓ¹ field `A`. -/
theorem l2sq_act_le (hK : KGood K S) (hop : K.opNormL2 ≠ ⊤) {A : Field ℤ ℝ} (hA : L1 A) :
    l2sq (K.act A) ≤ K.opNormL2.toReal ^ 2 * l2sq A := by
  set Q := l2sq A
  have hQ0 : 0 ≤ Q := tsum_nonneg fun _ => sq_nonneg _
  rcases hQ0.eq_or_lt with hQ | hQ
  · have hA0 : A = 0 := by
      funext e
      have h := hA.memℓ2.le_tsum e (fun j _ => sq_nonneg (A j))
      have h' : A e ^ 2 ≤ 0 := h.trans (le_of_eq hQ.symm)
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h' (sq_nonneg _))
    have : K.act A = 0 := by funext e; simp [Kern.act, hA0]
    rw [this, ← hQ]
    simp [l2sq]
  set t := (Real.sqrt Q)⁻¹
  have ht2 : t ^ 2 * Q = 1 := by
    rw [inv_pow, Real.sq_sqrt hQ0, inv_mul_cancel₀ hQ.ne']
  have hA' : L1 (t • A) := hA.smul t
  have hm : Memℓ2 (t • A) ∧ l2sq (t • A) ≤ 1 := ⟨hA'.memℓ2, by rw [l2sq_smul, ht2]⟩
  have hcond : (∀ e, Summable fun f => K e f * (t • A) f) ∧ Memℓ2 (K.act (t • A)) :=
    ⟨hK.row_summable hA', (hK.act_L1 hA').memℓ2⟩
  have hle : ENNReal.ofReal (Real.sqrt (l2sq (K.act (t • A)))) ≤ K.opNormL2 := by
    unfold Kern.opNormL2
    refine le_iSup₂_of_le (t • A) hm ?_
    rw [if_pos hcond]
  have h1 : Real.sqrt (l2sq (K.act (t • A))) ≤ K.opNormL2.toReal := (ENNReal.ofReal_le_iff_le_toReal hop).1 hle
  have h2 : l2sq (K.act (t • A)) ≤ K.opNormL2.toReal ^ 2 := by
    have h0 : 0 ≤ l2sq (K.act (t • A)) := tsum_nonneg fun _ => sq_nonneg _
    calc l2sq (K.act (t • A)) = Real.sqrt (l2sq (K.act (t • A))) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [act_smul_real, l2sq_smul] at h2
  have h3 : t ^ 2 * l2sq (K.act A) ≤ t ^ 2 * (K.opNormL2.toReal ^ 2 * Q) := by
    calc t ^ 2 * l2sq (K.act A) ≤ K.opNormL2.toReal ^ 2 := h2
      _ = t ^ 2 * (K.opNormL2.toReal ^ 2 * Q) := by rw [mul_left_comm, ht2, mul_one]
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem l2sq_iterate_le (hK : KGood K S) (hop : K.opNormL2 ≠ ⊤) {A : Field ℤ ℝ} (hA : L1 A) (n : ℕ) :
    l2sq ((K.act (M := ℝ))^[n] A) ≤ K.opNormL2.toReal ^ (2 * n) * l2sq A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (l2sq_act_le hK hop (hK.iterate_L1 hA n)).trans ?_
    calc K.opNormL2.toReal ^ 2 * l2sq ((K.act (M := ℝ))^[n] A)
        ≤ K.opNormL2.toReal ^ 2 * (K.opNormL2.toReal ^ (2 * n) * l2sq A) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

theorem L1_unitField (e : Link ℤ) : L1 (unitField e) := by
  unfold L1
  refine summable_of_ne_finset_zero (s := {e}) fun f hf => ?_
  rw [Finset.mem_singleton] at hf
  simp [unitField, hf]

theorem l2sq_unitField (e : Link ℤ) : l2sq (unitField e) = 1 := by
  unfold l2sq
  rw [tsum_eq_single e fun f hf => by simp [unitField, hf]]
  simp [unitField]

/-- `Φₙ(k) = Σ_i |K̂(k)ⁿ e_i|²`. -/
def phiN (K : Kern) (n : ℕ) (k : Dir → ℝ) : ℝ := ∑ i, vsq ((K.symbolK k ^ n) *ᵥ Pi.single i 1)

theorem phiN_eq (hK : KGood K S) (n : ℕ) (k : Dir → ℝ) :
    phiN K n k = ∑ i, ∑ j, ‖fourierField ((K.act (M := ℝ))^[n] (unitField ((0 : Pt ℤ), i))) k j‖ ^ 2 := by
  unfold phiN vsq
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : fourierField (unitField ((0 : Pt ℤ), i)) k = Pi.single i 1 := by
    funext j
    rw [fourierField_eq_sum _ {0} (fun x j hx => by simp [unitField, Finset.mem_singleton.not.1 hx]),
      Finset.sum_singleton]
    by_cases hj : j = i
    · subst hj; simp [unitField, ewave, kdot]
    · simp [unitField, hj]
  rw [hK.ff_iterate (L1_unitField _), hu]

theorem phiN_cont (hK : KGood K S) (n : ℕ) : Continuous (phiN K n) := by
  have : phiN K n = fun k => ∑ i, ∑ j,
      ‖fourierField ((K.act (M := ℝ))^[n] (unitField ((0 : Pt ℤ), i))) k j‖ ^ 2 := funext (phiN_eq hK n)
  rw [this]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_ff (hK.iterate_L1 (L1_unitField _) n) j).norm).pow 2

theorem integral_phiN_le (hK : KGood K S) (hop : K.opNormL2 ≠ ⊤) (n : ℕ) :
    ∫ k in kbox, phiN K n k ≤ 4 * (2 * Real.pi) ^ 4 * K.opNormL2.toReal ^ (2 * n) := by
  have hpi : 0 < (2 * Real.pi) ^ 4 := by positivity
  simp_rw [phiN_eq hK n]
  have hcont : ∀ i : Dir, Continuous fun k => ∑ j,
      ‖fourierField ((K.act (M := ℝ))^[n] (unitField ((0 : Pt ℤ), i))) k j‖ ^ 2 := fun i =>
    continuous_finsetSum _ fun j _ => ((continuous_ff (hK.iterate_L1 (L1_unitField _) n) j).norm).pow 2
  rw [integral_finsetSum _ fun i _ => integrableOn_of_continuous (hcont i)]
  have h4 : (4 : ℝ) = ∑ _i : Dir, 1 := by simp
  rw [h4, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hP := YMFlow.Lib.Misc.l1_plancherel _ (hK.iterate_L1 (L1_unitField ((0 : Pt ℤ), i)) n)
  have hl := l2sq_iterate_le hK hop (L1_unitField ((0 : Pt ℤ), i)) n
  rw [l2sq_unitField, mul_one] at hl
  have : l2sq ((K.act (M := ℝ))^[n] (unitField ((0 : Pt ℤ), i))) =
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, ∑ j,
        ‖fourierField ((K.act (M := ℝ))^[n] (unitField ((0 : Pt ℤ), i))) k j‖ ^ 2 := hP
  rw [this] at hl
  rw [one_mul]
  have := mul_le_mul_of_nonneg_left hl hpi.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at this

/-- The set where `K̂(k)` has an eigenvalue `≥ L + δ`. -/
def badSet (K : Kern) (L δ : ℝ) : Set (Dir → ℝ) :=
  {k | ∃ v : Dir → ℂ, v ≠ 0 ∧ ∃ μ : ℝ, L + δ ≤ μ ∧ K.symbolK k *ᵥ v = (μ : ℂ) • v}

theorem badSet_null (hK : KGood K S) (hop : K.opNormL2 ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    (volume.restrict kbox) (badSet K K.opNormL2.toReal δ) = 0 := by
  set L := K.opNormL2.toReal
  set μk := volume.restrict kbox
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLd : 0 < L + δ := by linarith
  have hfin : μk Set.univ ≠ ⊤ := by
    simp only [μk, Measure.restrict_apply_univ]
    exact YMFlow.Lib.Misc.isCompact_kbox.measure_lt_top.ne
  have hbound : ∀ n : ℕ, μk.real (badSet K L δ) ≤ 4 * (2 * Real.pi) ^ 4 * ((L / (L + δ)) ^ 2) ^ n := by
    intro n
    have hsub : badSet K L δ ⊆ {k | (L + δ) ^ (2 * n) ≤ phiN K n k} := by
      rintro k ⟨v, hv0, μ, hμ, hv⟩
      exact (pow_le_pow_left₀ hLd.le hμ _).trans (eig_pow_le hv0 hv n)
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := μk)
      (Eventually.of_forall fun k => Finset.sum_nonneg fun i _ => vsq_nonneg _)
      (integrableOn_of_continuous (phiN_cont hK n)) ((L + δ) ^ (2 * n))
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub (ne_top_of_le_ne_top hfin
      (measure_mono (Set.subset_univ _)))) (by positivity)).trans (hM.trans (integral_phiN_le hK hop n))
    have hp : 0 < (L + δ) ^ (2 * n) := by positivity
    rw [show ((L / (L + δ)) ^ 2) ^ n = L ^ (2 * n) / (L + δ) ^ (2 * n) by rw [← pow_mul, div_pow]]
    rw [mul_div_assoc', le_div_iff₀ hp, mul_comm]
    exact h1
  have hr : (L / (L + δ)) ^ 2 < 1 := by
    have h0 : 0 ≤ L / (L + δ) := div_nonneg hL hLd.le
    have h1 : L / (L + δ) < 1 := (div_lt_one hLd).2 (by linarith)
    nlinarith
  have hlim : Tendsto (fun n : ℕ => 4 * (2 * Real.pi) ^ 4 * ((L / (L + δ)) ^ 2) ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
    simpa using this.const_mul (4 * (2 * Real.pi) ^ 4)
  have hz : μk.real (badSet K L δ) ≤ 0 := ge_of_tendsto' hlim hbound
  have hz' : μk.real (badSet K L δ) = 0 := le_antisymm hz measureReal_nonneg
  exact (measureReal_eq_zero_iff (ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ _)))).1 hz'

/-- For almost every `k ∈ kbox`, every eigenvalue of `K̂(k)` is at most `‖K‖`. -/
theorem ae_eig_le (hK : KGood K S) (hop : K.opNormL2 ≠ ⊤) :
    ∀ᵐ k ∂(volume.restrict kbox), ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ,
      K.symbolK k *ᵥ v = (μ : ℂ) • v → μ ≤ K.opNormL2.toReal := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ m : ℕ, badSet K K.opNormL2.toReal (1 / ((m : ℝ) + 1))) ?_
    (measure_iUnion_null fun m => badSet_null hK hop (by positivity))
  intro k hk
  simp only [Set.mem_setOf_eq, not_forall, not_le, exists_prop] at hk
  obtain ⟨v, hv0, μ, hv, hμ⟩ := hk
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hμ)
  exact Set.mem_iUnion.2 ⟨m, v, hv0, μ, by linarith, hv⟩

end

section

open Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc YMFlow.Lib.Resolvent
open scoped ComplexOrder MatrixOrder

/-- The clauses of l.km at one momentum `k` (`M = K̂(k)`, `C = C_K(k)`, `G = Ĝ(k)`). -/
structure PtHyp (k : Dir → ℝ) (M C G : Matrix Dir Dir ℂ) (c CK : ℝ) : Prop where
  hk : hvec k ≠ 0
  c_pos : 0 < c
  herm : M.IsHermitian
  CM : C * M = piK k
  MC : M * C = piK k
  Cdef : C = piK k * G * piK k
  Glow : (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G
  Gdev : mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ CK
  Mlow : (c : ℂ) • symbolK0 k ≤ M
  Mup : M ≤ (CK : ℂ) • symbolK0 k
  Mnorm : mnorm M ≤ CK

namespace PtHyp

variable {k : Dir → ℝ} {M C G : Matrix Dir Dir ℂ} {c CK : ℝ}

theorem hsq_pos (H : PtHyp k M C G c CK) : 0 < hsq k := hsq_pos_of_ne H.hk

theorem qf_low (H : PtHyp k M C G c CK) (w : Dir → ℂ) :
    c * (hsq k * nsq (piK k *ᵥ w)) ≤ qf M w := by
  have := qf_le_of_le H.Mlow w
  rwa [qf_smul, qf_K0 H.hk] at this

theorem psd (H : PtHyp k M C G c CK) : M.PosSemidef :=
  psd_of_qf H.herm fun w => le_trans (by
    have := H.hsq_pos; have := nsq_nonneg (piK k *ᵥ w); have := H.c_pos; positivity) (H.qf_low w)

theorem M_h (H : PtHyp k M C G c CK) : M *ᵥ hvec k = 0 := by
  refine (H.psd.dotProduct_mulVec_zero_iff _).1 ?_
  have hup := qf_le_of_le H.Mup (hvec k)
  have hpi : piK k *ᵥ hvec k = 0 := piOf_mulVec_self _
  rw [qf_smul, qf_K0 H.hk, hpi] at hup
  have hnn := Complex.nonneg_iff.1 (H.psd.dotProduct_mulVec_nonneg (hvec k))
  have hlow := H.qf_low (hvec k)
  rw [hpi] at hlow
  simp only [nsq, star_zero, dotProduct_zero, Complex.zero_re, mul_zero] at hup hlow
  apply Complex.ext
  · simp only [Complex.zero_re]; unfold qf at hup hlow; linarith
  · simpa using hnn.2.symm

theorem piM (H : PtHyp k M C G c CK) : piK k * M = M := pi_mul_Y H.herm H.M_h

theorem low (H : PtHyp k M C G c CK) (w : Dir → ℂ) (hw : star (hvec k) ⬝ᵥ w = 0) :
    c * hsq k * vsq w ≤ (star w ⬝ᵥ (M *ᵥ w)).re := by
  have := H.qf_low w
  have hp : piK k *ᵥ w = w := pi_mulVec_perp hw
  rw [hp, nsq, re_star_dot_self] at this
  unfold qf at this; linarith

theorem pi_herm (_H : PtHyp k M C G c CK) : (piK k)ᴴ = piK k := piOf_herm _

theorem C_nonneg (H : PtHyp k M C G c CK) (w : Dir → ℂ) : 0 ≤ qf C w := by
  have e : (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) =
      ((c * (hsq k)⁻¹ : ℝ) : ℂ) • (1 : Matrix Dir Dir ℂ) := by
    rw [smul_smul]; push_cast; rfl
  have h1 := qf_le_of_le H.Glow (piK k *ᵥ w)
  rw [e, qf_smul, qf_one, qf_congr, H.pi_herm, ← H.Cdef] at h1
  have := H.hsq_pos; have := nsq_nonneg (piK k *ᵥ w); have := H.c_pos
  exact le_trans (by positivity) h1

end PtHyp

end

section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

/-- The clauses of l.km used for one kernel `K`. -/
structure KData (K : Kern) (c CK S : ℝ) : Prop where
  c_pos : 0 < c
  CK_nonneg : 0 ≤ CK
  good : KGood K S
  op : K.opNormL2 ≠ ⊤
  pt : ∀ k ∈ kbox, k ≠ 0 → ∃ G, PtHyp k (K.symbolK k) (K.transInv k) G c CK
  integ : ∀ i i' : Dir, IntegrableOn (fun k => K.transInv k i i') kbox

end

section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

theorem op_toReal_le (p : BlockParams) (hlam : lamStarE p ≠ ⊤) (m : ℕ) :
    (Kseq p m).opNormL2 ≠ ⊤ ∧ (Kseq p m).opNormL2.toReal ≤ (lamStarE p).toReal := by
  have h : (Kseq p m).opNormL2 ≤ lamStarE p :=
    (le_iSup (fun m => (Kseq p m).opNormL2) m).trans (le_mul_of_one_le_left zero_le one_le_two)
  exact ⟨ne_top_of_le_ne_top hlam h, ENNReal.toReal_mono hlam h⟩

end

end YMFlow.Lib.Torus
