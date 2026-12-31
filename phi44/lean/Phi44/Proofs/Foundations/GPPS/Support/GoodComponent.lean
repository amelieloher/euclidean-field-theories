module

public import Phi44.Proofs.Foundations.GPPS.Support.ComponentGlue
public import Phi44.Proofs.Foundations.GPPS.Support.CompactComparison
import Phi44.Proofs.Foundations.GPPS.Support.ClusterSize
import Phi44.Proofs.Foundations.GPPS.Support.Connection
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.Scale
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A good first component in the prescribed-pairing induction

Under the law with two marks in the first current and none in the second,
the first mark's component contains the other mark, has at most order
square-root size, and misses any fixed number of other specified vertices
with probability bounded below. This is the event at GPPS lines 3261–3270.
-/

open Filter
open scoped ENNReal NNReal Topology symmDiff

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

theorem doubleEventMass_eq_tested {g lam : ℝ} {N : ℕ} (S T : Finset (Fin N))
    (E : CurrentPair (Fin N) → Prop) :
    (by classical exact doubleEventMass g lam N S T E =
      ∑' q, pairWeight S T (blockCoupling g lam N) q * (if E q then 1 else 0)) := by
  classical
  unfold doubleEventMass
  apply tsum_congr
  intro q
  by_cases h : E q <;> simp [h, pairWeight]

private theorem event_connected_eq {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) (x y : Fin N) :
    doubleEventMass g lam N S ∅ (fun q => IsingConnected Finset.univ (q.1 + q.2) x y) =
      connectionWeight g lam N S x y := by
  classical
  rw [doubleEventMass, ENNReal.tsum_prod']
  unfold connectionWeight
  congr with n

private theorem connectionMean_eq {g lam : ℝ} {N : ℕ} (S : Finset (Fin N)) (x : Fin N) :
    (∑' q : CurrentPair (Fin N), ((component (q.1 + q.2) x).card : ℝ≥0∞) *
      pairWeight S ∅ (blockCoupling g lam N) q) = ∑ z : Fin N, connectionWeight g lam N S x z := by
  classical
  simp_rw [← event_connected_eq S x]
  let w := pairWeight S ∅ (blockCoupling g lam N)
  let a (q : CurrentPair (Fin N)) (y : Fin N) :=
    if IsingConnected Finset.univ (q.1 + q.2) x y then w q else 0
  have ha (q : CurrentPair (Fin N)) : ((component (q.1 + q.2) x).card : ℝ≥0∞) * w q =
      ∑ y : Fin N, a q y := by
    unfold a
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, component]
  have hsum (A : Finset (Fin N)) : (∑' q, ∑ y ∈ A, a q y) = ∑ y ∈ A, ∑' q, a q y := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert y A hy ih => simp only [Finset.sum_insert hy, ENNReal.tsum_add, ih]
  change (∑' q : CurrentPair (Fin N), ((component (q.1 + q.2) x).card : ℝ≥0∞) * w q) = _
  simp_rw [ha, hsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold doubleEventMass
  congr with q

theorem twoMark_good_component (hSwitch : GPPSIsingSwitching.Stmt)
    (hMom : GPPSBlockMoments.Stmt) {g lam : ℝ} (hg : 0 < g) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (x y : Fin N), x ≠ y →
      ∀ R : Finset (Fin N), R.card ≤ r → x ∉ R → y ∉ R →
        (2 : ℝ≥0∞)⁻¹ * (blockMass g lam N {x, y} * blockMass g lam N ∅) ≤
          doubleEventMass g lam N {x, y} ∅ (fun q =>
            let A := component (q.1 + q.2) x
            y ∈ A ∧ (A.card : ℝ) ≤ C * Real.sqrt N ∧ Disjoint A R) := by
  classical
  obtain ⟨B, hB, hsize⟩ :=
    sum_connectionWeight_normalized_le (lam := lam) hSwitch hMom hg 2
  let L := singleMoment g lam 2 / ((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2
  have hratio : Tendsto (fun N : ℕ =>
      (blockMass g lam N (blockMarks N 0 2) / blockMass g lam N ∅).toReal) atTop (𝓝 0) := by
    have hh := (twoMarkRatio (lam := lam) hMom hg).mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hh' : Tendsto (fun N : ℕ => Real.sqrt N *
      (blockMass g lam N (blockMarks N 0 2) / blockMass g lam N ∅).toReal *
        (Real.sqrt N)⁻¹) atTop (𝓝 0) := by simpa only [mul_zero, Function.comp_apply] using hh
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [mul_comm (Real.sqrt N), mul_assoc, mul_inv_cancel₀ _ , mul_one]
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  let d := (4 * ((r : ℝ) + 1))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨a, _, ha, _, hscaled⟩ := scaledMass_bounds (lam := lam) hMom hg (k := 2) ⟨1, rfl⟩
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hsize, (hMom g hg lam 2).2.2.1, hscaled, eventually_gt_atTop 0,
    hratio.eventually (Iio_mem_nhds hd)] with N hsize hmass haN hN hlim x y hxy R hR hx hy
  let P : Finset (Fin N) := {x, y}
  let Z := blockMass g lam N P * blockMass g lam N ∅
  let w := pairWeight P ∅ (blockCoupling g lam N)
  let A (q : CurrentPair (Fin N)) := component (q.1 + q.2) x
  let H := 4 * B * Real.sqrt N
  let b := (4 : ℝ≥0∞)⁻¹ * Z
  let G (q : CurrentPair (Fin N)) := y ∈ A q ∧ (A q).card ≤ H ∧ Disjoint (A q) R
  let good (q : CurrentPair (Fin N)) := if G q then w q else 0
  let large (q : CurrentPair (Fin N)) := if H < (A q).card then w q else 0
  let hit (q : CurrentPair (Fin N)) := if ∃ z ∈ R, z ∈ A q then w q else 0
  have hP : P.card = 2 := Finset.card_pair hxy
  have hPM : blockMass g lam N P = blockMass g lam N (blockMarks N 0 2) := by
    rw [blockMass_eq_marks_card P, hP]
  have hZ : Z ≠ ⊤ := by
    unfold Z
    rw [hPM]
    exact ENNReal.mul_ne_top hmass.2.2.2.2.ne hmass.2.2.2.1.ne
  have hZpos : 0 < Z := by
    have hw : 0 < blockMass g lam N (blockMarks N 0 2) := by
      by_contra hp
      have hh := haN.1
      rw [le_zero_iff.mp (le_of_not_gt hp), ENNReal.zero_div, ENNReal.toReal_zero, mul_zero] at hh
      exact ha.not_ge hh
    unfold Z
    rw [hPM]
    exact ENNReal.mul_pos hw.ne' hmass.2.2.1.ne'
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hAll : (∑' q : CurrentPair (Fin N), if y ∈ A q then w q else 0) = Z := by
    calc
      _ = connectionWeight g lam N P x y := by
        rw [← event_connected_eq]
        unfold doubleEventMass
        refine tsum_congr fun q => ?_
        by_cases hq : y ∈ A q
        · simp only [hq, ite_true, mem_component.mp hq, w, pairWeight]
        · have hn : ¬ IsingConnected Finset.univ (q.1 + q.2) x y :=
            fun hc => hq (mem_component.mpr hc)
          simp only [hq, hn, ite_false]
      _ = Z := by
        have he : connectionWeight g lam N P x y =
            blockMass g lam N ∅ * blockMass g lam N P := by
          let : DecidableEq (Fin N) := Classical.decEq _
          have hpair : ({x, y} : Finset (Fin N)) = P := by ext z; simp [P]
          have hp := connectionWeight_eq (g := g) (lam := lam) hSwitch P hxy
          change connectionWeight g lam N P x y =
            blockMass g lam N (P ∆ {x, y}) * blockMass g lam N {x, y} at hp
          rwa [hpair, symmDiff_self] at hp
        rw [he]
        exact mul_comm _ _
  have hmean : (∑' q : CurrentPair (Fin N), ((A q).card : ℝ≥0∞) * w q) ≤
      ENNReal.ofReal (B * Real.sqrt N) * Z := by
    rw [connectionMean_eq]
    let q := ∑ z : Fin N, connectionWeight g lam N P x z
    have hQ : q ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (sum_connectionWeight_le hSwitch
        (show x ∈ P from Finset.mem_insert_self _ _))
      rw [hPM]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hmass.2.2.2.2.ne hmass.2.2.2.1.ne),
        ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hmass.2.2.2.2.ne hmass.2.2.2.2.ne)⟩
    have hh := hsize P x hP.le (Finset.mem_insert_self _ _)
    change q ≤ _
    have hz : 0 < Z.toReal := ENNReal.toReal_pos hZpos.ne' hZ
    apply (ENNReal.toReal_le_toReal hQ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    change (q / Z).toReal / Real.sqrt N ≤ B at hh
    rw [ENNReal.toReal_div] at hh
    have hh' := (div_le_iff₀ hsqrt).mp hh
    exact (div_le_iff₀ hz).mp hh'
  have hlarge : (∑' q, large q) ≤ b := by
    have HH : 0 < H := by dsimp [H]; positivity
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr HH).ne' ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal H * (∑' q, large q) ≤ ∑' q, ((A q).card : ℝ≥0∞) * w q := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro q
        by_cases h : H < (A q).card
        · rw [show large q = w q by simp [large, h]]
          exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h.le) _
        · simp [large, h]
      _ ≤ ENNReal.ofReal (B * Real.sqrt N) * Z := hmean
      _ = ENNReal.ofReal H * b := by
        have hH : H = 4 * (B * Real.sqrt N) := by dsimp [H]; ring
        rw [hH, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
          show ENNReal.ofReal 4 = 4 by simp]
        calc
          _ = (4 * (4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal (B * Real.sqrt N) * Z) := by
            rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
          _ = _ := by dsimp only [b]; ac_rfl
  have hhit : (∑' q, hit q) ≤ b := by
    let W := blockMass g lam N (blockMarks N 0 2)
    let w' (z : Fin N) (q : CurrentPair (Fin N)) := if z ∈ A q then w q else 0
    have hh (q : CurrentPair (Fin N)) : hit q ≤ ∑ z ∈ R, w' z q := by
      by_cases h : ∃ z ∈ R, z ∈ A q
      · obtain ⟨z, hz, hzA⟩ := h
        rw [show hit q = w q by exact ite_eq_left ⟨z, hz, hzA⟩,
          ← show w' z q = w q by simp only [w', hzA, ite_true]]
        exact Finset.single_le_sum (f := fun z => w' z q) (fun _ _ => zero_le) hz
      · simp [hit, h]
    have hswap (J : Finset (Fin N)) :
        (∑' q, ∑ z ∈ J, w' z q) = ∑ z ∈ J, ∑' q, w' z q := by
      induction J using Finset.induction_on with
      | empty => simp
      | insert z J hz ih => simp only [Finset.sum_insert hz, ENNReal.tsum_add, ih]
    have hw (z : Fin N) (hz : z ∈ R) :
        (∑' q, w' z q) = blockMass g lam N P * W := by
      have hzP : z ∉ P := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) <;> contradiction
      rw [← connectionWeight_outside hSwitch (Finset.mem_insert_self x {y}) hzP,
        ← event_connected_eq]
      unfold doubleEventMass
      refine tsum_congr fun q => ?_
      by_cases hq : z ∈ A q
      · simp only [w', hq, ite_true, mem_component.mp hq, w, pairWeight]
        congr 2
      · have hn : ¬ IsingConnected Finset.univ (q.1 + q.2) x z :=
            fun hc => hq (mem_component.mpr hc)
        simp only [w', hq, hn, ite_false]
    have hprod : (r : ℝ≥0∞) * (blockMass g lam N P * W) ≤ b := by
      have hfinite : (r : ℝ≥0∞) * (blockMass g lam N P * W) ≠ ⊤ := by
        rw [hPM]
        exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hmass.2.2.2.2.ne hmass.2.2.2.2.ne)
      apply (ENNReal.toReal_le_toReal hfinite (ENNReal.mul_ne_top (by simp) hZ)).mp
      have hz : 0 < (blockMass g lam N ∅).toReal :=
        ENNReal.toReal_pos hmass.2.2.1.ne' hmass.2.2.2.1.ne
      have hlim' : W.toReal / (blockMass g lam N ∅).toReal < d := by
        simpa only [ENNReal.toReal_div] using hlim
      have hW : (r : ℝ) * W.toReal ≤ (4 : ℝ)⁻¹ * (blockMass g lam N ∅).toReal := by
        have hh := (div_lt_iff₀ hz).mp hlim'
        calc
          _ ≤ (r + 1 : ℝ) * (d * (blockMass g lam N ∅).toReal) := by
            exact mul_le_mul (by linarith) hh.le ENNReal.toReal_nonneg (by positivity)
          _ = _ := by
            have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            dsimp [d]
            field_simp
      simp only [Z, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast]
      simpa only [← mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hW (ENNReal.toReal_nonneg (a := blockMass g lam N P))
    calc
      _ ≤ ∑' q, ∑ z ∈ R, w' z q := ENNReal.tsum_le_tsum hh
      _ = (R.card : ℝ≥0∞) * (blockMass g lam N P * W) := by
        rw [hswap, Finset.sum_congr rfl hw]
        simp [nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_left (Nat.cast_le.mpr hR) _).trans hprod
  have hcover : Z ≤ (∑' q, good q) + ((∑' q, large q) + ∑' q, hit q) := by
    rw [← hAll, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases hqy : y ∈ A q
    · rw [ite_eq_left hqy]
      by_cases hqH : H < (A q).card
      · simp [large, hqH, le_add_left (le_add_right (le_refl (w q)))]
      · by_cases hqR : Disjoint (A q) R
        · have hq : G q := ⟨hqy, le_of_not_gt hqH, hqR⟩
          simp [good, hq]
        · have hhit' : ∃ z ∈ R, z ∈ A q := by
            by_contra hn
            exact hqR (Finset.disjoint_left.mpr fun z hzA hzR => hn ⟨z, hzR, hzA⟩)
          simp [hit, hhit', le_add_left (le_add_left (le_refl (w q)))]
    · simp [hqy]
  have hquarter : b + b = (2 : ℝ≥0∞)⁻¹ * Z := by
    dsimp only [b]
    rw [← add_mul]
    have he : (2 : ℝ≥0∞)⁻¹ / 2 = 4⁻¹ := by
      rw [div_eq_mul_inv, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      congr 1
      norm_num
    rw [← he, ENNReal.add_halves]
  have hhalf := (ENNReal.add_halves Z)
  rw [div_eq_mul_inv, mul_comm Z] at hhalf
  have hgood : (2 : ℝ≥0∞)⁻¹ * Z ≤ ∑' q, good q := by
    apply ENNReal.le_of_add_le_add_right (a := (2 : ℝ≥0∞)⁻¹ * Z)
      (ENNReal.mul_ne_top (by simp) hZ)
    rw [hhalf]
    exact hcover.trans (add_le_add_right (hquarter ▸ add_le_add hlarge hhit) _)
  change (2 : ℝ≥0∞)⁻¹ * Z ≤ doubleEventMass g lam N P ∅ G
  apply hgood.trans
  rw [doubleEventMass]
  exact ENNReal.tsum_le_tsum fun q => by by_cases h : G q <;> simp [h, good, w, pairWeight]

end Phi44.Proofs.GPPSSupport
