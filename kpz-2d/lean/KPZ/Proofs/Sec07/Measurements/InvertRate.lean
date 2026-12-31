module

public import KPZ.Proofs.Sec07.Measurements.Series
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Uniform inversion of the directional rate near one, as in Step 2 of the proof of Proposition
7.5. -/

open Filter Asymptotics Set
open scoped Topology

namespace KPZ.Measurements

public theorem continuousOn_of_slopes {D : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hs : ∀ n m, 0 ≤ n → n ≤ m → m ≤ 2 →
      a * (m-n) ≤ D m - D n ∧ D m - D n ≤ b * (m-n)) :
    ContinuousOn D (Icc (0 : ℝ) 2) := by
  apply (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal b) ?_).continuousOn
  intro x hx y hy
  have hb : 0 ≤ b := by
    obtain ⟨hl, hh⟩ := hs 0 1 le_rfl zero_le_one (by norm_num)
    linarith only [ha, hl, hh]
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hb]
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (D x), abs_sub_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  obtain ⟨hl, hh⟩ := hs y x hy.1 hxy hx.2
  have hd : 0 ≤ x - y := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hd, abs_of_nonneg ((mul_nonneg ha hd).trans hl)]
  exact hh

private theorem root_near_one {D : ℝ → ℝ} {b z : ℝ} (hb : 0 < b)
    (hm : StrictMonoOn D (Ici 0)) (hc : ContinuousOn D (Icc (0 : ℝ) 2))
    (hs : ∀ n m, 0 ≤ n → n ≤ m → m ≤ 2 → b * (m-n) ≤ D m - D n)
    (hz : |z| < b / 2) :
    ∃ n ∈ Icc (1/2 : ℝ) 2, D n = D 1 + z ∧ |n-1| ≤ b⁻¹ * |z| ∧
      ∀ m : ℝ, 0 < m → D m = D 1 + z → m = n := by
  have hlo := hs (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
  have hhi := hs 1 2 (by norm_num) (by norm_num) le_rfl
  have htarget : D 1 + z ∈ Icc (D (1/2)) (D 2) := by
    obtain ⟨hzl, hzh⟩ := abs_lt.mp hz
    exact ⟨by linarith only [hlo, hzl], by linarith only [hhi, hzh, hb]⟩
  obtain ⟨n, hn, he⟩ := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 2)
    (hc.mono (Icc_subset_Icc_left (by norm_num))) htarget
  have hn₀ : 0 < n := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hn.1
  refine ⟨n, hn, he, ?_, fun m hm₀ hm' =>
    hm.injOn hm₀.le hn₀.le (hm'.trans he.symm)⟩
  have hab : b * |n-1| ≤ |z| := by
    rcases le_total n 1 with h | h
    · have h' := hs n 1 hn₀.le h (by norm_num)
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [h', he, neg_le_abs z]
    · have h' := hs 1 n zero_le_one h hn.2
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [h', he, le_abs_self z]
  rw [← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
  exact hab

variable {ι : Type*} {F : Filter ι} {u δ : ι → ℝ}

public theorem rate_expansion {D : ι → ℝ → ℝ} {z : ι → ℝ}
    (hu : ∀ᶠ i in F, |u i| ≤ 1) (hut : Tendsto u F (𝓝 0)) (Z : Quadratic F u δ z)
    (hz₀ : Z.a₀.value =ᶠ[F] fun _ => 0)
    (A B : Coefficient F δ) {b : ℝ} (hb : 0 < b) (hA : ∀ᶠ i in F, b ≤ A.value i)
    (hAl : 0 < A.limit)
    (hm : ∀ᶠ i in F, StrictMonoOn (D i) (Ici 0))
    (hc : ∀ᶠ i in F, ContinuousOn (D i) (Icc (0 : ℝ) 2))
    (hs : ∀ᶠ i in F, ∀ n m, 0 ≤ n → n ≤ m → m ≤ 2 → b * (m-n) ≤ D i m - D i n)
    (hT : ∃ K : ℝ, ∀ᶠ i in F, ∀ n ∈ Icc (0 : ℝ) 2,
      |D i n - D i 1 - (A.value i * (n-1) + B.value i * (n-1)^2)| ≤ K * |n-1|^3) :
    ∃ n : ι → ℝ, ∃ N : Quadratic F u δ n, N.a₀.value = (fun _ => 1) ∧ N.a₀.limit = 1 ∧
      ∀ᶠ i in F, 0 < n i ∧ D i (n i) = D i 1 + z i ∧
        ∀ m, 0 < m → D i m = D i 1 + z i → m = n i := by
  classical
  have hz : z =O[F] u := (Z.deviation hu).congr'
    (hz₀.mono fun i h => by dsimp only; rw [h, sub_zero]) EventuallyEq.rfl
  have hb₀ : ‖(0 : ℝ)‖ < b / 2 := by rw [norm_zero]; positivity
  have hsmall : ∀ᶠ i in F, |z i| < b / 2 := by
    simpa only [Real.norm_eq_abs] using ((hz.trans_tendsto hut).norm.eventually (gt_mem_nhds hb₀))
  have hroot : ∀ᶠ i in F, ∃ n ∈ Icc (1/2 : ℝ) 2,
      D i n = D i 1 + z i ∧ |n-1| ≤ b⁻¹ * |z i| ∧
      ∀ m : ℝ, 0 < m → D i m = D i 1 + z i → m = n := by
    filter_upwards [hm, hc, hs, hsmall] with i hm hc hs hz
    exact root_near_one hb hm hc hs hz
  let Good (i : ι) (n : ℝ) : Prop :=
    n ∈ Icc (1/2 : ℝ) 2 ∧ D i n = D i 1 + z i ∧ |n-1| ≤ b⁻¹ * |z i| ∧
      ∀ m : ℝ, 0 < m → D i m = D i 1 + z i → m = n
  let n (i : ι) : ℝ := if h : ∃ n, Good i n then h.choose else 1
  have hn : ∀ᶠ i in F, Good i (n i) := by
    filter_upwards [hroot] with i hi
    have hex : ∃ n, Good i n := hi
    simp only [n, dite_eq_left hex]
    exact hex.choose_spec
  let x (i : ι) := n i - 1
  have hxz : x =O[F] z := IsBigO.of_bound b⁻¹ (by
    filter_upwards [hn] with i hi
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hi.2.2.1)
  have hx := hxz.trans hz
  obtain ⟨K, hK⟩ := hT
  have he : (fun i => z i - (A.value i * x i + B.value i * (x i)^2)) =O[F] (fun i => (x i)^3) := by
    apply IsBigO.of_bound K
    filter_upwards [hK, hn] with i hi hn
    have hh := hi (n i) ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans hn.1.1, hn.1.2⟩
    rw [hn.2.1] at hh
    simpa only [x, Real.norm_eq_abs, abs_pow, add_sub_cancel_left] using hh
  have hinv := Quadratic.inverse_error hu hx hz B.bounded hb hA (he.trans (hx.pow 3))
  let Ai := A.inv hb hA hAl
  let W := (Z.replaceConstant (.const 0) hz₀).mul (Quadratic.constant Ai) hu
  let W₂ := W.mul W hu
  let T := W.sub ((Quadratic.constant (B.mul Ai)).mul W₂ hu)
  have hInv : (fun i => x i - (z i * Ai.value i -
      (B.mul Ai).value i * (z i * Ai.value i * (z i * Ai.value i)))) =O[F] (fun i => (u i)^3) :=
    hinv.congr_left (fun _ => by rw [pow_two]; rfl)
  let N := ((Quadratic.constant (.const 1)).add (T.transfer (g := x) hInv)).replaceConstant (.const 1)
    (Eventually.of_forall fun _ => by
      change 1 + (0 * _ + -( _ * ((0 * _) * (0 * _)))) = (1 : ℝ)
      ring)
  refine ⟨n, N.transfer (g := n) ((isBigO_zero _ _).congr_left (fun i => by
    change 0 = n i - (1 + (n i - 1))
    ring)), rfl, rfl, ?_⟩
  filter_upwards [hn] with i hi
  exact ⟨(by norm_num : (0 : ℝ) < 1/2).trans_le hi.1.1, hi.2.1, hi.2.2.2⟩

end KPZ.Measurements
