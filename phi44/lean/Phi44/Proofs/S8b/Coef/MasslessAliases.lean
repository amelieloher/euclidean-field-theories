module

public import Phi44.Statements.S8a.ReferenceZ4
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Phi44.Proofs.S7.Ref.ComplexFactor
import Phi44.Proofs.S8b.Coef.SecondDerivative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noncentral aliases at zero mass

The noncentral aliases in the conditional mean have zero value and zero first
and second momentum derivatives at zero mass (paper lines 2154–2158).
-/

open Filter Finset
open scoped ContDiff Topology

namespace Phi44.Proofs

private theorem coef_aliasF_at_origin {s : ℕ} [NeZero s] (k : Fin 4 → Fin s) (hk : k ≠ 0) :
    aliasF s 0 k = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hn : (k i).val ≠ 0 := by
    intro he
    apply hi
    apply Fin.ext
    simpa using he
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hp : 0 < (k i).val * Real.pi / (s : ℝ) :=
    div_pos (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) Real.pi_pos) hs
  have hlt : (k i).val * Real.pi / (s : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hs, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (k i).isLt) Real.pi_pos
  apply prod_eq_zero (mem_univ i)
  have he : aliasMomentum s 0 k i / 2 = (k i).val * Real.pi / (s : ℝ) := by
    simp [aliasMomentum]
    ring
  have hnum : (s : ℝ) * aliasMomentum s 0 k i / 2 = (k i).val * Real.pi := by
    rw [mul_div_assoc, he]
    field_simp
  rw [aliasFactor, ite_eq_right, hnum, Real.sin_nat_mul_pi, zero_div]
  rw [he]
  exact (Real.sin_pos_of_pos_of_lt_pi hp hlt).ne'

private theorem coef_aliasA_at_origin_pos {s : ℕ} [NeZero s] {ν : ℝ} (hν : 0 < ν)
    (k : Fin 4 → Fin s) (hk : k ≠ 0) :
    0 < aliasA s ν 0 0 k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hn : (k i).val ≠ 0 := by
    intro he
    exact hi (Fin.ext (by simpa using he))
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hp : 0 < aliasMomentum s 0 k i := by
    simp only [aliasMomentum, Pi.zero_apply, zero_add]
    exact div_pos (mul_pos (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero hn)) hs
  have hlt : aliasMomentum s 0 k i < 2 * Real.pi := by
    simp only [aliasMomentum, Pi.zero_apply, zero_add]
    rw [div_lt_iff₀ hs]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (k i).isLt) (by positivity)
  have hc : Real.cos (aliasMomentum s 0 k i) < 1 :=
    lt_of_le_of_ne (Real.cos_le_one _) fun he =>
      hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp he)
  have hw : 0 < omegaSymbol (aliasMomentum s 0 k) := by
    have hh := single_le_sum (f := fun j => 2 * (1 - Real.cos (aliasMomentum s 0 k j)))
      (fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (mem_univ i)
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le hh
  have hbound : omegaSymbol (aliasMomentum s 0 k) ≤ 16 := by
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := sum_le_sum fun j _ => by
        linarith only [Real.neg_one_le_cos (aliasMomentum s 0 k j)]
      _ = _ := by norm_num
  unfold aliasA
  rw [add_zero]
  exact div_pos (by positivity) (by linarith)

private theorem coef_aliasFactor_contDiff {s : ℕ} [NeZero s] (hs : Odd s) :
    ContDiff ℝ 2 (aliasFactor s) := by
  have he : aliasFactor s = fun p : ℝ => (complexAliasFactor s (p : ℂ)).re := by
    funext p
    rw [complexAliasFactor_ofReal s hs, Complex.ofReal_re]
  rw [he]
  have hc : ContDiff ℂ 2 (complexAliasFactor s) :=
    contDiff_iff_contDiffAt.mpr fun p => (complexAliasFactor_analytic s p).contDiffAt
  exact hc.real_of_complex

private theorem coef_zero_axis (i : Fin 4) : (fun j => if j = i then (0 : ℝ) else 0) = 0 := by
  funext j
  simp

private theorem coef_aliasF_axis_contDiff {s : ℕ} [NeZero s] (hs : Odd s)
    (i : Fin 4) (k : Fin 4 → Fin s) :
    ContDiff ℝ 2 (fun u : ℝ => aliasF s (fun j => if j = i then u else 0) k) := by
  unfold aliasF
  apply contDiff_prod
  intro j _
  apply (coef_aliasFactor_contDiff hs).comp
  unfold aliasMomentum
  by_cases hj : j = i <;> simp only [hj, ite_true, ite_false] <;> fun_prop

private theorem coef_aliasA_axis_contDiff {s : ℕ} [NeZero s] (ν : ℝ)
    (i : Fin 4) (k : Fin 4 → Fin s) :
    ContDiffAt ℝ 2 (fun u : ℝ => aliasA s ν 0 (fun j => if j = i then u else 0) k) 0 := by
  let w (u : ℝ) := omegaSymbol (aliasMomentum s (fun j => if j = i then u else 0) k)
  have hw : ContDiff ℝ 2 w := by
    unfold w omegaSymbol
    apply ContDiff.sum
    intro j _
    unfold aliasMomentum
    by_cases hj : j = i <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  have hb : 1 - w 0 / 64 ≠ 0 := by
    dsimp only [w]
    rw [coef_zero_axis]
    have hbound : omegaSymbol (aliasMomentum s 0 k) ≤ 16 := by
      calc
        _ ≤ ∑ _ : Fin 4, (4 : ℝ) := sum_le_sum fun j _ => by
          linarith only [Real.neg_one_le_cos (aliasMomentum s 0 k j)]
        _ = _ := by norm_num
    linarith
  change ContDiffAt ℝ 2 (fun u => ν * (s : ℝ) ^ 2 * w u / (1 - w u / 64) + 0) 0
  exact ((contDiffAt_const.mul hw.contDiffAt).div
    (contDiffAt_const.sub (hw.contDiffAt.div_const 64)) hb).add contDiffAt_const

private theorem coef_aliasA_central_deriv {s : ℕ} [NeZero s] (ν : ℝ) (i : Fin 4) :
    HasDerivAt (fun u : ℝ => aliasA s ν 0 (fun j => if j = i then u else 0) 0) 0 0 := by
  let w (u : ℝ) := 2 * (1 - Real.cos (u / (s : ℝ)))
  have he (u : ℝ) : omegaSymbol (aliasMomentum s (fun j => if j = i then u else 0) 0) = w u := by
    unfold omegaSymbol
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hz : ∑ j ∈ univ.erase i, 2 * (1 - Real.cos
        (aliasMomentum s (fun j => if j = i then u else 0) 0 j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [aliasMomentum, ne_of_mem_erase hj]
    rw [hz, zero_add]
    simp [aliasMomentum, w]
  simp only [aliasA, he, add_zero]
  have hd : HasDerivAt w 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (((hasDerivAt_id (0 : ℝ)).div_const (s : ℝ)).cos)
    simpa [w, id] using h.const_mul 2
  have hw : w 0 = 0 := by simp [w]
  have hd' := ((hd.const_mul (ν * (s : ℝ) ^ 2)).div
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hd.div_const 64))
    (show 1 - w 0 / 64 ≠ 0 by simp [hw]))
  convert hd' using 1
  simp [hw]

/-- The noncentral alias and its first two derivatives vanish along any
coordinate axis at zero momentum and mass. -/
public theorem coef_massless_alias_derivs (b : ℕ) [NeZero b] (m : ℕ) (hb : Odd b)
    {ν : ℝ} (hν : 0 < ν) (i : Fin 4) (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0) :
    let j (u : ℝ) := jhatSymbol b m ν 0 (fun a => if a = i then u else 0) k
    ContDiffAt ℝ 2 j 0 ∧ j 0 = 0 ∧ deriv j 0 = 0 ∧ iteratedDeriv 2 j 0 = 0 := by
  let q (u : ℝ) : Fin 4 → ℝ := fun a => if a = i then u else 0
  have hq : q 0 = 0 := coef_zero_axis i
  let F (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := aliasF (b ^ m) (q u) k
  let A (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := aliasA (b ^ m) ν 0 (q u) k
  let D (u : ℝ) := refSymbolD b m ν 0 (q u)
  have hF k : ContDiffAt ℝ 2 (F k) 0 := (coef_aliasF_axis_contDiff hb.pow i k).contDiffAt
  have hA k : ContDiffAt ℝ 2 (A k) 0 := coef_aliasA_axis_contDiff ν i k
  have hAk k (hk : k ≠ 0) : A k 0 ≠ 0 := by
    dsimp [A]
    rw [hq]
    exact (coef_aliasA_at_origin_pos hν k hk).ne'
  have hD₀ : D 0 = 1 := by dsimp [D]; rw [hq, refSymbolD_zero]
  have hD : ContDiffAt ℝ 2 D 0 := by
    apply ((contDiffAt_const.mul (hA 0)).add ((hF 0).pow 2)).add
    apply ContDiffAt.sum
    intro a ha
    exact (((hF a).pow 2).mul (hA 0)).div (hA a) (hAk a (ne_of_mem_erase ha))
  let G (u : ℝ) := F k u / (A k u * D u)
  have hG : ContDiffAt ℝ 2 G 0 :=
    (hF k).div ((hA k).mul hD) (mul_ne_zero (hAk k hk) (by rw [hD₀]; norm_num))
  have hG₀ : G 0 = 0 := by
    have hFk : F k 0 = 0 := by dsimp [F]; rw [hq]; exact coef_aliasF_at_origin k hk
    simp [G, hFk]
  have he : (fun u : ℝ => jhatSymbol b m ν 0 (q u) k) = fun u => G u * A 0 u := by
    funext u
    rw [jhatSymbol, ite_eq_right hk]
    dsimp [G, A, F, D]
    ring
  have ha₀ : A 0 0 = 0 := by
    dsimp [A]
    rw [hq]
    simp [aliasA, aliasMomentum, omegaSymbol]
  have ha' : deriv (A 0) 0 = 0 := (coef_aliasA_central_deriv ν i).deriv
  change _ ∧ _ ∧ _ ∧ _
  rw [he]
  refine ⟨hG.mul (hA 0), by simp [hG₀], ?_, ?_⟩
  · rw [deriv_fun_mul (hG.differentiableAt (by decide)) ((hA 0).differentiableAt (by decide))]
    simp [hG₀, ha₀]
  · rw [iteratedDeriv_fun_mul hG (hA 0)]
    simp [Finset.sum_range_succ, hG₀, ha₀, ha', iteratedDeriv_one]

/-- A noncentral alias contributes zero to the second derivative of the
contracted symbol when the other factor is twice differentiable. -/
public theorem coef_massless_alias_product (b : ℕ) [NeZero b] (m : ℕ) (hb : Odd b)
    {ν : ℝ} (hν : 0 < ν) (i : Fin 4) (k : Fin 4 → Fin (b ^ m)) (hk : k ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun u => jhatSymbol b m ν 0 (fun a => if a = i then u else 0) k * f u) 0 = 0 := by
  obtain ⟨hj, hj₀, hj₁, hj₂⟩ := coef_massless_alias_derivs b m hb hν i k hk
  dsimp only at hj hj₀ hj₁ hj₂
  rw [iteratedDeriv_fun_mul hj hf]
  rw [coef_zero_axis] at hj₀
  simp [Finset.sum_range_succ, iteratedDeriv_one, hj₁, hj₂, show (fun _ : Fin 4 => (0 : ℝ)) = 0 by rfl, hj₀]

/-- At zero mass, the second momentum derivative of the central squared alias
reads the negative second moment of the mass derivative of the inverse
covariance. This is the mass-projection term in paper line 2158. -/
public theorem coef_massless_massProjection_curvature
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
    iteratedDeriv 2 (fun u : ℝ => jhatSymbol b m ν 0 (fun a => if a = 0 then u else 0) 0 ^ 2) 0 =
      -secondMomentZ4 (refInvDerivTZ4 b m ν 0) := by
  let f := refInvDerivTZ4 b m ν 0
  let q (u : ℝ) : Fin 4 → ℝ := fun a => if a = 0 then u else 0
  let J (k : Fin 4 → Fin (b ^ m)) (u : ℝ) := jhatSymbol b m ν 0 (q u) k
  have hpν : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, _, htotal⟩ := htotal
  obtain ⟨_, _, _, h0, _, _, _, _, _, _, h2, _, _⟩ := htotal b hb ho m ν hν 0 ht
  have hf₀ : Summable f := h0.summable
  have hf₂ : Summable (fun z : Site => (z 0 : ℝ) ^ 2 * f z) := h2
  have hf₁ : Summable (fun z : Site => (z 0 : ℝ) * f z) := by
    refine (hf₀.abs.add hf₂.abs).of_norm_bounded fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have h : |(z 0 : ℝ)| ≤ 1 + |(z 0 : ℝ)| ^ 2 := by nlinarith [sq_nonneg (|(z 0 : ℝ)| - 1)]
    calc
      _ ≤ (1 + |(z 0 : ℝ)| ^ 2) * |f z| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring
  have hserie := (coef_cosine_second_derivative f 1 hf₀ hf₁ hf₂).deriv
  have hnear : (fun u => ∑' z : Site, f z * Real.cos (u * (z 0 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
      (fun u => ∑ k, J k u ^ 2) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos) fun u hu => ?_
    have hq : q u ∈ momentumBox := by
      intro j _
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu
      by_cases hj : j = 0
      · simpa [q, hj] using And.intro hu.1.le hu.2.le
      · simp [q, hj, Real.pi_pos.le]
    have h := (hfourier b hb ho m ν hν 0 ht).2.2 (q u) hq
    have hz (z : Site) : ∑ j, q u j * (z j : ℝ) = u * (z 0 : ℝ) := by
      rw [sum_eq_single (0 : Fin 4)]
      · simp [q]
      · intro j _ hj
        simp [q, hj]
      · simp
    change (∑' z : Site, f z * Real.cos (u * (z 0 : ℝ))) = ∑ k, J k u ^ 2
    simpa only [hz] using h.2.tsum_eq
  have hrest (k : Fin 4 → Fin (b ^ m)) (hk : k ∈ univ.erase 0) :
      ContDiffAt ℝ 2 (fun u => J k u ^ 2) 0 ∧ iteratedDeriv 2 (fun u => J k u ^ 2) 0 = 0 := by
    have hne := ne_of_mem_erase hk
    have hj := (coef_massless_alias_derivs b m ho hpν 0 k hne).1
    refine ⟨hj.pow 2, ?_⟩
    simpa only [pow_two] using coef_massless_alias_product b m ho hpν 0 k hne hj
  have hcentral : ContDiffAt ℝ 2 (fun u => J 0 u ^ 2) 0 := by
    have hF := (coef_aliasF_axis_contDiff (s := b ^ m) ho.pow 0 0).contDiffAt (x := 0)
    have hA (k : Fin 4 → Fin (b ^ m)) := coef_aliasA_axis_contDiff ν 0 k
    have hD : ContDiffAt ℝ 2 (fun u => refSymbolD b m ν 0 (q u)) 0 := by
      apply ((contDiffAt_const.mul (hA 0)).add (hF.pow 2)).add
      apply ContDiffAt.sum
      intro k hk
      refine (((coef_aliasF_axis_contDiff ho.pow 0 k).contDiffAt.pow 2).mul (hA 0)).div (hA k) ?_
      rw [show q 0 = 0 from coef_zero_axis 0]
      exact (coef_aliasA_at_origin_pos hpν k (ne_of_mem_erase hk)).ne'
    simp only [J, jhatSymbol, ite_true]
    exact (hF.div hD (by rw [show q 0 = 0 from coef_zero_axis 0, refSymbolD_zero]; norm_num)).pow 2
  have hterm (k : Fin 4 → Fin (b ^ m)) : ContDiffAt ℝ 2 (fun u => J k u ^ 2) 0 := by
    by_cases hk : k = 0
    · simpa only [hk] using hcentral
    · exact (hrest k (mem_erase.mpr ⟨hk, mem_univ _⟩)).1
  have hsum : iteratedDeriv 2 (fun u => ∑ k, J k u ^ 2) 0 =
      iteratedDeriv 2 (fun u => J 0 u ^ 2) 0 := by
    rw [iteratedDeriv_fun_sum (f := fun k u => J k u ^ 2) (fun k _ => hterm k), sum_eq_single 0]
    · intro k _ hk
      exact (hrest k (mem_erase.mpr ⟨hk, mem_univ _⟩)).2
    · simp
  change iteratedDeriv 2 (fun u => J 0 u ^ 2) 0 = _
  rw [← hsum, ← hnear.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [div_one, one_pow, inv_one, neg_mul, one_mul, secondMomentZ4] using hserie

private theorem coef_scaled_sin_jet (c a : ℝ) :
    let S (x : ℝ) := c * Real.sin (a * x)
    S 0 = 0 ∧ deriv S 0 = c * a ∧ iteratedDeriv 2 S 0 = 0 ∧
      iteratedDeriv 3 S 0 = -(c * a ^ 3) := by
  dsimp only
  constructor
  · simp
  constructor
  · have hs := (((hasDerivAt_id (0 : ℝ)).const_mul a).sin.const_mul c).deriv
    simpa [id] using hs
  constructor
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul Real.contDiff_sin a]
    rw [show (2 : ℕ) = 2 * 1 by norm_num, Real.iteratedDeriv_even_sin]
    simp
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul Real.contDiff_sin a]
    rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, Real.iteratedDeriv_odd_sin]
    simp

private theorem coef_central_factor_jet {s : ℕ} [NeZero s] (hs : Odd s) :
    let f (u : ℝ) := aliasFactor s (u / (s : ℝ))
    f 0 = 1 ∧ deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = -(1 - (s : ℝ)⁻¹ ^ 2) / 12 := by
  let f (u : ℝ) := aliasFactor s (u / (s : ℝ))
  have hs₀ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  let a := (2 * (s : ℝ))⁻¹
  let B (u : ℝ) := (s : ℝ) * Real.sin (a * u)
  let T (u : ℝ) := (1 : ℝ) * Real.sin ((1 / 2 : ℝ) * u)
  have he (u : ℝ) : B u * f u = T u := by
    have hu : a * u = u / (s : ℝ) / 2 := by dsimp [a]; field_simp
    have hu' : (s : ℝ) * (u / (s : ℝ)) / 2 = (1 / 2 : ℝ) * u := by field_simp
    dsimp only [B, T, f]
    rw [hu, aliasFactor]
    split_ifs with h
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
      rw [h, mul_zero, zero_mul, one_mul, ← hu', mul_div_assoc, ← hk,
        show (s : ℝ) * ((k : ℝ) * Real.pi) = ((s : ℤ) * k : ℤ) * Real.pi by push_cast; ring]
      rw [Real.sin_int_mul_pi]
    · rw [mul_div_cancel₀ _ (mul_ne_zero hs₀ h), hu', one_mul]
  have hf : ContDiffAt ℝ 3 f 0 := by
    have hh : aliasFactor s = fun p : ℝ => (complexAliasFactor s (p : ℂ)).re := by
      funext p
      rw [complexAliasFactor_ofReal s hs, Complex.ofReal_re]
    have hc : ContDiff ℂ 3 (complexAliasFactor s) :=
      contDiff_iff_contDiffAt.mpr fun p => (complexAliasFactor_analytic s p).contDiffAt
    have hd : ContDiff ℝ 3 (aliasFactor s) := hh ▸ hc.real_of_complex
    exact (hd.comp (by fun_prop : ContDiff ℝ 3 fun x : ℝ => x / (s : ℝ))).contDiffAt
  have hB : ContDiffAt ℝ 3 B 0 := by unfold B; fun_prop
  obtain ⟨hB₀, hB₁, hB₂, hB₃⟩ := coef_scaled_sin_jet (s : ℝ) a
  obtain ⟨_, _, hT₂, hT₃⟩ := coef_scaled_sin_jet 1 (1 / 2)
  change B 0 = 0 at hB₀
  change deriv B 0 = _ at hB₁
  change iteratedDeriv 2 B 0 = _ at hB₂
  change iteratedDeriv 3 B 0 = _ at hB₃
  change iteratedDeriv 2 T 0 = _ at hT₂
  change iteratedDeriv 3 T 0 = _ at hT₃
  have hB₁' : deriv B 0 = 1 / 2 := by rw [hB₁]; dsimp [a]; field_simp
  have hf₀ : f 0 = 1 := by simp [f, aliasFactor]
  have h₂ := congrArg (fun F : ℝ → ℝ => iteratedDeriv 2 F 0) (funext he)
  change iteratedDeriv 2 (fun u => B u * f u) 0 = iteratedDeriv 2 T 0 at h₂
  rw [iteratedDeriv_fun_mul (hB.of_le (by decide)) (hf.of_le (by decide)), hT₂] at h₂
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hB₀, hB₁', hB₂] at h₂
  have hf₁ : deriv f 0 = 0 := by linarith
  have h₃ := congrArg (fun F : ℝ → ℝ => iteratedDeriv 3 F 0) (funext he)
  change iteratedDeriv 3 (fun u => B u * f u) 0 = iteratedDeriv 3 T 0 at h₃
  rw [iteratedDeriv_fun_mul hB hf, hT₃] at h₃
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hB₀, hB₁', hB₂, hB₃, hf₀] at h₃
  refine ⟨hf₀, hf₁, ?_⟩
  have ha : (s : ℝ) * a ^ 3 = (s : ℝ)⁻¹ ^ 2 / 8 := by dsimp [a]; field_simp; norm_num
  linarith only [h₃, ha]

private theorem coef_central_energy_curvature {s : ℕ} [NeZero s] (ν : ℝ) (i : Fin 4) :
    iteratedDeriv 2 (fun u : ℝ => aliasA s ν 0 (fun j => if j = i then u else 0) 0) 0 = 2 * ν := by
  let q (u : ℝ) : Fin 4 → ℝ := fun j => if j = i then u else 0
  let x (u : ℝ) := 2 * (1 - Real.cos ((s : ℝ)⁻¹ * u))
  let f (u : ℝ) := aliasA s ν 0 (q u) 0
  let k (u : ℝ) := 1 - x u / 64
  have he (u : ℝ) : omegaSymbol (aliasMomentum s (q u) 0) = x u := by
    unfold omegaSymbol
    rw [sum_eq_single i]
    · simp [aliasMomentum, q, x, div_eq_inv_mul]
    · intro j _ hj
      simp [aliasMomentum, q, hj]
    · simp
  have hxlt (u : ℝ) : x u ≤ 4 := by dsimp [x]; linarith [Real.neg_one_le_cos ((s : ℝ)⁻¹ * u)]
  have hid (u : ℝ) : f u * k u = ν * (s : ℝ) ^ 2 * x u := by
    simp only [f, aliasA, he, add_zero, k]
    exact div_mul_cancel₀ _ (by linarith only [hxlt u])
  have hk : ContDiffAt ℝ 2 k 0 := by unfold k x; fun_prop
  have hf : ContDiffAt ℝ 2 f 0 := coef_aliasA_axis_contDiff ν i 0
  have hx₀ : x 0 = 0 := by simp [x]
  have hk₀ : k 0 = 1 := by simp [k, hx₀]
  have hf₀ : f 0 = 0 := by simp only [f, aliasA, he, hx₀, mul_zero, zero_div, add_zero]
  have hf₁ : deriv f 0 = 0 := (coef_aliasA_central_deriv ν i).deriv
  have hx₂ : iteratedDeriv 2 x 0 = 2 * (s : ℝ)⁻¹ ^ 2 := by
    have hc : ContDiffAt ℝ 2 (fun u : ℝ => Real.cos ((s : ℝ)⁻¹ * u)) 0 := by fun_prop
    dsimp only [x]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub contDiffAt_const hc,
      iteratedDeriv_comp_const_mul Real.contDiff_cos (s : ℝ)⁻¹]
    norm_num [show (2 : ℕ) = 2 * 1 by norm_num, Real.iteratedDeriv_even_cos, iteratedDeriv_const]
  have hh := congrArg (fun F : ℝ → ℝ => iteratedDeriv 2 F 0) (funext hid)
  change iteratedDeriv 2 (fun u => f u * k u) 0 =
    iteratedDeriv 2 (fun u => ν * (s : ℝ) ^ 2 * x u) 0 at hh
  rw [iteratedDeriv_fun_mul hf hk, iteratedDeriv_const_mul_field, hx₂] at hh
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hf₀, hf₁, hk₀] at hh
  change iteratedDeriv 2 f 0 = _
  rw [hh]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]

private theorem coef_second_mul_at_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun u => f u * g u) 0 =
      f 0 * iteratedDeriv 2 g 0 + 2 * deriv f 0 * deriv g 0 + iteratedDeriv 2 f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one]

/-- The central alias at zero mass has value one and zero first derivative.
Its second derivative gives the curvature in paper line 2142. -/
public theorem coef_massless_central_alias_jet
    (b : ℕ) [NeZero b] (m : ℕ) (hb : Odd b) {ν : ℝ} (hν : 0 < ν) :
    let j (u : ℝ) := jhatSymbol b m ν 0 (fun k => if k = 0 then u else 0) 0
    ContDiffAt ℝ 2 j 0 ∧ j 0 = 1 ∧ deriv j 0 = 0 ∧
      iteratedDeriv 2 j 0 = -2 * ν * tau b m + (1 - ((b : ℝ) ^ m)⁻¹ ^ 2) / 12 := by
  let q (u : ℝ) : Fin 4 → ℝ := fun j => if j = 0 then u else 0
  have hq : q 0 = 0 := coef_zero_axis 0
  let s := b ^ m
  let F (k : Fin 4 → Fin s) (u : ℝ) := aliasF s (q u) k
  let A (k : Fin 4 → Fin s) (u : ℝ) := aliasA s ν 0 (q u) k
  let T (k : Fin 4 → Fin s) (u : ℝ) := F k u ^ 2 * A 0 u / A k u
  let D (u : ℝ) := refSymbolD b m ν 0 (q u)
  let J (u : ℝ) := jhatSymbol b m ν 0 (q u) 0
  have hF k : ContDiffAt ℝ 2 (F k) 0 := (coef_aliasF_axis_contDiff hb.pow 0 k).contDiffAt
  have hA k : ContDiffAt ℝ 2 (A k) 0 := coef_aliasA_axis_contDiff ν 0 k
  have hAk k (hk : k ≠ 0) : A k 0 ≠ 0 := by
    dsimp [A]
    rw [hq]
    exact (coef_aliasA_at_origin_pos hν k hk).ne'
  have hA₀ : A 0 0 = 0 := by dsimp [A]; rw [hq]; simp [aliasA, aliasMomentum, omegaSymbol]
  have hA₁ : deriv (A 0) 0 = 0 := (coef_aliasA_central_deriv ν 0).deriv
  have hA₂ : iteratedDeriv 2 (A 0) 0 = 2 * ν := coef_central_energy_curvature ν 0
  have hFc : F 0 = fun u => aliasFactor s (u / (s : ℝ)) := by
    funext u
    unfold F aliasF
    rw [prod_eq_single (0 : Fin 4)]
    · simp [q, aliasMomentum]
    · intro i _ hi
      simp [q, aliasMomentum, aliasFactor, hi]
    · simp
  have ⟨hF₀, hF₁, hF₂⟩ := coef_central_factor_jet (s := s) hb.pow
  rw [← hFc] at hF₀ hF₁ hF₂
  have hT k (hk : k ≠ 0) : ContDiffAt ℝ 2 (T k) 0 :=
    (((hF k).pow 2).mul (hA 0)).div (hA k) (hAk k hk)
  have hTsmall k (hk : k ≠ 0) :
      T k 0 = 0 ∧ deriv (T k) 0 = 0 ∧ iteratedDeriv 2 (T k) 0 = 0 := by
    have hf₀ : F k 0 = 0 := by dsimp [F]; rw [hq]; exact coef_aliasF_at_origin k hk
    let V (u : ℝ) := F k u ^ 2 / A k u
    have hV : ContDiffAt ℝ 2 V 0 := ((hF k).pow 2).div (hA k) (hAk k hk)
    have hV₀ : V 0 = 0 := by simp [V, hf₀]
    have he : T k = fun u => V u * A 0 u := by funext u; dsimp [T, V]; ring
    rw [he, deriv_fun_mul (hV.differentiableAt (by decide)) ((hA 0).differentiableAt (by decide)),
      coef_second_mul_at_zero hV (hA 0)]
    simp [hA₀, hA₁, hV₀]
  have hD₀ : D 0 = 1 := by dsimp [D]; rw [hq, refSymbolD_zero]
  let R (u : ℝ) := ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin s), T k u
  have hR : ContDiffAt ℝ 2 R 0 := ContDiffAt.sum fun k hk => hT k (ne_of_mem_erase hk)
  have hR₁ : deriv R 0 = 0 := by
    dsimp only [R]
    rw [← iteratedDeriv_one, iteratedDeriv_fun_sum (fun k hk =>
      (hT k (ne_of_mem_erase hk)).of_le (by decide))]
    exact Finset.sum_eq_zero fun k hk => by rw [iteratedDeriv_one, (hTsmall k (ne_of_mem_erase hk)).2.1]
  have hR₂ : iteratedDeriv 2 R 0 = 0 := by
    dsimp only [R]
    rw [iteratedDeriv_fun_sum (fun k hk => hT k (ne_of_mem_erase hk))]
    exact Finset.sum_eq_zero fun k hk => (hTsmall k (ne_of_mem_erase hk)).2.2
  have hde : D = fun u => tau b m * A 0 u + F 0 u ^ 2 + R u := rfl
  have hD : ContDiffAt ℝ 2 D 0 := by
    rw [hde]
    exact ((contDiffAt_const.mul (hA 0)).add ((hF 0).pow 2)).add hR
  have hD₁ : deriv D 0 = 0 := by
    rw [hde, deriv_fun_add ((contDiffAt_const.mul (hA 0)).add ((hF 0).pow 2) |>.differentiableAt (by decide))
      (hR.differentiableAt (by decide)), deriv_fun_add ((contDiffAt_const.mul (hA 0)).differentiableAt (by decide)) ((hF 0).differentiableAt (by decide) |>.fun_pow 2)]
    rw [deriv_const_mul_field, deriv_fun_pow ((hF 0).differentiableAt (by decide))]
    simp [hA₁, hF₁, hR₁]
  have hD₂ : iteratedDeriv 2 D 0 = 2 * ν * tau b m + 2 * iteratedDeriv 2 (F 0) 0 := by
    rw [hde, iteratedDeriv_fun_add ((contDiffAt_const.mul (hA 0)).add ((hF 0).pow 2)) hR,
      iteratedDeriv_fun_add (contDiffAt_const.mul (hA 0)) ((hF 0).pow 2), iteratedDeriv_const_mul_field,
      show (fun u => F 0 u ^ 2) = fun u => F 0 u * F 0 u by simp only [pow_two],
      coef_second_mul_at_zero (hF 0) (hF 0), hA₂, hR₂, hF₀, hF₁]
    ring
  have hje : J = fun u => F 0 u / D u := by funext u; simp only [J, jhatSymbol, ite_true, F, D, s]
  have hJ : ContDiffAt ℝ 2 J 0 := by rw [hje]; exact (hF 0).div hD (by rw [hD₀]; norm_num)
  have hJ₀ : J 0 = 1 := by rw [hje]; simp [hF₀, hD₀]
  have hJ₁ : deriv J 0 = 0 := by
    rw [hje, deriv_fun_div ((hF 0).differentiableAt (by decide)) (hD.differentiableAt (by decide))
      (by rw [hD₀]; norm_num)]
    simp [hF₁, hD₁]
  have he : (fun u => J u * D u) =ᶠ[𝓝 (0 : ℝ)] F 0 := by
    have hn : ∀ᶠ u in 𝓝 (0 : ℝ), D u ≠ 0 :=
      hD.continuousAt.eventually_ne (by rw [hD₀]; norm_num)
    filter_upwards [hn] with u hu
    rw [hje, div_mul_cancel₀ _ hu]
  have h := he.iteratedDeriv_eq 2
  rw [coef_second_mul_at_zero hJ hD, hJ₀, hJ₁, hD₀, hD₂] at h
  refine ⟨hJ, hJ₀, hJ₁, ?_⟩
  rw [show (s : ℝ) = (b : ℝ) ^ m by simp [s]] at hF₂
  linarith only [h, hF₂]

/-- The central squared alias has the second derivative in the expansion
of paper line 2142. -/
public theorem coef_massless_central_alias_curvature
    (b : ℕ) [NeZero b] (m : ℕ) (hb : Odd b) {ν : ℝ} (hν : 0 < ν) :
    iteratedDeriv 2 (fun u : ℝ => jhatSymbol b m ν 0 (fun j => if j = 0 then u else 0) 0 ^ 2) 0 =
      -4 * ν * tau b m + (1 - ((b : ℝ) ^ m)⁻¹ ^ 2) / 6 := by
  let J (u : ℝ) := jhatSymbol b m ν 0 (fun j => if j = 0 then u else 0) 0
  obtain ⟨hJ, hJ₀, hJ₁, hJ₂⟩ := coef_massless_central_alias_jet b m hb hν
  simp only [pow_two]
  change iteratedDeriv 2 (fun u => J u * J u) 0 = _
  dsimp only at hJ₀
  rw [coef_second_mul_at_zero hJ hJ, hJ₀, hJ₁, hJ₂]
  ring

/-- At zero mass, the mass-projection second moment is the explicit
expression of paper line 2142. -/
public theorem coef_massless_massProjection_explicit
    (htotal : ReferenceTotals.onZ4.Stmt) (hfourier : ReferenceKernels.fourierSeries.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    (ν : ℝ) (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) :
    secondMomentZ4 (refInvDerivTZ4 b m ν 0) =
      4 * ν * tau b m - (1 - ((b : ℝ) ^ m)⁻¹ ^ 2) / 6 := by
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  linarith only [coef_massless_massProjection_curvature htotal hfourier b hb ho m ν hν,
    coef_massless_central_alias_curvature b m ho hν₀]

end Phi44.Proofs
