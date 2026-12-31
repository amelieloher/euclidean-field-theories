module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Proofs.Omission.Real
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc11

/-!
# x.omission, part `Orders` (04:18-28)

The weighted sums of the derivatives of the terms `E_X`, `X ∋ e`, `diam X ≥ r`.
`tau_pos` and `inv_tau_le` are copied from M1 (Sbar/Bound2.lean, Sbar/Tail2.lean).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Omission

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ}

/-! ## Real inequality -/

/-- The polynomial weight against the exponential weight of part (iii) (04:24). -/
theorem orders_real {t r lam c D M : ℝ} (j' : ℕ) (ht : 0 ≤ t) (hrt : r ≤ t) (hlam : 1 ≤ lam)
    (hc : 0 < c) (hD : 0 ≤ D)
    (hM : ∀ s, 0 ≤ s → (1 + s) ^ (D + 4 * (j' : ℝ)) * Real.exp (-(c / 2 * s)) ≤ M) :
    (1 + t) ^ D * (4 * (2 * t + 1) ^ 4) ^ j' ≤
      64 ^ j' * M * lam ^ (D + 4 * (j' : ℝ)) * Real.exp (-(c / 2 * r / lam)) *
        Real.exp (c * t / lam) := by
  have hlam0 : 0 < lam := by linarith
  have ht1 : 0 < 1 + t := by linarith
  set p := D + 4 * (j' : ℝ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hA : (4 * (2 * t + 1) ^ 4) ^ j' ≤ 64 ^ j' * (1 + t) ^ (4 * j') := by
    have h1 : 4 * (2 * t + 1) ^ 4 ≤ 64 * (1 + t) ^ 4 := by
      have : (2 * t + 1) ^ 4 ≤ (2 * (1 + t)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      nlinarith
    calc (4 * (2 * t + 1) ^ 4) ^ j' ≤ (64 * (1 + t) ^ 4) ^ j' := pow_le_pow_left₀ (by positivity) h1 j'
      _ = _ := by rw [mul_pow, pow_mul]
  have hB : (1 + t) ^ D * (1 + t) ^ (4 * j') = (1 + t) ^ p := by
    rw [hp, Real.rpow_add ht1, ← Real.rpow_natCast]
    push_cast; ring_nf
  set s := t / lam with hs
  have hs0 : 0 ≤ s := by positivity
  have hC : (1 + t) ^ p ≤ lam ^ p * (1 + s) ^ p := by
    rw [← Real.mul_rpow hlam0.le (by linarith)]
    refine Real.rpow_le_rpow ht1.le ?_ hp0
    rw [hs, mul_add, mul_div_cancel₀ _ hlam0.ne']
    linarith
  have hD' := hM s hs0
  have hE : Real.exp (c * t / lam) = Real.exp (c / 2 * s) * Real.exp (c / 2 * s) := by
    rw [← Real.exp_add, hs]; congr 1; ring
  have hF : 1 ≤ Real.exp (-(c / 2 * r / lam)) * Real.exp (c / 2 * s) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : c / 2 * r / lam ≤ c / 2 * s := by
      rw [hs, mul_div_assoc]; gcongr
    linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hD'
  have hG : (1 + s) ^ p = (1 + s) ^ p * Real.exp (-(c / 2 * s)) * Real.exp (c / 2 * s) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  calc (1 + t) ^ D * (4 * (2 * t + 1) ^ 4) ^ j'
      ≤ (1 + t) ^ D * (64 ^ j' * (1 + t) ^ (4 * j')) := by gcongr
    _ = 64 ^ j' * (1 + t) ^ p := by rw [← hB]; ring
    _ ≤ 64 ^ j' * (lam ^ p * ((1 + s) ^ p * Real.exp (-(c / 2 * s)) * Real.exp (c / 2 * s))) := by
        rw [← hG]; gcongr
    _ ≤ 64 ^ j' * (lam ^ p * (M * Real.exp (c / 2 * s))) := by gcongr
    _ ≤ 64 ^ j' * (lam ^ p * (M * Real.exp (c / 2 * s) *
          (Real.exp (-(c / 2 * r / lam)) * Real.exp (c / 2 * s)))) := by
        have : 0 ≤ M * Real.exp (c / 2 * s) := by positivity
        gcongr 64 ^ j' * (lam ^ p * ?_)
        exact le_mul_of_one_le_right this hF
    _ = _ := by rw [hE]; ring

/-! ## Counting the links of `X` -/

/-- `|X| ≤ 4 (2 diam X + 1)⁴` for `X ∋ e` on the torus (04:24). -/
theorem card_le {L : ℕ+} {X : Finset (Link (Torus L))} {e : Link (Torus L)} (he : e ∈ X) :
    X.card ≤ (2 * sdiam X + 1) ^ 4 * 4 := by
  set d := sdiam X
  let φ : Link (Torus L) → (Dir → ℤ) × Dir := fun f => (fun i => (f.1 i - e.1 i).valMinAbs, f.2)
  let T : Finset ((Dir → ℤ) × Dir) :=
    Fintype.piFinset (fun _ : Dir => Finset.Icc (-(d : ℤ)) d) ×ˢ Finset.univ
  have hmaps : ∀ f ∈ X, φ f ∈ T := by
    intro f hf
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Finset.mem_univ _⟩
    have h1 : ((f.1 i - e.1 i).valMinAbs).natAbs ≤ d := by
      have h2 : ldist f e ≤ d := Lib.Misc.ldist_le_sdiam hf he
      have h3 : CoordAbs.cabs (f.1 i - e.1 i) ≤ ldist f e :=
        Finset.le_sup (f := fun i => CoordAbs.cabs (f.1 i - e.1 i)) (Finset.mem_univ i)
      exact h3.trans h2
    simp only [φ, Finset.mem_Icc]
    omega
  have hinj : Set.InjOn φ X := by
    intro f _ f' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) h2
    have h3 := congrArg (fun v : Dir → ℤ => ((v i : ℤ) : Torus L)) h1
    simp only [ZMod.coe_valMinAbs, φ] at h3
    simpa using h3
  have hc := Finset.card_le_card_of_injOn φ hmaps hinj
  have hT : T.card = (2 * d + 1) ^ 4 * 4 := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 2
    omega
  omega

/-! ## The block norms -/

theorem grpCoef_eq_zero {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) {j : ℕ} (es : Fin j → Link (Torus L)) (h : ¬ ∀ i, es i ∈ X) :
    grpCoef f X U es = 0 := by
  unfold grpCoef
  simp [h]

theorem grpCoef_le_norm {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) (X : Finset (Link (Torus L)))
    (U : Field (Torus L) (SU N)) {j : ℕ} (es : Fin j → Link (Torus L)) :
    grpCoef f X U es ≤ ‖derivX f X U j‖₊ := by
  unfold grpCoef
  refine iSup_le fun h => iSup_le fun Ys => iSup_le fun hY => ?_
  refine ENNReal.coe_le_coe.2 ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have : ∏ i, ‖(Pi.single (⟨es i, h i⟩ : X) (Ys i) : X → Lie N)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by rw [Pi.norm_single]; exact hY i
  calc _ ≤ ‖derivX f X U j‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- The diameter of a tuple of links of `X` is at most that of `X`. -/
theorem tupleDiam_le {L : ℕ+} {X : Finset (Link (Torus L))} {l : ℕ} (es : Fin l → Link (Torus L))
    (h : ∀ i, es i ∈ X) : tupleDiam es ≤ sdiam X :=
  Finset.sup_le fun st _ => Lib.Misc.ldist_le_sdiam (h st.1) (h st.2)

/-- The weighted sum over `e_2, …, e_j` of one term `E_X` (04:24, 04:26). -/
theorem tsum_term_le {L : ℕ+} (f : Field (Torus L) (SU N) → ℝ) {X : Finset (Link (Torus L))}
    {e : Link (Torus L)} (he : e ∈ X) (U : Field (Torus L) (SU N)) {D : ℝ} (hD : 0 ≤ D) (j' : ℕ) :
    ∑' es : Fin j' → Link (Torus L),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) : ℝ)) ^ D) *
        grpCoef f X U (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) ≤
      ENNReal.ofReal ((1 + (sdiam X : ℝ)) ^ D * (4 * (2 * (sdiam X : ℝ) + 1) ^ 4) ^ j') *
        supDeriv f X (j' + 1) := by
  classical
  set t : ℝ := ((sdiam X : ℕ) : ℝ)
  set K : ℝ≥0∞ := ENNReal.ofReal ((1 + t) ^ D) * supDeriv f X (j' + 1)
  rw [tsum_fintype]
  have h1 : ∀ es : Fin j' → Link (Torus L),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) : ℝ)) ^ D) *
        grpCoef f X U (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) ≤
      if es ∈ Fintype.piFinset (fun _ : Fin j' => X) then K else 0 := by
    intro es
    by_cases h : ∀ i, es i ∈ X
    · have hm : es ∈ Fintype.piFinset (fun _ : Fin j' => X) := Fintype.mem_piFinset.2 h
      rw [if_pos hm]
      have hall : ∀ i, (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) i ∈ X :=
        fun i => Fin.cases he h i
      have hd : (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) : ℝ) ≤ t :=
        Nat.cast_le.2 (tupleDiam_le _ hall)
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · exact Real.rpow_le_rpow (by positivity) (by linarith) hD
      · exact (grpCoef_le_norm f X U _).trans (le_iSup (fun V => (‖derivX f X V (j' + 1)‖₊ : ℝ≥0∞)) U)
    · have hm : es ∉ Fintype.piFinset (fun _ : Fin j' => X) := fun hm =>
        h (Fintype.mem_piFinset.1 hm)
      rw [if_neg hm]
      have h0 : ¬ ∀ i, (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) i ∈ X := fun h' =>
        h fun i => by simpa using h' i.succ
      rw [grpCoef_eq_zero f X U _ h0, mul_zero]
  refine (Finset.sum_le_sum fun es _ => h1 es).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Fintype.card_piFinset_const,
    nsmul_eq_mul]
  have hX := card_le he
  have h2 : ((X.card ^ j' : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * (2 * t + 1) ^ 4) ^ j') := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ j'
    have : ((X.card : ℕ) : ℝ) ≤ (((2 * sdiam X + 1) ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast hX
    push_cast at this
    linarith
  calc ((X.card ^ j' : ℕ) : ℝ≥0∞) * K ≤ ENNReal.ofReal ((4 * (2 * t + 1) ^ 4) ^ j') * K := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm ((4 * (2 * t + 1) ^ 4) ^ j')]

/-! ## `τ_m` (copied from M1 Sbar/Bound2.lean and Sbar/Tail2.lean) -/

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tau_pos : 0 < d.τ := by
  have h1 := d.tau_bounds.1
  have h2 := d.W.c_pos
  by_contra h
  replace h := not_lt.1 h
  have h3 : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [d.three_le]) _
  have h4 : d.τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h h3.le) (Real.exp_pos _).le
  linarith

/-- `τ⁻¹ ≤ α^{1/2} / c`, hence `τ_m^{-j} ≤ C β_m^{j/2}` (04:24, 04:26). -/
theorem inv_tau_le : 1 / d.τ ≤ α ^ (1 / 2 : ℝ) / c := by
  have hτ := tau_pos d
  have hc := d.W.c_pos
  have h1 := d.tau_bounds.1
  have h2 : Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (Real.log (Real.log α))]
  have h3 : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [d.three_le]) _
  have h4 : c ≤ d.τ * α ^ (1 / 2 : ℝ) := by
    calc c ≤ d.τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) := h1
      _ ≤ d.τ * α ^ (1 / 2 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  rw [div_le_div_iff₀ hτ hc]
  linarith

end

/-! ## The part `Orders` -/

/-- The final real inequality of `Orders`. -/
theorem orders_final {α c τ D M A r : ℝ} (j' : ℕ) (hα : 3 ≤ α) (hτ : 0 < τ)
    (hiτ : 1 / τ ≤ α ^ (1 / 2 : ℝ) / c) (hM : 0 ≤ M) (hA : 64 ^ j' * M * (1 / c) ^ (j' + 1) ≤ A) :
    64 ^ j' * M * (Real.log α ^ 2) ^ (D + 4 * (j' : ℝ)) * Real.exp (-(c / 2 * r / Real.log α ^ 2)) *
        (1 / τ) ^ (j' + 1) * α ^ (-1 - c) ≤
      A * α ^ (((j' : ℝ) + 1) / 2 - 1 - c) * Real.log α ^ (2 * D + 8 * (j' : ℝ)) *
        Real.exp (-(c / 2 * r / Real.log α ^ 2)) := by
  have hα0 : 0 < α := by linarith
  have hL0 : 0 ≤ Real.log α := Real.log_nonneg (by linarith)
  have hlog : (Real.log α ^ 2) ^ (D + 4 * (j' : ℝ)) = Real.log α ^ (2 * D + 8 * (j' : ℝ)) := by
    rw [← Real.rpow_natCast (Real.log α) 2, ← Real.rpow_mul hL0]
    congr 1; push_cast; ring
  have hpow : α ^ (((j' : ℝ) + 1) / 2 - 1 - c) = (α ^ (1 / 2 : ℝ)) ^ (j' + 1) * α ^ (-1 - c) := by
    rw [show ((j' : ℝ) + 1) / 2 - 1 - c = (1 / 2 : ℝ) * ((j' + 1 : ℕ) : ℝ) + (-1 - c) by
      push_cast; ring, Real.rpow_add hα0, Real.rpow_mul hα0.le, Real.rpow_natCast]
  have hτj : (1 / τ) ^ (j' + 1) ≤ (α ^ (1 / 2 : ℝ)) ^ (j' + 1) * (1 / c) ^ (j' + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rwa [mul_one_div]
  rw [hlog, hpow]
  have h0 : 0 ≤ Real.log α ^ (2 * D + 8 * (j' : ℝ)) := Real.rpow_nonneg hL0 _
  calc 64 ^ j' * M * Real.log α ^ (2 * D + 8 * (j' : ℝ)) * Real.exp (-(c / 2 * r / Real.log α ^ 2)) *
        (1 / τ) ^ (j' + 1) * α ^ (-1 - c)
      ≤ 64 ^ j' * M * Real.log α ^ (2 * D + 8 * (j' : ℝ)) * Real.exp (-(c / 2 * r / Real.log α ^ 2)) *
        ((α ^ (1 / 2 : ℝ)) ^ (j' + 1) * (1 / c) ^ (j' + 1)) * α ^ (-1 - c) := by gcongr
    _ = (64 ^ j' * M * (1 / c) ^ (j' + 1)) * ((α ^ (1 / 2 : ℝ)) ^ (j' + 1) * α ^ (-1 - c)) *
        Real.log α ^ (2 * D + 8 * (j' : ℝ)) * Real.exp (-(c / 2 * r / Real.log α ^ 2)) := by ring
    _ ≤ _ := by gcongr

theorem orders {ε : ℝ} (K : Construction N ε) : Omission.Orders N ε K := by
  intro D hD
  have hc := K.c_pos
  have hMex : ∀ j' : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s →
      (1 + s) ^ (D + 4 * (j' : ℝ)) * Real.exp (-(K.c / 2 * s)) ≤ M :=
    fun _ => polyExp_bound (by positivity)
  choose M hM0 hM using hMex
  refine ⟨∑ k ∈ Finset.range 6, 64 ^ k * M k * (1 / K.c) ^ (k + 1),
    fun F m hm U e r hr j' hj' => ?_⟩
  set α := F.βs m with hα
  set d := F.adm m hm with hd
  have hα3 : 3 ≤ α := d.three_le
  have hL1 : 1 ≤ Real.log α := Lib.Gaussian.one_le_log hα3
  have hlam : 1 ≤ Real.log α ^ 2 := by nlinarith
  have hτ : 0 < d.τ := tau_pos d
  have hM0' := hM0 j'
  set A := 64 ^ j' * M j' * (Real.log α ^ 2) ^ (D + 4 * (j' : ℝ)) *
    Real.exp (-(K.c / 2 * r / Real.log α ^ 2)) * (1 / d.τ) ^ (j' + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  unfold eTermSum
  beta_reduce
  rw [← hd]
  have hterm : ∀ X : Finset (Link (Torus (F.side m))), e ∈ X → r ≤ (sdiam X : ℝ) →
      ∑' es : Fin j' → Link (Torus (F.side m)),
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
          grpCoef (d.E X) X U (Fin.cons e es : Fin (j' + 1) → Link (Torus (F.side m))) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log α ^ 2) * d.τ ^ (j' + 1)) *
        supDeriv (d.E X) X (j' + 1)) := by
    intro X heX hrX
    refine (tsum_term_le (d.E X) heX U (by linarith) j').trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA0]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h1 := orders_real j' (Nat.cast_nonneg (sdiam X)) hrX hlam hc (by linarith) (hM j')
    have h2 : (1 / d.τ) ^ (j' + 1) * d.τ ^ (j' + 1) = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hτ.ne', one_pow]
    refine h1.trans (le_of_eq ?_)
    rw [hA]
    calc _ = 64 ^ j' * M j' * (Real.log α ^ 2) ^ (D + 4 * (j' : ℝ)) *
          Real.exp (-(K.c / 2 * r / Real.log α ^ 2)) * ((1 / d.τ) ^ (j' + 1) * d.τ ^ (j' + 1)) *
          Real.exp (K.c * sdiam X / Real.log α ^ 2) := by rw [h2]; ring
      _ = _ := by ring
  rw [Finset.sum_filter]
  have hcoef : 64 ^ j' * M j' * (1 / K.c) ^ (j' + 1) ≤
      ∑ k ∈ Finset.range 6, 64 ^ k * M k * (1 / K.c) ^ (k + 1) :=
    Finset.single_le_sum (f := fun k => 64 ^ k * M k * (1 / K.c) ^ (k + 1))
      (fun k _ => by have := hM0 k; positivity) (Finset.mem_range.2 hj')
  calc _ ≤ ∑ X : Finset (Link (Torus (F.side m))), if e ∈ X then ENNReal.ofReal A *
        (ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log α ^ 2) * d.τ ^ (j' + 1)) *
          supDeriv (d.E X) X (j' + 1)) else 0 := by
        refine Finset.sum_le_sum fun X _ => ?_
        by_cases h1 : e ∈ X
        · rw [if_pos h1]
          by_cases h2 : r ≤ (sdiam X : ℝ)
          · rw [if_pos ⟨h1, h2⟩]; exact hterm X h1 h2
          · rw [if_neg fun h => h2 h.2]; exact zero_le
        · rw [if_neg fun h => h1 h.1, if_neg h1]
    _ = ENNReal.ofReal A * ∑ X : Finset (Link (Torus (F.side m))), if e ∈ X then
        ENNReal.ofReal (Real.exp (K.c * sdiam X / Real.log α ^ 2) * d.τ ^ (j' + 1)) *
          supDeriv (d.E X) X (j' + 1) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs <;> simp
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (α ^ (-1 - K.c)) := by
        gcongr
        refine le_trans (le_of_eq ?_) (d.E_bound e (j' + 1) (by omega))
        rw [Finset.sum_filter]
    _ = ENNReal.ofReal (A * α ^ (-1 - K.c)) := (ENNReal.ofReal_mul hA0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (orders_final j' hα3 hτ (inv_tau_le d) hM0' hcoef)

end YMFlow.M2.Proofs.Omission
