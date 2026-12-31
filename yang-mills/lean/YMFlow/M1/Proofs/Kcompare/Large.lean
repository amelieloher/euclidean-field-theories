module

public import YMFlow.M1.Proofs.Kcompare.Kernel
public import YMFlow.M1.Proofs.Kcompare.Small
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Resolvent.Resolvent10

/-!
# Kcompare, helper: from the torus bound to `‖·‖_(4)` (Step 4 of the note)

`TorusNear K A₀ C ε' P` is the conclusion of Steps 1-3: for `α = β_m ≥ A₀` and coarse links
`e₁, e₂` of `Λ_{m+1}` with `|e₁ - e₂| ≤ (log α)^4`,
`|(K')^Λ(e₁,e₂) - (β_{m+1}/β_m) K̃_{m+1}^Λ(e₁,e₂)| ≤ C α^{-1/2+ε'} (log α)^P`.
`large_part` turns it into `‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C₁ α^{-1/2+2ε'}` for large `α`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter

namespace YMFlow.M1.Kcompare

variable {N : ℕ} {ε : ℝ}

/-- The conclusion of Steps 1-3 of the note. -/
def TorusNear (K : Construction N ε) (A₀ C ε' : ℝ) (P : ℕ) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)), A₀ ≤ F.βs m →
    ∀ e₁ e₂ : Link (Torus (F.side (m + 1))), (pdist e₁.1 e₂.1 : ℝ) ≤ Real.log (F.βs m) ^ 4 →
      |primeT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e₁ e₂ -
        F.βs (m + 1) / F.βs m * perKern (F.side (m + 1)) (F.side (m + 1)) (F.Kt (m + 1) hm1) e₁ e₂| ≤
        C * F.βs m ^ (-(1 / 2 : ℝ) + ε') * Real.log (F.βs m) ^ P

/-- `(log x)^k ≤ x^s` for large `x`. -/
theorem log_pow_le_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) : ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, A ≤ x →
    Real.log x ^ k ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound one_pos
  obtain ⟨A, hA⟩ := eventually_atTop.1 h
  refine ⟨max A 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have h1 := hA x ((le_max_left _ _).trans hx)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg
    (by linarith) _), one_mul, Real.rpow_natCast] at h1
  exact h1

/-- The final real inequality of Step 4. -/
theorem final_real {α ℓ ε' C W ν Cν : ℝ} {P : ℕ} (hα : 1 ≤ α) (hℓ : 1 ≤ ℓ)
    (h32P : ℓ ^ (32 + P) ≤ α ^ ε') (h32 : ℓ ^ 32 ≤ α ^ ε') (hexp : Real.exp (-(ν * ℓ ^ 4 / 2)) ≤ α⁻¹)
    (hε' : 0 < ε') (hC : 0 ≤ C) (hW : 0 ≤ W) (hCν : 0 ≤ Cν) :
    4 * (2 * ℓ ^ 4 + 1) ^ 4 * ((1 + ℓ ^ 4) ^ 4 * (C * α ^ (-(1 / 2 : ℝ) + ε') * ℓ ^ P + α⁻¹ * W)) +
      Cν * Real.exp (-(ν * ℓ ^ 4 / 2)) * W ≤
      (5184 * (C + W) + Cν * W) * α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
  have hα0 : 0 < α := by linarith
  have hR : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ
  have hpoly : 4 * (2 * ℓ ^ 4 + 1) ^ 4 * (1 + ℓ ^ 4) ^ 4 ≤ 5184 * ℓ ^ 32 := by
    have h1 : 2 * ℓ ^ 4 + 1 ≤ 3 * ℓ ^ 4 := by linarith
    have h2 : 1 + ℓ ^ 4 ≤ 2 * ℓ ^ 4 := by linarith
    calc 4 * (2 * ℓ ^ 4 + 1) ^ 4 * (1 + ℓ ^ 4) ^ 4 ≤ 4 * (3 * ℓ ^ 4) ^ 4 * (2 * ℓ ^ 4) ^ 4 := by
          gcongr
      _ = 5184 * ℓ ^ 32 := by ring
  have hx : α ^ (-(1 / 2 : ℝ) + 2 * ε') = α ^ ε' * α ^ (-(1 / 2 : ℝ) + ε') := by
    rw [← Real.rpow_add hα0]; ring_nf
  have hinv : α⁻¹ ≤ α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have hinv2 : α ^ ε' * α⁻¹ ≤ α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hα0]
    exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have hpos : 0 ≤ α ^ (-(1 / 2 : ℝ) + ε') := Real.rpow_nonneg hα0.le _
  have hpos2 : 0 ≤ α ^ (-(1 / 2 : ℝ) + 2 * ε') := Real.rpow_nonneg hα0.le _
  have hℓ0 : 0 ≤ ℓ := by linarith
  have t1 : 4 * (2 * ℓ ^ 4 + 1) ^ 4 * ((1 + ℓ ^ 4) ^ 4 * (C * α ^ (-(1 / 2 : ℝ) + ε') * ℓ ^ P + α⁻¹ * W))
      ≤ 5184 * (C * (ℓ ^ (32 + P) * α ^ (-(1 / 2 : ℝ) + ε')) + W * (ℓ ^ 32 * α⁻¹)) := by
    have : 0 ≤ C * α ^ (-(1 / 2 : ℝ) + ε') * ℓ ^ P + α⁻¹ * W := by positivity
    calc _ = (4 * (2 * ℓ ^ 4 + 1) ^ 4 * (1 + ℓ ^ 4) ^ 4) *
          (C * α ^ (-(1 / 2 : ℝ) + ε') * ℓ ^ P + α⁻¹ * W) := by ring
      _ ≤ (5184 * ℓ ^ 32) * (C * α ^ (-(1 / 2 : ℝ) + ε') * ℓ ^ P + α⁻¹ * W) := by gcongr
      _ = _ := by ring
  have t2 : C * (ℓ ^ (32 + P) * α ^ (-(1 / 2 : ℝ) + ε')) ≤ C * α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
    rw [hx]; gcongr
  have t3 : W * (ℓ ^ 32 * α⁻¹) ≤ W * α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
    gcongr
    exact (mul_le_mul_of_nonneg_right h32 (by positivity)).trans hinv2
  have t4 : Cν * Real.exp (-(ν * ℓ ^ 4 / 2)) * W ≤ Cν * W * α ^ (-(1 / 2 : ℝ) + 2 * ε') := by
    calc Cν * Real.exp (-(ν * ℓ ^ 4 / 2)) * W = Cν * W * Real.exp (-(ν * ℓ ^ 4 / 2)) := by ring
      _ ≤ Cν * W * α ^ (-(1 / 2 : ℝ) + 2 * ε') := by gcongr; exact hexp.trans hinv
  nlinarith

/-- `x²/2 ≤ eˣ` for `x ≥ 0`. -/
theorem sq_half_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx 2
  simpa [Nat.factorial] using h

/-- One entry of a kernel with `RowBound`. -/
theorem abs_le_of_rowBound {K : Kern} {ν W : ℝ} (hν : 0 ≤ ν) (h : Lib.OneStep.WRow K ν W) (e e' : Link ℤ) :
    |K e e'| ≤ W := by
  have h1 : |K e e'| ≤ Real.exp (ν * ldist e e') * |K e e'| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  exact h1.trans ((h e).1.le_tsum e' (fun _ _ => by positivity) |>.trans (h e).2)

variable {K : Construction N ε}

/-- **The large part (Step 4)**: from `TorusNear` to `‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C₁ α^{-1/2+ε₁}`. -/
theorem large_part (hKF : KForm.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) (hW : Weak.Stmt N ε K)
    (hDA : Data.PartA N ε K) {ε₁ : ℝ} (hε₁ : 0 < ε₁) {A₀ C : ℝ} {P : ℕ} (hC : 0 ≤ C)
    (hT : TorusNear K A₀ C (ε₁ / 2) P) :
    ∃ A₁ C₁ : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)), A₁ ≤ F.βs m →
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (C₁ * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) := by
  obtain ⟨η₀, ν₀, hη₀, hη₁, hν₀, hKF⟩ := hKF
  obtain ⟨c, Cf, hc, hFl⟩ := hFl η₀ ν₀ hη₀ hη₁ hν₀
  obtain ⟨ca, Aa, hca, hAa, hDA⟩ := hDA.2
  set ν := min ν₀ c with hνdef
  have hν : 0 < ν := lt_min hν₀ hc
  set κb := kappa N * Real.log K.b with hκb
  have hκb0 : 0 ≤ κb := by
    have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
    exact mul_nonneg (by unfold kappa; positivity) (Real.log_nonneg hb)
  set Wt := η₀⁻¹ with hWt
  set Wp := max Cf 0 with hWp
  set W := Wt + Wp + 2 * κb * Wt with hWdef
  have hWt0 : 0 ≤ Wt := by positivity
  have hWp0 : 0 ≤ Wp := le_max_right _ _
  have hW0 : 0 ≤ W := by positivity
  obtain ⟨B1, hB1, hlog1⟩ := log_pow_le_rpow (32 + P) (half_pos hε₁)
  obtain ⟨B2, hB2, hlog2⟩ := log_pow_le_rpow 32 (half_pos hε₁)
  obtain ⟨B3, hB3, hlog3⟩ := log_pow_le_rpow 4 one_pos
  set Cν := 24 * (2 / ν) ^ 4 * Real.exp (ν / 2) with hCν
  refine ⟨max (max (max A₀ Aa) (max B1 B2)) (max (max B3 (Real.exp (max 1 (2 / ν))))
    (max (4 / ca ^ 2 + 1) (4 / (ν * ca ^ 2) + 1))),
    5184 * (C + W) + Cν * W, fun F m hm1 hA => ?_⟩
  set α := F.βs m with hα
  have hA0 : A₀ ≤ α := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hA
  have hAa' : Aa ≤ α := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hA
  have hB1' : B1 ≤ α := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hA
  have hB2' : B2 ≤ α := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hA
  have hB3' : B3 ≤ α := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hA
  have hE' : Real.exp (max 1 (2 / ν)) ≤ α :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hA
  have hca' : 4 / ca ^ 2 + 1 ≤ α :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hA
  have hνca' : 4 / (ν * ca ^ 2) + 1 ≤ α :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hA
  have hα1 : 1 ≤ α := hB1.trans hB1'
  have hα0 : 0 < α := by linarith
  set ℓ := Real.log α with hℓ
  have hℓ1 : max 1 (2 / ν) ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hα0]; exact hE'
  have hℓ1' : 1 ≤ ℓ := (le_max_left _ _).trans hℓ1
  -- the side of the coarse torus
  obtain ⟨-, hL, hβ2⟩ := hDA F m hm1 hAa'
  set L := F.side (m + 1) with hLdef
  have hLα : 2 * α ≤ ((L : ℕ) : ℝ) := by
    have h1 := sq_half_le_exp (x := ca * α) (by positivity)
    have h2 : 2 * α ≤ (ca * α) ^ 2 / 2 := by
      have : 4 / ca ^ 2 ≤ α := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    linarith
  have hLexp : Real.exp (-(ν * ((L : ℕ) : ℝ) / 2)) ≤ α⁻¹ := by
    rw [← Real.exp_log hα0, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    have h1 := sq_half_le_exp (x := ca * α) (by positivity)
    have h2 : α ≤ ν * ((ca * α) ^ 2 / 2) / 2 := by
      have : 4 / (ν * ca ^ 2) ≤ α := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have h3 : Real.log α ≤ α := (Real.log_le_sub_one_of_pos hα0).trans (by linarith)
    have h4 : ν * ((ca * α) ^ 2 / 2) / 2 ≤ ν * ((L : ℕ) : ℝ) / 2 := by gcongr; linarith
    linarith
  -- kernels
  have hKm := hKF F m hm1.prev
  have hKm1 := hKF F (m + 1) hm1
  obtain ⟨hI, hII, -, -, -, hVI⟩ := hFl _ hKm.1
  have hRt : Lib.OneStep.WRow (F.Kt (m + 1) hm1) ν Wt :=
    Lib.OneStep.wrow_of_wnorm hWt0 (((@Lib.OneStep.wnorm_mono _ _ _ (min_le_left _ _))).trans hKm1.1.wnorm_le)
  have hRp : Lib.OneStep.WRow ((F.Kt m hm1.prev).prime K.params) ν Wp :=
    Lib.OneStep.wrow_of_wnorm hWp0 (((@Lib.OneStep.wnorm_mono _ _ _ (min_le_right _ _))).trans
      (hI.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hTt : (F.Kt (m + 1) hm1).TransInv := hKm1.1.transInv
  have hTp : ((F.Kt m hm1.prev).prime K.params).TransInv := hII.2.1.transInv
  obtain ⟨-, -, -, -, -, -, hprimeT, -⟩ := hVI (F.side (m + 1)) (F.side m) (F.side_succ hm1)
  -- the ratio
  obtain ⟨hlt, hle⟩ := hW F m hm1
  have hβ1pos : 0 < F.βs (m + 1) := by linarith
  set r := F.βs (m + 1) / α with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hα0]; exact hlt.le
  have hr2 : |1 - r| ≤ 2 * κb * α⁻¹ := by
    rw [abs_of_nonneg (by linarith), hr, one_sub_div hα0.ne', div_eq_mul_inv]
    gcongr
    linarith
  -- the near bound
  have hnear : ∀ e e' : Link ℤ, (ldist e e' : ℝ) ≤ ℓ ^ 4 →
      |(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e e'| ≤
        C * α ^ (-(1 / 2 : ℝ) + ε₁ / 2) * ℓ ^ P + α⁻¹ * W := by
    intro e e' hd
    have hd2 : 2 * ldist e e' ≤ (L : ℕ) := by
      have : (ldist e e' : ℝ) ≤ α := hd.trans ((hlog3 α hB3').trans (Real.rpow_one α).le)
      have : ((2 * ldist e e' : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hpd : (pdist (projLink L e).1 (projLink L e').1 : ℝ) ≤ ℓ ^ 4 :=
      (Nat.cast_le.2 (Lib.LatticeSym.pdist_proj_le L e.1 e'.1)).trans hd
    have h1 := hT F m hm1 hA0 (projLink L e) (projLink L e') hpd
    rw [hprimeT] at h1
    have h2 := Lib.Resolvent.perKern_approx hTp hν.le hRp L e e' hd2
    have h3 := Lib.Resolvent.perKern_approx hTt hν.le hRt L e e' hd2
    have h4 := abs_le_of_rowBound hν.le hRt e e'
    set a := F.Kt (m + 1) hm1 e e'
    set b := (F.Kt m hm1.prev).prime K.params e e'
    set pa := perKern L L (F.Kt (m + 1) hm1) (projLink L e) (projLink L e')
    set pb := perKern L L ((F.Kt m hm1.prev).prime K.params) (projLink L e) (projLink L e')
    have hsplit : (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e e' =
        (1 - r) * a - r * (pa - a) + (r * pa - pb) + (pb - b) := by
      show a - b = _; ring
    rw [hsplit]
    have e1 : |(1 - r) * a| ≤ 2 * κb * α⁻¹ * Wt := by
      rw [abs_mul]; exact mul_le_mul hr2 h4 (abs_nonneg _) (by positivity)
    have e2 : |r * (pa - a)| ≤ α⁻¹ * Wt := by
      rw [abs_mul, abs_of_nonneg hr0]
      calc r * |pa - a| ≤ 1 * (Real.exp (-(ν * (L : ℕ) / 2)) * Wt) :=
            mul_le_mul hr1 h3 (abs_nonneg _) zero_le_one
        _ ≤ α⁻¹ * Wt := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hLexp hWt0
    have e3 : |r * pa - pb| ≤ C * α ^ (-(1 / 2 : ℝ) + ε₁ / 2) * ℓ ^ P := by
      rw [abs_sub_comm]; exact h1
    have e4 : |pb - b| ≤ α⁻¹ * Wp := h2.trans (mul_le_mul_of_nonneg_right hLexp hWp0)
    calc |(1 - r) * a - r * (pa - a) + (r * pa - pb) + (pb - b)|
        ≤ |(1 - r) * a| + |r * (pa - a)| + |r * pa - pb| + |pb - b| := by
          have := abs_sub ((1 - r) * a) (r * (pa - a))
          have := abs_add_le ((1 - r) * a - r * (pa - a)) (r * pa - pb)
          have := abs_add_le ((1 - r) * a - r * (pa - a) + (r * pa - pb)) (pb - b)
          linarith
      _ ≤ 2 * κb * α⁻¹ * Wt + α⁻¹ * Wt + C * α ^ (-(1 / 2 : ℝ) + ε₁ / 2) * ℓ ^ P + α⁻¹ * Wp := by
          linarith
      _ = C * α ^ (-(1 / 2 : ℝ) + ε₁ / 2) * ℓ ^ P + α⁻¹ * W := by rw [hWdef]; ring
  have hF : ∀ e e', |(F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params) e e'| ≤
      |F.Kt (m + 1) hm1 e e'| + |(F.Kt m hm1.prev).prime K.params e e'| := fun e e' =>
    abs_sub _ _
  have hn := norm4_le_near_far _ _ _ hν hRt hRp hF (by positivity) (by positivity) hnear
  refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (-(ν * ℓ ^ 4 / 2)) ≤ α⁻¹ := by
    rw [← Real.exp_log hα0, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    have h2 : 2 / ν ≤ ℓ := (le_max_right _ _).trans hℓ1
    have h3 : ℓ ≤ ℓ ^ 3 := le_self_pow₀ hℓ1' (by norm_num)
    have h4 : 2 ≤ ℓ ^ 3 * ν := (div_le_iff₀ hν).1 (h2.trans h3)
    have h5 : ℓ * 2 ≤ ℓ * (ℓ ^ 3 * ν) := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : ν * ℓ ^ 4 / 2 = ℓ * (ℓ ^ 3 * ν) / 2 := by ring
    rw [neg_le_neg_iff, h6]
    linarith
  have hfin := final_real (P := P) (C := C) (W := W) (ν := ν) (Cν := Cν) hα1 hℓ1'
    (hlog1 α hB1') (hlog2 α hB2') hexp (half_pos hε₁) hC hW0 (by positivity)
  have hWp' : Wt + Wp ≤ W := le_add_of_nonneg_right (by positivity)
  have hext : 2 * (ε₁ / 2) = ε₁ := by ring
  rw [hext] at hfin
  refine le_trans ?_ hfin
  gcongr

/-- **Combination of the bounded and the large part.** -/
theorem combine {ε₁ C₂ A₁ C₁ : ℝ} (hC₂ : 0 ≤ C₂)
    (hB : ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤ ENNReal.ofReal C₂)
    (hL : ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)), A₁ ≤ F.βs m →
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (C₁ * F.βs m ^ (-(1 / 2 : ℝ) + ε₁))) :
    ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
      (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
        ENNReal.ofReal (C * F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) := by
  set x := -(1 / 2 : ℝ) + ε₁
  set A := max A₁ 3
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set k := min 1 (A ^ x)
  have hk : 0 < k := lt_min one_pos (Real.rpow_pos_of_pos hA _)
  refine ⟨max C₁ 0 + C₂ / k, fun F m hm1 => ?_⟩
  have h3 : 3 ≤ F.βs m := (F.adm m hm1.prev).three_le
  have hβ : 0 < F.βs m := by linarith
  have hpow : 0 ≤ F.βs m ^ x := Real.rpow_nonneg hβ.le _
  by_cases hβA : A₁ ≤ F.βs m
  · refine (hL F m hm1 hβA).trans (ENNReal.ofReal_le_ofReal ?_)
    have : C₁ ≤ max C₁ 0 + C₂ / k := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right this hpow
  · refine (hB F m hm1).trans (ENNReal.ofReal_le_ofReal ?_)
    push Not at hβA
    have hβA' : F.βs m ≤ A := le_max_of_le_left hβA.le
    have hkβ : k ≤ F.βs m ^ x := by
      by_cases hx : 0 ≤ x
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith) hx)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hβ hβA' (by linarith))
    have : C₂ ≤ C₂ / k * F.βs m ^ x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      exact mul_le_mul_of_nonneg_left hkβ hC₂
    calc C₂ ≤ C₂ / k * F.βs m ^ x := this
      _ ≤ (max C₁ 0 + C₂ / k) * F.βs m ^ x := by
        gcongr
        exact le_add_of_nonneg_left (le_max_right _ _)

end YMFlow.M1.Kcompare
