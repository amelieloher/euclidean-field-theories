module

public import YMFlow.M3.Proofs.Compositions.Moment
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.Taylor.Taylor08

/-!
# l.compositions, helper: the terms of order `0` and `1` of `J` times a lead

For `G_k(s',r)(w) = |s'| Φ_k(i', τ)(w)` (`i'` the direction of `s'`, `τ` the type of `r`), the term `(0,0,j)` of
`Ψ_j` is a series `tser` without `ℓ`, and the term `(1,0,k)` is one after `ℓ_u(w) = Σ_l u_l ℓ_{e_l}(w - u)`; their
cancellations come from the moments of `J⁰`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

variable {N : ℕ}

/-! ## Derivative bounds -/

theorem dbound_const_mul {e C R : ℝ} {Kp : ℕ → ℝ} {g : (Dir → ℝ) → ℝ} (hg : Lib.Resolvent.DBound e C R Kp g) {c : ℝ}
    (hc : |c| ≤ 1) : Lib.Resolvent.DBound e C R Kp (fun w => c * g w) := by
  refine ⟨contDiff_const.mul hg.1, fun q v => ?_⟩
  have e : (fun v => c * g v) = fun v => c • g v := rfl
  rw [e, iteratedFDeriv_const_smul_apply' (hg.1.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  have := hg.2 q v
  have := norm_nonneg (iteratedFDeriv ℝ q g v)
  nlinarith [abs_nonneg c]

theorem dbound_lin_mul {e C R : ℝ} {Kp : ℕ → ℝ} {g : (Dir → ℝ) → ℝ} (hg : Lib.Resolvent.DBound e C R Kp g) (l : Dir) :
    Lib.Resolvent.DBound (e + 1) C R (tA Kp) (fun v => lin (Pi.single l 1) v * g v) := by
  refine ⟨(contDiff_lin _).mul hg.1, fun q w => ?_⟩
  have hP : ∀ i, ‖iteratedFDeriv ℝ i (fun v => lin (Pi.single l 1) v) w‖ ≤ 2 ^ i * Lib.Series.Wt w ^ ((1 : ℝ) - i) := by
    intro i
    have := norm_iteratedFDeriv_linPow (Pi.single l 1) w 1 (by norm_num) i
    simp only [pow_one, Pi.norm_single, norm_one, mul_one, Nat.cast_one] at this
    exact this
  have := Lib.Taylor.leibniz_weight (contDiff_lin _) hg.1 w hP (fun i => hg.2 i w) q
  refine this.trans (le_of_eq ?_)
  simp only [tA]
  rw [show (1 : ℝ) + e - q = e + 1 - q by ring]

theorem lin_eq_sum (u v : Dir → ℝ) : lin u v = ∑ l, u l * lin (Pi.single l 1) v := by
  simp only [lin_apply, Fin.sum_univ_four, Pi.single_apply]
  simp [Fin.ext_iff]
  ring

theorem clm_apply_eq_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (Dir → ℝ) →L[ℝ] F)
    (u : Dir → ℝ) : L u = ∑ l, u l • L (Pi.single l 1) := by
  conv_lhs => rw [show u = ∑ l, u l • (Pi.single l (1 : ℝ) : Dir → ℝ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp only [map_smul]

/-! ## The setting -/

section Setting

variable (b : ℕ) (κ₀ κ' : JSpace)

/-- `G_k(s',r)(w) = |s'| Φ_k(i', τ(r))(w)`. -/
def Gof (Φ : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) :
    Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ :=
  fun k s' r γ β w => κ₀.len b s' * Φ k (κ₀.dir s') (κ'.typ b r) γ β w

end Setting

/-- The hypotheses on `J` and `Φ`. -/
structure GHyp (X : Lie N) (b : ℕ) (κ κ₀ : JSpace) (J : TKer N κ.Ty κ₀.Ty) (R C e0 CJ cJ : ℝ)
    (Kp : Fin 3 → ℕ → ℝ)
    (Φ : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : Prop where
  hb : 1 ≤ b
  hR : 2 ≤ R
  hC : 0 ≤ C
  hΦ : ∀ (k : Fin 3) o τ γ β, Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (Φ k o τ γ β)
  hKp : ∀ k q, 0 ≤ Kp k q
  hCJ : 0 ≤ CJ
  hcJ : 0 < cJ
  hJ : JDecay X b κ κ₀ J CJ cJ

section Terms

variable {X : Lie N} {b : ℕ} {κ κ₀ κ' : JSpace} {J : TKer N κ.Ty κ₀.Ty} {R C e0 CJ cJ : ℝ}
  {Kp : Fin 3 → ℕ → ℝ}
  {Φ : Fin 3 → Option Dir → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}

theorem GHyp.dbound_G (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (k : Fin 3) (s' : κ₀.Ty) (r : κ'.Ty)
    (γ β : LieIdx N) : Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (Gof b κ₀ κ' Φ k s' r γ β) :=
  dbound_const_mul (H.hΦ k _ _ γ β) (by
    rw [abs_of_nonneg (Lib.Resolvent.len_nonneg κ₀ s')]; exact Lib.Resolvent.len_le_one κ₀ H.hb s')

/-- The displacements `x - y`. -/
def uu (b : ℕ) (κ κ₀ : JSpace) (s : κ.Ty) : κ₀.Ty → Dir → ℝ := fun p => (κ.sites b).pos s - (κ₀.sites b).pos p

/-! ### The term `(0,0,j)` -/

theorem t00_eq (j : Fin 3) (s : κ.Ty) (r : κ'.Ty) (α β : LieIdx N) :
    (fun w => ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) 0 0 j γ s r α β w) =
      tser (fun γ p => J 0 s p α γ * κ₀.len b p) (uu b κ κ₀ s)
        (fun γ p => Φ j (κ₀.dir p) (κ'.typ b r) γ β) := by
  funext w
  simp only [trm, tser, termFn, cfJ, Fin.val_zero, fc_zero, Am_zero, Matrix.one_mul, Gof, uu, pow_zero]
  refine Finset.sum_congr rfl fun γ _ => tsum_congr fun p => ?_
  ring

theorem GHyp.ser00 (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (j : Fin 3) (s : κ.Ty) (τ : Bool × Pt ℤ × Option Dir)
    (α β : LieIdx N) :
    SerHyp (e0 + 2 * (j : ℕ)) C R CJ cJ (Kp j) (fun γ p => J 0 s p α γ * κ₀.len b p) (uu b κ κ₀ s)
      (fun γ p => Φ j (κ₀.dir p) τ γ β) (KcW κ₀ H.hb H.hcJ) where
  hR := H.hR
  hC := H.hC
  hg := fun γ p => H.hΦ j _ τ γ β
  hKp := H.hKp j
  hK₀ := H.hCJ
  hc := fun γ p => by
    have h1 := H.hJ 0 (by norm_num) s p α γ
    rw [fc_zero] at h1
    rw [abs_mul, abs_of_nonneg (Lib.Resolvent.len_nonneg κ₀ p)]
    have := Lib.Resolvent.len_le_one κ₀ H.hb p
    have := abs_nonneg (J 0 s p α γ)
    calc |J 0 s p α γ| * κ₀.len b p ≤ |J 0 s p α γ| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h1
  hcount := fun M => KcW_spec κ₀ H.hb H.hcJ M ((κ.sites b).pos s)

/-- The moments for the cancellation of first order. -/
theorem GHyp.hk00A (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (hK : ConstMom b J) (j : Fin 3) (s : κ.Ty)
    (τ : Bool × Pt ℤ × Option Dir) (α β : LieIdx N) (q : ℕ) (w : Dir → ℝ) (v : Fin q → Dir → ℝ) :
    ∑ γ, ∑' p, J 0 s p α γ * κ₀.len b p * iteratedFDeriv ℝ q (Φ j (κ₀.dir p) τ γ β) w v = 0 := by
  rw [← Summable.tsum_finsetSum fun γ _ => (H.ser00 j s τ α β).summable_at γ q w v]
  have := (hK (fun o γ => iteratedFDeriv ℝ q (Φ j o τ γ β) w v) s α).2
  rw [← this]
  refine tsum_congr fun p => Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- The moments for the cancellation of second order. -/
theorem GHyp.hk00B (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) {ρ : ℝ} (hK : AffMom b J ρ) (j : Fin 3) (s : κ.Ty)
    (τ : Bool × Pt ℤ × Option Dir) (α β : LieIdx N) (q : ℕ) (w : Dir → ℝ) (v : Fin q → Dir → ℝ) :
    ∑ γ, ∑' p, J 0 s p α γ * κ₀.len b p * (iteratedFDeriv ℝ q (Φ j (κ₀.dir p) τ γ β) w v -
      fderiv ℝ (iteratedFDeriv ℝ q (Φ j (κ₀.dir p) τ γ β)) w (uu b κ κ₀ s p) v) =
      iteratedFDeriv ℝ q (fun w => ρ * κ.len b s * Φ j (κ.dir s) τ α β w) w v := by
  have H0 := H.ser00 j s τ α β
  rw [← Summable.tsum_finsetSum fun γ _ => ((H0.summable_at γ q w v).sub (H0.summable_at' γ q w v)).congr
    fun p => by simp only [mul_sub]]
  set φ : Option Dir → LieIdx N → ℝ := fun o γ => iteratedFDeriv ℝ q (Φ j o τ γ β) w v
  set ψ : Dir → Option Dir → LieIdx N → ℝ := fun l o γ =>
    fderiv ℝ (iteratedFDeriv ℝ q (Φ j o τ γ β)) w (Pi.single l 1) v
  have := (hK (fun o γ => φ o γ - ∑ l, (κ.sites b).pos s l * ψ l o γ) ψ s α).2
  have e1 : ∀ o γ, φ o γ - ∑ l, (κ.sites b).pos s l * ψ l o γ + ∑ l, (κ.sites b).pos s l * ψ l o γ = φ o γ :=
    fun o γ => by ring
  rw [e1] at this
  have e2 : iteratedFDeriv ℝ q (fun w => ρ * κ.len b s * Φ j (κ.dir s) τ α β w) w v =
      ρ * (κ.len b s * φ (κ.dir s) α) := by
    have e : (fun w => ρ * κ.len b s * Φ j (κ.dir s) τ α β w) = fun w => (ρ * κ.len b s) • Φ j (κ.dir s) τ α β w :=
      rfl
    rw [e, iteratedFDeriv_const_smul_apply' (((H.hΦ j _ τ α β).1).contDiffAt.of_le (by exact_mod_cast le_top)),
      _root_.smul_apply, smul_eq_mul]
    ring
  rw [e2, ← this]
  refine tsum_congr fun p => Finset.sum_congr rfl fun γ _ => ?_
  have e3 : fderiv ℝ (iteratedFDeriv ℝ q (Φ j (κ₀.dir p) τ γ β)) w (uu b κ κ₀ s p) v =
      ∑ l, ((κ.sites b).pos s l - (κ₀.sites b).pos p l) * ψ l (κ₀.dir p) γ := by
    rw [clm_apply_eq_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    rfl
  rw [e3]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### The term `(1,0,k)` -/

/-- The constant of `(1 + r) e^{-cr} ≤ K e^{-cr/2}`. -/
def KA {cJ : ℝ} (hcJ : 0 < cJ) : ℝ := Classical.choose (Lib.Series.exp_absorb hcJ 1)

theorem KA_spec {cJ : ℝ} (hcJ : 0 < cJ) : 0 ≤ KA hcJ ∧ ∀ r : ℝ, 0 ≤ r →
    (1 + r) ^ (1 : ℝ) * Real.exp (-(cJ * r)) ≤ KA hcJ * Real.exp (-(cJ / 2 * r)) :=
  Classical.choose_spec (Lib.Series.exp_absorb hcJ 1)

variable (X b κ κ₀ J) in
/-- The coefficients `(A_1 J⁰)_{αγ} |s'| u_l`. -/
def c10 (s : κ.Ty) (α : LieIdx N) : LieIdx N × Dir → κ₀.Ty → ℝ :=
  fun x p => cfJ X b κ κ₀ J 1 0 s p α x.1 * κ₀.len b p * uu b κ κ₀ s p x.2

variable (κ₀ Φ) in
/-- The functions `ℓ_{e_l} Φ_k`. -/
def g10 (k : Fin 3) (τ : Bool × Pt ℤ × Option Dir) (β : LieIdx N) : LieIdx N × Dir → κ₀.Ty → (Dir → ℝ) → ℝ :=
  fun x p v => lin (Pi.single x.2 1) v * Φ k (κ₀.dir p) τ x.1 β v

theorem GHyp.ser10 (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (k : Fin 3) (s : κ.Ty) (τ : Bool × Pt ℤ × Option Dir)
    (α β : LieIdx N) :
    SerHyp (e0 + 2 * (k : ℕ) + 1) C R (mx (Lib.Misc.Am X 1) * CJ * KA H.hcJ) (cJ / 2) (tA (Kp k)) (c10 X b κ κ₀ J s α)
      (uu b κ κ₀ s) (g10 κ₀ Φ k τ β) (KcW κ₀ H.hb (half_pos H.hcJ)) where
  hR := H.hR
  hC := H.hC
  hg := fun x p => dbound_lin_mul (H.hΦ k _ τ x.1 β) x.2
  hKp := fun q => Finset.sum_nonneg fun i _ => by have := H.hKp k (q - i); positivity
  hK₀ := by have := (KA_spec H.hcJ).1; have := mx_nonneg (Lib.Misc.Am X 1); have := H.hCJ; positivity
  hc := fun x p => by
    have h1 : |cfJ X b κ κ₀ J 1 0 s p α x.1| ≤ mx (Lib.Misc.Am X 1) * CJ * Real.exp (-(cJ * ‖uu b κ κ₀ s p‖)) :=
      abs_cJ_le H.hCJ H.hJ 1 0 s p α x.1
    have h2 := (KA_spec H.hcJ).2 ‖uu b κ κ₀ s p‖ (norm_nonneg _)
    rw [Real.rpow_one] at h2
    have h3 : |uu b κ κ₀ s p x.2| ≤ 1 + ‖uu b κ κ₀ s p‖ := (Lib.Taylor.abs_coord_le_Compositions _ _).trans (by linarith)
    have h4 : |κ₀.len b p| ≤ 1 := by rw [abs_of_nonneg (Lib.Resolvent.len_nonneg κ₀ p)]; exact Lib.Resolvent.len_le_one κ₀ H.hb p
    have := mx_nonneg (Lib.Misc.Am X 1)
    have := H.hCJ
    have h5 : 0 ≤ mx (Lib.Misc.Am X 1) * CJ * Real.exp (-(cJ * ‖uu b κ κ₀ s p‖)) := by positivity
    simp only [c10]
    rw [abs_mul, abs_mul]
    calc |cfJ X b κ κ₀ J 1 0 s p α x.1| * |κ₀.len b p| * |uu b κ κ₀ s p x.2|
        ≤ mx (Lib.Misc.Am X 1) * CJ * Real.exp (-(cJ * ‖uu b κ κ₀ s p‖)) * 1 * (1 + ‖uu b κ κ₀ s p‖) := by
          gcongr
      _ = mx (Lib.Misc.Am X 1) * CJ * ((1 + ‖uu b κ κ₀ s p‖) * Real.exp (-(cJ * ‖uu b κ κ₀ s p‖))) := by ring
      _ ≤ mx (Lib.Misc.Am X 1) * CJ * (KA H.hcJ * Real.exp (-(cJ / 2 * ‖uu b κ κ₀ s p‖))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  hcount := fun M => KcW_spec κ₀ H.hb (half_pos H.hcJ) M ((κ.sites b).pos s)

theorem GHyp.t10_eq (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) (k : Fin 3) (s : κ.Ty) (r : κ'.Ty)
    (α β : LieIdx N) :
    (fun w => ∑ γ, trm X b κ κ₀ κ' J (Gof b κ₀ κ' Φ) 1 0 k γ s r α β w) =
      tser (c10 X b κ κ₀ J s α) (uu b κ κ₀ s) (g10 κ₀ Φ k (κ'.typ b r) β) := by
  funext w
  have H1 := H.ser10 k s (κ'.typ b r) α β
  simp only [tser]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hs : ∀ l : Dir, Summable fun p => termFn (c10 X b κ κ₀ J s α (γ, l) p) (uu b κ κ₀ s p) 0
      (g10 κ₀ Φ k (κ'.typ b r) β (γ, l) p) w := fun l =>
    (H1.summable_shift (γ, l) 0 w Fin.elim0).congr fun p => by
      simp only [termFn, iteratedFDeriv_zero_apply, pow_zero, one_mul]
  rw [← Summable.tsum_finsetSum fun l _ => hs l]
  simp only [trm]
  refine tsum_congr fun p => ?_
  simp only [termFn, Fin.val_one, pow_one, pow_zero, one_mul, Gof, c10, g10, uu]
  rw [← lin_sub_self ((κ.sites b).pos s - (κ₀.sites b).pos p) w,
    lin_eq_sum ((κ.sites b).pos s - (κ₀.sites b).pos p) (w - ((κ.sites b).pos s - (κ₀.sites b).pos p)),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The moments for the term `(1,0,k)`. -/
theorem GHyp.hk10 (H : GHyp X b κ κ₀ J R C e0 CJ cJ Kp Φ) {ρ : ℝ} (hK : AffMom b J ρ) (k : Fin 3) (s : κ.Ty)
    (τ : Bool × Pt ℤ × Option Dir) (α β : LieIdx N) (q : ℕ) (w : Dir → ℝ) (v : Fin q → Dir → ℝ) :
    ∑ x, ∑' p, c10 X b κ κ₀ J s α x p * iteratedFDeriv ℝ q (g10 κ₀ Φ k τ β x p) w v = 0 := by
  have H1 := H.ser10 k s τ α β
  rw [← Summable.tsum_finsetSum fun x _ => H1.summable_at x q w v]
  set Θ : Dir → Option Dir → LieIdx N → ℝ := fun l o γ =>
    iteratedFDeriv ℝ q (fun v => lin (Pi.single l 1) v * Φ k o τ γ β v) w v with hΘ
  set φ : Option Dir → LieIdx N → ℝ := fun o γ => ∑ l, (κ.sites b).pos s l * Θ l o γ with hφ
  set ψ : Dir → Option Dir → LieIdx N → ℝ := fun l o γ => -Θ l o γ with hψ
  have hY := fun δ => hK φ ψ s δ
  have ex : ∀ (p : κ₀.Ty) o γ, φ o γ + ∑ l, (κ₀.sites b).pos p l * ψ l o γ =
      ∑ l, ((κ.sites b).pos s l - (κ₀.sites b).pos p l) * Θ l o γ := by
    intro p o γ
    simp only [hφ, hψ, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    ring
  have e1 : ∀ p, ∑ x, c10 X b κ κ₀ J s α x p * iteratedFDeriv ℝ q (g10 κ₀ Φ k τ β x p) w v =
      ∑ δ, Lib.Misc.Am X 1 α δ * ∑ γ, J 0 s p δ γ * (κ₀.len b p * (φ (κ₀.dir p) γ +
        ∑ l, (κ₀.sites b).pos p l * ψ l (κ₀.dir p) γ)) := by
    intro p
    simp only [ex]
    set f : LieIdx N → LieIdx N → Dir → ℝ := fun δ γ l => Lib.Misc.Am X 1 α δ * J 0 s p δ γ * κ₀.len b p *
      ((κ.sites b).pos s l - (κ₀.sites b).pos p l) * Θ l (κ₀.dir p) γ with hf
    calc ∑ x, c10 X b κ κ₀ J s α x p * iteratedFDeriv ℝ q (g10 κ₀ Φ k τ β x p) w v
        = ∑ γ, ∑ l, ∑ δ, f δ γ l := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [c10, cfJ, Matrix.mul_apply, Fin.val_zero, Fin.val_one, fc_zero, uu, Pi.sub_apply, hf, hΘ,
            Finset.sum_mul]
          rfl
      _ = ∑ γ, ∑ δ, ∑ l, f δ γ l := Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ δ, ∑ γ, ∑ l, f δ γ l := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          simp only [hf, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  rw [tsum_congr e1, Summable.tsum_finsetSum fun δ _ => (hY δ).1.mul_left _]
  refine Finset.sum_eq_zero fun δ _ => ?_
  rw [tsum_mul_left, (hY δ).2]
  have e2 : φ (κ.dir s) δ + ∑ l, (κ.sites b).pos s l * ψ l (κ.dir s) δ = 0 := by
    simp only [hφ, hψ, mul_neg, Finset.sum_neg_distrib]
    ring
  rw [e2]
  ring

end Terms

end YMFlow.M3.Proofs.Compositions
