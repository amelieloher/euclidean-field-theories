module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Proofs.Lift.Lat
import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Critical.Critical11
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc08

/-!
# Lift (iii): the decay of `J_{m,j}` (helper of Lift)

From `|J_m(e,f)| ≤ C₀ e^{-c₀|e-bf|}` (Statement 4.14) to `|J_{m,j}(e,f)| ≤ C^j e^{-c|e-ℓ_jf|/ℓ_j}`
with `c = c₀/2`, `C = C₀ S + 1`, `S = Σ_g e^{-(c₀/2)|g|}`: each convolution uses one summable row.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow

/-- The bound (iii) of Statement 4.16. -/
def Bd (b : ℕ) (c C : ℝ) (j : ℕ) (e f : Link ℤ) : ℝ :=
  C ^ j * Real.exp (-(c * (pdist e.1 (coarseZ (b ^ j) f.1) : ℝ) / (b : ℝ) ^ j))

theorem Bd_nonneg (b : ℕ) (c C : ℝ) (hC : 0 ≤ C) (j : ℕ) (e f : Link ℤ) : 0 ≤ Bd b c C j e f :=
  mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le

theorem Bd_zero_ge (b : ℕ) (c C : ℝ) (e f : Link ℤ) :
    (Kern.idK e f) ≤ Bd b c C 0 e f := by
  unfold Bd Kern.idK
  by_cases h : e = f
  · subst h
    have : pdist e.1 e.1 = 0 := by
      have := Lib.Critical.pdist_sub_zero e.1 e.1
      rw [this, sub_self]
      unfold pdist
      simp [CoordAbs.cabs]
    simp [Lib.Misc.coarseZ_one, this]
  · simp only [h, if_false]
    exact (mul_nonneg (by simp) (Real.exp_pos _).le)

/-- One convolution: the sum of absolute values. -/
theorem decay_step (b : ℕ) (hb : 1 ≤ b) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (J J' : Kern) (C : ℝ) (hC : C₀ * ∑' g : Link ℤ, Real.exp (-(c₀ / 2 * (pdist g.1 0 : ℝ))) ≤ C)
    (hJ' : ∀ g f : Link ℤ, |J' g f| ≤ C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ b f.1) : ℝ))))
    (j : ℕ) (hj : ∀ e g : Link ℤ, |J e g| ≤ Bd b (c₀ / 2) C j e g) (e f : Link ℤ) :
    Summable (fun g => |J e g * J' g f|) ∧
      ∑' g, |J e g * J' g f| ≤ Bd b (c₀ / 2) C (j + 1) e f := by
  have hCnn : 0 ≤ C := le_trans (mul_nonneg hC₀ (tsum_nonneg fun _ => (Real.exp_pos _).le)) hC
  set c := c₀ / 2 with hc
  have hcpos : 0 < c := by positivity
  set L : ℝ := (b : ℝ) ^ j with hL
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL1 : 1 ≤ L := one_le_pow₀ hb1
  have hLpos : 0 < L := by linarith
  set E : ℝ := Real.exp (-(c * (pdist e.1 (coarseZ (b ^ (j + 1)) f.1) : ℝ) / (b : ℝ) ^ (j + 1))) with hE
  set S : ℝ := ∑' g : Link ℤ, Real.exp (-(c₀ / 2 * (pdist g.1 0 : ℝ))) with hS
  have hpt : ∀ g : Link ℤ, |J e g * J' g f| ≤
      C ^ j * C₀ * E * Real.exp (-(c₀ / 2 * (pdist g.1 (coarseZ b f.1) : ℝ))) := by
    intro g
    rw [abs_mul]
    have h1 := mul_le_mul (hj e g) (hJ' g f) (abs_nonneg _) (Bd_nonneg b c C hCnn j e g)
    refine h1.trans ?_
    unfold Bd
    set x : ℝ := (pdist e.1 (coarseZ (b ^ j) g.1) : ℝ) with hx
    set y : ℝ := (pdist g.1 (coarseZ b f.1) : ℝ) with hy
    set D : ℝ := (pdist e.1 (coarseZ (b ^ (j + 1)) f.1) : ℝ) with hD
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have hy0 : 0 ≤ y := Nat.cast_nonneg _
    have hDle : D ≤ x + L * y := by
      have h2 := Lib.LatticeSym.pdist_triangle e.1 (coarseZ (b ^ j) g.1) (coarseZ (b ^ (j + 1)) f.1)
      have h3 := pdist_coarseZ_le (b ^ j) g.1 (coarseZ b f.1)
      rw [← coarseZ_pow_succ] at h3
      have h4 : pdist e.1 (coarseZ (b ^ (j + 1)) f.1) ≤
          pdist e.1 (coarseZ (b ^ j) g.1) + b ^ j * pdist g.1 (coarseZ b f.1) := h2.trans (by omega)
      rw [hD, hx, hL, hy]
      exact_mod_cast h4
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have key : c * D / (b : ℝ) ^ (j + 1) + c₀ / 2 * y ≤ c * x / L + c₀ * y := by
      have hb' : (b : ℝ) ^ (j + 1) = L * b := by rw [hL, pow_succ]
      rw [hb']
      have e1 : c * D / (L * b) ≤ c * (x + L * y) / (L * b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDle hcpos.le) (by positivity)
      have e2 : c * (x + L * y) / (L * b) = c * x / (L * b) + c * y / b := by
        field_simp
      have e3 : c * x / (L * b) ≤ c * x / L :=
        div_le_div_of_nonneg_left (by positivity) hLpos (by nlinarith)
      have e4 : c * y / b ≤ c * y := div_le_self (by positivity) hb1
      have e5 : c₀ / 2 * y + c * y = c₀ * y := by rw [hc]; ring
      linarith
    calc C ^ j * Real.exp (-(c * x / L)) * (C₀ * Real.exp (-(c₀ * y)))
        = C ^ j * C₀ * Real.exp (-(c * x / L) + -(c₀ * y)) := by rw [Real.exp_add]; ring
      _ ≤ C ^ j * C₀ * Real.exp (-(c * D / (b : ℝ) ^ (j + 1)) + -(c₀ / 2 * y)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (pow_nonneg hCnn _) hC₀)
          linarith
      _ = C ^ j * C₀ * E * Real.exp (-(c₀ / 2 * y)) := by
          rw [Real.exp_add, hE]; ring
  have hsum : Summable fun g : Link ℤ =>
      C ^ j * C₀ * E * Real.exp (-(c₀ / 2 * (pdist g.1 (coarseZ b f.1) : ℝ))) :=
    (Lib.Critical.summable_exp_link (by positivity : 0 < c₀ / 2) (coarseZ b f.1)).mul_left _
  have hsm : Summable fun g => |J e g * J' g f| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hsum
  refine ⟨hsm, ?_⟩
  calc ∑' g, |J e g * J' g f|
      ≤ ∑' g : Link ℤ, C ^ j * C₀ * E * Real.exp (-(c₀ / 2 * (pdist g.1 (coarseZ b f.1) : ℝ))) :=
        hsm.tsum_le_tsum hpt hsum
    _ = C ^ j * C₀ * E * S := by
        rw [tsum_mul_left, Lib.Critical.tsum_exp_link_shift]
    _ ≤ C ^ j * C * E := by
        have hE0 : 0 ≤ E := (Real.exp_pos _).le
        have : C₀ * S ≤ C := hC
        calc C ^ j * C₀ * E * S = C ^ j * E * (C₀ * S) := by ring
          _ ≤ C ^ j * E * C := mul_le_mul_of_nonneg_left this (by positivity)
          _ = C ^ j * C * E := by ring
    _ = Bd b c C (j + 1) e f := by unfold Bd; rw [pow_succ, hE]

/-- The absolute decay of `J_{m,j}` with the constant `C` which works for every `m`. -/
theorem jmulti_decay (p : BlockParams) (hb : 1 ≤ p.b) (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (C : ℝ) (hC : C₀ * ∑' g : Link ℤ, Real.exp (-(c₀ / 2 * (pdist g.1 0 : ℝ))) ≤ C)
    (hJ : ∀ m (g f : Link ℤ), |Jseq p m g f| ≤
      C₀ * Real.exp (-(c₀ * (pdist g.1 (coarseZ p.b f.1) : ℝ)))) (m : ℕ) :
    ∀ j e f, |Jmulti p m j e f| ≤ Bd p.b (c₀ / 2) C j e f ∧
      Summable (fun g => |Jmulti p m j e g * Jseq p (m + j) g f|) ∧
      ∑' g, |Jmulti p m j e g * Jseq p (m + j) g f| ≤ Bd p.b (c₀ / 2) C (j + 1) e f := by
  intro j
  induction j with
  | zero =>
    intro e f
    have h0 : |Jmulti p m 0 e f| ≤ Bd p.b (c₀ / 2) C 0 e f := by
      have : |Jmulti p m 0 e f| = Kern.idK e f := by
        simp only [Jmulti, Kern.idK]; split_ifs <;> simp
      rw [this]; exact Bd_zero_ge _ _ _ e f
    refine ⟨h0, ?_⟩
    exact decay_step p.b hb c₀ C₀ hc₀ hC₀ _ _ C hC (hJ m) 0 (fun e g => (by
      have : |Jmulti p m 0 e g| = Kern.idK e g := by
        simp only [Jmulti, Kern.idK]; split_ifs <;> simp
      rw [this]; exact Bd_zero_ge _ _ _ e g)) e f
  | succ j ih =>
    intro e f
    have hj : ∀ e g : Link ℤ, |Jmulti p m j e g| ≤ Bd p.b (c₀ / 2) C j e g := fun e g => (ih e g).1
    have hs := decay_step p.b hb c₀ C₀ hc₀ hC₀ (Jmulti p m j) (Jseq p (m + j)) C hC (hJ (m + j)) j hj
    have hnext : ∀ e g : Link ℤ, |Jmulti p m (j + 1) e g| ≤ Bd p.b (c₀ / 2) C (j + 1) e g := by
      intro e g
      have := decay_step p.b hb c₀ C₀ hc₀ hC₀ (Jmulti p m j) (Jseq p (m + j)) C hC (hJ (m + j)) j hj e g
      have e1 : Jmulti p m (j + 1) e g = ∑' h, Jmulti p m j e h * Jseq p (m + j) h g := rfl
      rw [e1]
      calc |∑' h, Jmulti p m j e h * Jseq p (m + j) h g|
          ≤ ∑' h, |Jmulti p m j e h * Jseq p (m + j) h g| := by
            have := norm_tsum_le_tsum_norm (f := fun h => Jmulti p m j e h * Jseq p (m + j) h g)
              (by simpa [Real.norm_eq_abs] using this.1)
            simpa [Real.norm_eq_abs] using this
        _ ≤ _ := this.2
    refine ⟨hnext e f, ?_⟩
    exact decay_step p.b hb c₀ C₀ hc₀ hC₀ (Jmulti p m (j + 1)) (Jseq p (m + (j + 1))) C hC
      (hJ (m + (j + 1))) (j + 1) hnext e f

end YMFlow.M1.Lift

end
