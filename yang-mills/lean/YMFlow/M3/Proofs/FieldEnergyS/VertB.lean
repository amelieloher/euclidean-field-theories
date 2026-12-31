module

public import YMFlow.M3.Proofs.FieldEnergyS.VertP
public import YMFlow.M3.Proofs.FieldEnergyS.Clause1G
public import YMFlow.M3.Proofs.FieldEnergyS.TreeInv

/-!
# l.fieldenergy, clause 1: the bounds `VB` of the vertices of `Φ`, `W_{∞,1}`, `W_{∞,2}`

`|[tⁿ] ∂_{e_1..e_d} Φ(Ũ^{(t)}, U^{(t)})| ≤ C Π‖Y_r‖ (1 + |e_0|)^{2n+4} e^{-c/(2d²) Σ|e_r - e_{r'}|}` (`tc_phi_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

open YMFlow.Lib.Taylor

section Phi

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- The line of a coarse term in the box of `e`. -/
theorem norm_wLine_le (hX : ‖X‖ = 1) (e f : Link ℤ) (hf : f ∈ Fbox e (K.R₀ * K.b))
    (he : ((e.1 - coarseZ K.b f.1, e.2) : Link ℤ) ∈ YMFlow.Lib.Taylor.XB K) :
    ‖YMFlow.Lib.Critical.wLine K X f‖ ≤ (1 + ((K.R₀ * K.b : ℕ) : ℝ)) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ)) *
      (1 + (pdist e.1 0 : ℝ)) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hs := abs_sA_le e (K.R₀ * K.b) f hf
  have hr := norm_rB_aT_le K.b hb X hX (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e he
  have hd0 : (0 : ℝ) ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ ((K.R₀ * K.b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ) := Nat.cast_nonneg _
  generalize ((K.R₀ * K.b : ℕ) : ℝ) = R at *
  generalize (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ) = D at *
  generalize (pdist e.1 0 : ℝ) = x at *
  unfold YMFlow.Lib.Critical.wLine
  rw [Prod.norm_def, Real.norm_eq_abs]
  have hRD : 0 ≤ R * D := mul_nonneg hR0 hD0
  have hRx : 0 ≤ R * x := mul_nonneg hR0 hd0
  have hDx : 0 ≤ D * x := mul_nonneg hD0 hd0
  have hRDx : 0 ≤ R * D * x := mul_nonneg hRD hd0
  refine max_le (hs.trans ?_) (hr.trans ?_) <;> nlinarith

theorem vlE_le_ball {d : ℕ} (es : Fin d → Link ℤ) (p : Pt ℤ) (R : ℕ)
    (h : ∀ r, (((es r).1 - p, (es r).2) : Link ℤ) ∈ ballLinks R) : YMFlow.Lib.Critical.vlE es ≤ (d : ℝ) ^ 2 * (2 * R) := by
  unfold YMFlow.Lib.Critical.vlE
  calc ∑ r, ∑ r', (pdist (es r).1 (es r').1 : ℝ) ≤ ∑ _r : Fin d, ∑ _r' : Fin d, (2 * R : ℝ) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => by
          exact_mod_cast pdist_le_of_ball (es r) (es r') p R (h r) (h r')
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The constant of one coarse term. -/
def CR (d n : ℕ) (a : ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * YMFlow.Lib.Critical.Cd K X d n *
    ((1 + ((K.R₀ * K.b : ℕ) : ℝ)) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ))) ^ n *
    Real.exp (a * ((d : ℝ) ^ 2 * (2 * ((K.R₀ * K.b : ℕ) : ℝ))))

theorem CR_nonneg (d n : ℕ) (a : ℝ) : 0 ≤ CR K X d n a := by
  have := YMFlow.Lib.Critical.Cd_nonneg K X d n
  unfold CR; positivity

/-- The arithmetic of `abs_tc_rTerm_le'`. -/
theorem tcr_arith {F C P Q L M x D E : ℝ} {n : ℕ} (hF : 0 ≤ F) (hC : 0 ≤ C) (hPQ : P ≤ Q) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hLM : L ≤ M * x) (hDE : 1 ≤ D * E) :
    F * (C * P * L ^ n) ≤ F * C * M ^ n * D * Q * x ^ n * E := by
  have hw := pow_le_pow_left₀ hL hLM n
  rw [mul_pow] at hw
  have hM : 0 ≤ M ^ n * x ^ n := (pow_nonneg hL n).trans hw
  have hQ := hP.trans hPQ
  have h1 : C * P * L ^ n ≤ C * Q * (M ^ n * x ^ n) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPQ hC) hw (pow_nonneg hL n) (mul_nonneg hC hQ)
  have h2 : 0 ≤ F * (C * Q * (M ^ n * x ^ n)) := mul_nonneg hF (mul_nonneg (mul_nonneg hC hQ) hM)
  calc _ ≤ F * (C * Q * (M ^ n * x ^ n)) := mul_le_mul_of_nonneg_left h1 hF
    _ ≤ F * (C * Q * (M ^ n * x ^ n)) * (D * E) := le_mul_of_one_le_right h2 hDE
    _ = _ := by ring

/-- One coarse term with the decay in the length. -/
theorem abs_tc_rTerm_le' (hX : ‖X‖ = 1) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (f : Link ℤ) (hf : f ∈ Fbox (es r₀) (K.R₀ * K.b)) :
    |taylorCoeff n fun t => YMFlow.Lib.Critical.rTerm K (magField X t) (magTilde K.b X t) es Ys f| ≤
      CR K X d n a * (∏ r, ‖Ys r‖) * (1 + (pdist (es r₀).1 0 : ℝ)) ^ n * Real.exp (-(a * YMFlow.Lib.Critical.vlE es)) := by
  have hPY : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hC := YMFlow.Lib.Critical.Cd_nonneg K X d n
  refine (YMFlow.Lib.Critical.abs_tc_rTerm_le K X es Ys f n).trans ?_
  by_cases hin : ∀ r, (((es r).1 - coarseZ K.b f.1, (es r).2) : Link ℤ) ∈ YMFlow.Lib.Taylor.XB K
  · have hv := vlE_le_ball es (coarseZ K.b f.1) (K.R₀ * K.b) hin
    have hw := norm_wLine_le K X hX (es r₀) f hf (hin r₀)
    have hP := prod_βv_le K es Ys f
    have hP0 : 0 ≤ ∏ r, ‖YMFlow.Lib.Critical.βv K es Ys f r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hF : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := by positivity
    have hw0 := norm_nonneg (YMFlow.Lib.Critical.wLine K X f)
    unfold CR
    generalize ((K.R₀ * K.b : ℕ) : ℝ) = R at *
    generalize (1 + R) * (4 + 3 * (dOrigin (YMFlow.Lib.Taylor.XB K) : ℝ)) = M at *
    generalize ‖YMFlow.Lib.Critical.wLine K X f‖ = L at *
    generalize ∏ r, ‖YMFlow.Lib.Critical.βv K es Ys f r‖ = P at *
    generalize YMFlow.Lib.Critical.Cd K X d n = Cc at *
    generalize (n.factorial : ℝ)⁻¹ = F at *
    generalize YMFlow.Lib.Critical.vlE es = v at *
    have hE : 1 ≤ Real.exp (a * ((d : ℝ) ^ 2 * (2 * R))) * Real.exp (-(a * v)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by have := mul_le_mul_of_nonneg_left hv ha; linarith)
    exact tcr_arith hF hC hP hP0 hw0 hw hE
  · push Not at hin
    obtain ⟨r, hr⟩ := hin
    rw [prod_βv_eq_zero K es Ys f hr, mul_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (CR_nonneg K X d n a) hPY)
      (pow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) n)) (Real.exp_pos _).le

/-- The number of the boxes. -/
theorem card_Fbox_le (e : Link ℤ) (R : ℕ) :
    ((Fbox e R).card : ℝ) ≤ 4 * (2 * (R : ℝ) + 2) ^ 4 * (1 + (pdist e.1 0 : ℝ)) ^ 4 := by
  have hd0 : (0 : ℝ) ≤ (pdist e.1 0 : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h1 := Finset.card_le_card (Fbox_subset e R)
  rw [YMFlow.Lib.Graphs.card_ballLinks] at h1
  have h2 : ((Fbox e R).card : ℝ) ≤ ((2 * (pdist e.1 0 + R) + 1) ^ 4 * 4 : ℕ) := by exact_mod_cast h1
  refine h2.trans ?_
  push_cast
  have h3 : 2 * ((pdist e.1 0 : ℝ) + R) + 1 ≤ (2 * R + 2) * (1 + (pdist e.1 0 : ℝ)) := by nlinarith
  have h4 := pow_le_pow_left₀ (by positivity) h3 4
  rw [mul_pow] at h4
  linarith

/-- The sum over the coarse terms is the sum over the box of one link. -/
theorem sum_FU_eq {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d) (n : ℕ) :
    ∑ f ∈ YMFlow.Lib.Critical.FU K es, (taylorCoeff n fun t => YMFlow.Lib.Critical.rTerm K (magField X t) (magTilde K.b X t) es Ys f) =
      ∑ f ∈ Fbox (es r₀) (K.R₀ * K.b), taylorCoeff n fun t => YMFlow.Lib.Critical.rTerm K (magField X t) (magTilde K.b X t) es Ys f := by
  refine (Finset.sum_subset (fun f hf => Finset.mem_biUnion.2 ⟨r₀, Finset.mem_univ _, hf⟩) fun f _ hf => ?_).symm
  have h := YMFlow.Lib.Critical.abs_tc_rTerm_le K X es Ys f n
  have hz : ∏ r, ‖YMFlow.Lib.Critical.βv K es Ys f r‖ = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    simp only [YMFlow.Lib.Critical.βv, YMFlow.Lib.Critical.βd]
    rw [rv_SB_eq_zero K (es r₀) f (Ys r₀) hf]
    simp
  rw [hz, mul_zero, zero_mul, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- The sum over the coarse terms. -/
theorem abs_sum_rTerm_le (hX : ‖X‖ = 1) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    |∑ f ∈ YMFlow.Lib.Critical.FU K es, taylorCoeff n fun t => YMFlow.Lib.Critical.rTerm K (magField X t) (magTilde K.b X t) es Ys f| ≤
      4 * (2 * ((K.R₀ * K.b : ℕ) : ℝ) + 2) ^ 4 * CR K X d n a * (∏ r, ‖Ys r‖) *
        (1 + (pdist (es r₀).1 0 : ℝ)) ^ (n + 4) * Real.exp (-(a * YMFlow.Lib.Critical.vlE es)) := by
  have hPY : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hCR := CR_nonneg K X d n a
  have hx : (0 : ℝ) ≤ 1 + (pdist (es r₀).1 0 : ℝ) := by positivity
  have hcard := card_Fbox_le (es r₀) (K.R₀ * K.b)
  have hterm := fun f hf => abs_tc_rTerm_le' K X hX es Ys r₀ n ha f hf
  rw [sum_FU_eq K X es Ys r₀ n]
  have hB := Real.exp_pos (-(a * YMFlow.Lib.Critical.vlE es))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  clear hterm
  generalize ((Fbox (es r₀) (K.R₀ * K.b)).card : ℝ) = m at *
  generalize CR K X d n a = A at *
  generalize Real.exp (-(a * YMFlow.Lib.Critical.vlE es)) = B at *
  generalize ∏ r, ‖Ys r‖ = P at *
  generalize ((K.R₀ * K.b : ℕ) : ℝ) = R at *
  generalize 1 + (pdist (es r₀).1 0 : ℝ) = x at *
  have h0 : 0 ≤ A * P * x ^ n * B := mul_nonneg (mul_nonneg (mul_nonneg hCR hPY) (pow_nonneg hx n)) hB.le
  exact (mul_le_mul_of_nonneg_right hcard h0).trans (le_of_eq (by ring))

/-- **The coefficients of a vertex of `Φ` of order `d`.** -/
theorem tc_phi_le (hX : ‖X‖ = 1) (d : ℕ) [NeZero d] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d),
      |taylorCoeff n (YMFlow.Lib.Critical.phiD K W0 X es Ys)| ≤ C * (∏ r, ‖Ys r‖) * (1 + (pdist (es r₀).1 0 : ℝ)) ^ (n + 4) *
        Real.exp (-(c / (2 * (d : ℝ) ^ 2) * YMFlow.Lib.Critical.vlE es)) := by
  obtain ⟨C1, hC1, h1⟩ := tc_actionDeriv_le K X hX W0.toLocalTerms d n
  have hc := W0.c_pos
  have ha : 0 ≤ c / (2 * (d : ℝ) ^ 2) := by positivity
  have hCR := CR_nonneg K X d n (c / (2 * (d : ℝ) ^ 2))
  refine ⟨C1 + 4 * (2 * ((K.R₀ * K.b : ℕ) : ℝ) + 2) ^ 4 * CR K X d n (c / (2 * (d : ℝ) ^ 2)), by positivity,
    fun es Ys r₀ => ?_⟩
  have hPY : 0 ≤ ∏ r, ‖Ys r‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hd0 : (0 : ℝ) ≤ (pdist (es r₀).1 0 : ℝ) := Nat.cast_nonneg _
  have h2 := abs_sum_rTerm_le K X hX es Ys r₀ n ha
  have h1' := h1 es Ys r₀
  rw [YMFlow.Lib.Critical.tc_phi_eq K W0 X hX es Ys n]
  generalize c / (2 * (d : ℝ) ^ 2) = a at *
  have hE := Real.exp_pos (-(a * YMFlow.Lib.Critical.vlE es))
  have h3 : C1 * (∏ r, ‖Ys r‖) * (1 + (pdist (es r₀).1 0 : ℝ)) ^ n * Real.exp (-(a * YMFlow.Lib.Critical.vlE es)) ≤
      C1 * (∏ r, ‖Ys r‖) * (1 + (pdist (es r₀).1 0 : ℝ)) ^ (n + 4) * Real.exp (-(a * YMFlow.Lib.Critical.vlE es)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_right n 4)) (mul_nonneg hC1 hPY)) hE.le
  refine (abs_add_le _ _).trans ((add_le_add (h1'.trans h3) h2).trans (le_of_eq ?_))
  generalize 4 * (2 * ((K.R₀ * K.b : ℕ) : ℝ) + 2) ^ 4 * CR K X d n a = A
  ring

end Phi

/-! ## The form of the bounds `VB` for one kind and one order -/

/-- The bounds of `VB` for one function of the labels. -/
def VBf {d : ℕ} (F : (Fin d → FLab N) → ℝ) : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, ∃ a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ is : Fin d → FLab N,
    |F is| ≤ C * (1 + vpol is) ^ p * Real.exp (-(a * vlen is))

/-- From a bound in the first link. -/
theorem VBf.of_link {d : ℕ} (hd : 0 < d) {F : (Fin d → FLab N) → ℝ} {C a : ℝ} {p : ℕ} (hC : 0 ≤ C) (ha : 0 < a)
    (h : ∀ is : Fin d → FLab N, |F is| ≤ C * (∏ r, ‖lieBasis N (is r).2‖) *
      (1 + (pdist (is ⟨0, hd⟩).1.1 0 : ℝ)) ^ p * Real.exp (-(a * YMFlow.Lib.Critical.vlE fun r => (is r).1))) : VBf F := by
  refine ⟨C, p, a, hC, ha, fun is => (h is).trans ?_⟩
  rw [Finset.prod_eq_one fun r _ => Lib.SUChart.norm_lieBasis (is r).2, mul_one]
  have h1 : (pdist (is ⟨0, hd⟩).1.1 0 : ℝ) ≤ vpol is :=
    Finset.single_le_sum (f := fun r => (pdist (is r).1.1 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) p) hC) (Real.exp_pos _).le

/-- At order `0` there is one value. -/
theorem VBf.zero_order {d : ℕ} (hd : d = 0) (F : (Fin d → FLab N) → ℝ) : VBf F := by
  subst hd
  refine ⟨|F ![]|, 0, 1, abs_nonneg _, one_pos, fun is => ?_⟩
  rw [Subsingleton.elim is ![]]
  simp [vlen]

theorem VBf.congr {d : ℕ} {F F' : (Fin d → FLab N) → ℝ} (h : VBf F) (e : ∀ is, F is = F' is) : VBf F' :=
  (funext e : F = F') ▸ h

end YMFlow.M3.Proofs.FieldEnergyS
