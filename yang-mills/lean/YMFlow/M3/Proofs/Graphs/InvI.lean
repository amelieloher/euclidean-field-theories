module

public import YMFlow.M3.Proofs.Graphs.InsD
public import YMFlow.M3.Proofs.Graphs.CondOn
public import YMFlow.Lib.Misc.Misc16

/-!
# x.graphs, stage 6i: insertion of `Ã^{(1)}` into the inverse of the gauge condition

For any kernels which are a gauge condition, the function `B ↦ (𝔨_U𝒟_U(0))⁻¹(φ,τ)`, `U = exp(B)`, has smooth slices and
absolutely convergent insertions of `Ã^{(1)}` (`ic_inv`), and the series decays exponentially in the distance of the labels (`exd_inv`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward Filter
open YMFlow.Lib.Taylor (dD SmL sliceX fieldsL atI)
open YMFlow.Lib.SUChart (matActLin)
open scoped Classical Topology ContDiff ENNReal

variable {N : ℕ}

/-! ## Sums which keep a part of the decay -/

theorem FB.sm_keep {I Y : Type} {S r : I × Y → ℝ} {f : I × Y → T3} {T : I → Y → ℝ} (hf : FB S r f) (hT : SU T) {M : ℝ} (hM : 0 < M)
    (h : ∀ p, T p.1 p.2 ≤ M * S p) (D : I → ℝ) (hD : ∀ p, D p.1 ≤ M * S p) (r' : I → ℝ) (hr : ∀ p, r p = r' p.1) (hr0 : ∀ i, 0 ≤ r' i) :
    (∀ i, Sm fun y => f (i, y)) ∧ FB D r' fun i => ∑' y, f (i, y) := by
  refine ⟨(hf.sm hT hM h r' hr hr0).1, ?_⟩
  obtain ⟨κ, hκ, C, hC, k, hf⟩ := hf
  have hκ' : 0 < κ / (2 * M) := div_pos hκ (by linarith)
  obtain ⟨B, hB, hT⟩ := hT (κ / (2 * M)) hκ'
  have h1 : ∀ i y, n3 (f (i, y)) ≤ C * (1 + r' i) ^ k * Real.exp (-(κ / (2 * M) * D i)) * Real.exp (-(κ / (2 * M) * T i y)) := fun i y => by
    refine (hf (i, y)).trans ?_
    rw [hr, mul_assoc _ (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hC (pow_nonneg (by linarith [hr0 i]) _))
    have a1 := mul_le_mul_of_nonneg_left (add_le_add (hD (i, y)) (h (i, y))) hκ'.le
    have a2 : κ / (2 * M) * (M * S (i, y) + M * S (i, y)) = κ * S (i, y) := by field_simp; ring
    linarith
  have h2 : ∀ i, Sm fun y => f (i, y) := fun i => Sm.of_le ((hT i).1.mul_left _) (h1 i)
  refine ⟨κ / (2 * M), hκ', C * B, mul_nonneg hC hB, k, fun i => ?_⟩
  calc n3 (∑' y, f (i, y)) ≤ ∑' y, n3 (f (i, y)) := n3_tsum_le (h2 i)
    _ ≤ ∑' y, C * (1 + r' i) ^ k * Real.exp (-(κ / (2 * M) * D i)) * Real.exp (-(κ / (2 * M) * T i y)) :=
        (h2 i).tsum_le_tsum (h1 i) ((hT i).1.mul_left _)
    _ = C * (1 + r' i) ^ k * Real.exp (-(κ / (2 * M) * D i)) * ∑' y, Real.exp (-(κ / (2 * M) * T i y)) := tsum_mul_left
    _ ≤ C * (1 + r' i) ^ k * Real.exp (-(κ / (2 * M) * D i)) * B :=
        mul_le_mul_of_nonneg_left (hT i).2 (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith [hr0 i]) _)) (Real.exp_pos _).le)
    _ = _ := by ring

/-! ## Scalars as power series -/

theorem n3_scal (r : ℝ) : n3 (r • (1 : T3)) = |r| := by
  rw [n3_smul]
  have : n3 (1 : T3) = 1 := by
    unfold n3
    rw [show (1 : T3) 0 = 1 from rfl, show (1 : T3) 1 = 0 from rfl, show (1 : T3) 2 = 0 from rfl]; simp
  rw [this, mul_one]

theorem scal_sum {Y : Type} {f : Y → ℝ} (h : Sm fun y => f y • (1 : T3)) : Summable f ∧ |∑' y, f y| ≤ n3 (∑' y, f y • (1 : T3)) := by
  have h1 : Summable f := by
    refine Summable.of_norm (h.congr fun y => ?_)
    rw [n3_scal, Real.norm_eq_abs]
  refine ⟨h1, ?_⟩
  have h2 : (∑' y, f y • (1 : T3)) 0 = ∑' y, f y := by
    rw [T3.tsum_apply h.summable]
    exact tsum_congr fun y => by rw [T3.smul_apply, show (1 : T3) 0 = 1 from rfl, mul_one]
  rw [← h2]
  exact abs_le_n3 _ _

/-! ## The inserted field -/

section Field

variable (b : ℕ) (X : Lie N)

/-- The matrix whose columns are the coordinates of `Ã^{(1)}_e`. -/
def mA (e : Link ℤ) : LieEnd N := Matrix.of fun β _ => YMFlow.Lib.Taylor.thB b e * inner ℝ (lieBasis N β) X

theorem mA_basis (e : Link ℤ) (α : LieIdx N) : matActLin (mA b X e) (lieBasis N α) = magTildeA1 b X e := by
  rw [matActL_basis, YMFlow.Lib.Taylor.magTildeA1_eq]
  show _ = YMFlow.Lib.Taylor.thB b e • X
  conv_rhs => rw [YMFlow.Lib.SUChart.lie_eq_sum X, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [smul_smul]; rfl

variable {b}

/-- The growth of `Ã^{(1)}`. -/
theorem mA_le (hb : 0 < b) (e : Link ℤ) (β α : LieIdx N) : |mA b X e β α| ≤ 8 * ‖X‖ * (1 + enorm4 (midpt e)) := by
  have h1 := YMFlow.Lib.Taylor.abs_thB_le b hb e
  have h2 : |(e.1 0 : ℝ)| ≤ enorm4 (ptR e.1) := YMFlow.Lib.Misc.abs_le_enorm4 (ptR e.1) 0
  have h3 := ptR_le_midpt e
  have h4 := YMFlow.Lib.Misc.abs_inner_basis_le β X
  have h5 := Lib.Misc.enorm4_nonneg (midpt e)
  show |YMFlow.Lib.Taylor.thB b e * inner ℝ (lieBasis N β) X| ≤ _
  rw [abs_mul]
  calc _ ≤ (8 * (1 + enorm4 (midpt e))) * ‖X‖ := mul_le_mul (by linarith) h4 (abs_nonneg _) (by linarith)
    _ = _ := by ring

end Field

/-! ## The inverse -/

section Inv

variable {b : ℕ} {δ c : ℝ} {C : ℕ → ℝ} {k : Field ℤ (YMFlow.SU N) → GLab N → FLab N → ℝ} {inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ}
  (hc : IsGaugeCondOn (InCoarseZ b) (ptTarget (N := N) (InCoarseZ b) id) δ c C ⟨k, inv⟩) (hN : 0 < N) (hδ : 0 < δ) (hc0 : 0 < c)

/-- An entry of the inverse as a function of the field. -/
def fI (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (φ τ : GLab N) (B : Field ℤ (Lie N)) : ℝ := inv (expField B) φ τ

theorem expMul_one' (A : Field ℤ (Lie N)) : expMul A 1 = expField A := funext fun _ => mul_one _

include hN hδ in
theorem one_flat (p : Plaq ℤ) : absSU (hol (1 : Field ℤ (YMFlow.SU N)) p) ≤ δ := by
  have e : hol (1 : Field ℤ (YMFlow.SU N)) p = 1 := by simp [hol]
  rw [e, YMFlow.Lib.SUChart.absSU_one' hN]
  exact hδ.le

include hc hN hδ in
theorem sm_inv (φ τ : GLab N) (n : ℕ) (l : List (Link ℤ × Lie N)) : SmL n (fI inv φ τ) 0 l := by
  have h := (hc 1 (one_flat hN hδ)).2.2.2.2.2.1 φ τ
  let L : (Fin l.length → ℝ) →L[ℝ] AF ℤ N := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l.length => ℝ) i).smulRight
    (sgl (l.get i).1 (l.get i).2)
  have hL : ∀ t, L t = ∑ i, t i • sgl (l.get i).1 (l.get i).2 := fun t => by simp [L]
  have e1 : sliceX (fI inv φ τ) 0 (fieldsL l) = (fun A : lp (fun _ : Link ℤ => Lie N) ∞ => inv (expMul (fun e => A e) 1) φ τ) ∘ L := by
    funext t
    show inv (expField _) φ τ = inv (expMul _ 1) φ τ
    rw [expMul_one']
    refine congrArg (fun B => inv (expField B) φ τ) (funext fun e => ?_)
    rw [hL, lp.coeFn_sum, Finset.sum_apply, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, sgl_apply, fieldsL, atI_apply]
    congr
  unfold SmL
  rw [e1]
  have h0 : L 0 = 0 := map_zero L
  refine ContDiffAt.comp 0 ?_ L.contDiff.contDiffAt
  rw [h0]
  exact h.contDiffAt

omit hc hN hδ in
/-- The derivatives in the directions `Ã^{(1)}` from those in the directions of the basis. -/
theorem dir_tilde (hb : 0 < b) (X : Lie N) {F : Field ℤ (Lie N) → ℝ} (hs : SmA F) (α : LieIdx N) {m : ℕ} (es : Fin m → Link ℤ) {E : ℝ}
    (h : ∀ β : Fin m → LieIdx N, |dD F 0 (List.ofFn fun i => (es i, lieBasis N (β i)))| ≤ E) :
    |dD F 0 (List.ofFn fun i => (es i, magTildeA1 b X (es i)))| ≤
      Fintype.card (Fin m → LieIdx N) * ((8 * ‖X‖) ^ m * (∏ i, (1 + enorm4 (midpt (es i)))) * E) := by
  have h1 := dD_expand hs es (fun i => mA b X (es i)) fun _ => α
  simp only [mA_basis] at h1
  rw [h1]
  have a5 : 0 ≤ ∏ i, (1 + enorm4 (midpt (es i))) := Finset.prod_nonneg fun i _ => by linarith [Lib.Misc.enorm4_nonneg (midpt (es i))]
  have a6 : 0 ≤ (8 * ‖X‖) ^ m := pow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _
  have h2 : ∀ β : Fin m → LieIdx N, |(∏ i, mA b X (es i) (β i) α) * dD F 0 (List.ofFn fun i => (es i, lieBasis N (β i)))| ≤
      (8 * ‖X‖) ^ m * (∏ i, (1 + enorm4 (midpt (es i)))) * E := fun β => by
    rw [abs_mul, Finset.abs_prod]
    have a4 : ∏ i, |mA b X (es i) (β i) α| ≤ (8 * ‖X‖) ^ m * ∏ i, (1 + enorm4 (midpt (es i))) := by
      have := Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (mA b X (es i) (β i) α)) fun i _ => mA_le X hb (es i) (β i) α
      refine this.trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul a4 (h β) (abs_nonneg _) (mul_nonneg a6 a5)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun β _ => h2 β).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

include hc hN hδ in
/-- The bound of `IsGaugeCondOn` at the flat field. -/
theorem inv_basis {m : ℕ} (es : Fin m → Link ℤ) (β : Fin m → LieIdx N) (φ τ : GLab N) :
    |dD (fI inv φ τ) 0 (List.ofFn fun i => (es i, lieBasis N (β i)))| ≤
      C m * Real.exp (-(c * (tupleDiam (Matrix.vecCons (φ.1, (0 : Dir)) (Matrix.vecCons (τ.1, (0 : Dir)) es)) : ℝ))) := by
  have a1 : |dirDeriv (fun A : Field ℤ (Lie N) => inv (expMul A 1) φ τ) 0 es fun r => lieBasis N (β r)| ≤
      C m * Real.exp (-(c * (tupleDiam (Matrix.vecCons (φ.1, (0 : Dir)) (Matrix.vecCons (τ.1, (0 : Dir)) es)) : ℝ))) := by
    convert (hc 1 (one_flat hN hδ)).2.2.2.2.2.2.2.2.2 m es β φ τ
    rfl
  rw [show (fun A : Field ℤ (Lie N) => inv (expMul A 1) φ τ) = fI inv φ τ from funext fun A => by rw [expMul_one']; rfl] at a1
  rw [YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
  exact a1

/-! ## The sums -/

/-- The distances of the links from the first label. -/
def dS (p : GLab N × GLab N) (e : Link ℤ) : ℝ := enorm4 (linkSites.pos e - lG p.1)

/-- The distance of the two labels. -/
def dP (p : GLab N × GLab N) : ℝ := enorm4 (lG p.1 - lG p.2)

omit hc hN hδ in
theorem diam_ge {m : ℕ} (p : GLab N × GLab N) (es : Fin m → Link ℤ) : dP p + ∑ i, dS p (es i) ≤
    (4 * (m + 1) : ℝ) * (tupleDiam (Matrix.vecCons (p.1.1, (0 : Dir)) (Matrix.vecCons (p.2.1, (0 : Dir)) es)) : ℝ) + m := by
  set T := Matrix.vecCons (p.1.1, (0 : Dir)) (Matrix.vecCons (p.2.1, (0 : Dir)) es)
  have h1 : (pdist p.1.1 p.2.1 : ℝ) ≤ tupleDiam T := by exact_mod_cast YMFlow.Lib.Misc.ldist_le_diam T 0 1
  have h2 : ∀ i, (pdist p.1.1 (es i).1 : ℝ) ≤ tupleDiam T := fun i => by
    exact_mod_cast YMFlow.Lib.Misc.ldist_le_diam T 0 i.succ.succ
  have a1 : dP p ≤ 4 * (tupleDiam T : ℝ) := (enorm4_ptR_sub _ _).trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have a2 : ∀ i, dS p (es i) ≤ 4 * (tupleDiam T : ℝ) + 1 := fun i => by
    have b1 := YMFlow.Lib.Taylor.enorm4_add_le (midpt (es i) - ptR (es i).1) (-(ptR p.1.1 - ptR (es i).1))
    rw [YMFlow.Lib.Taylor.enorm4_neg, show midpt (es i) - ptR (es i).1 + -(ptR p.1.1 - ptR (es i).1) = midpt (es i) - ptR p.1.1 by abel] at b1
    have b2 := link_near (es i)
    have b3 := enorm4_ptR_sub p.1.1 (es i).1
    show enorm4 (midpt (es i) - ptR p.1.1) ≤ _
    have b4 : enorm4 (midpt (es i) - ptR (es i).1) ≤ 1 := b2
    linarith [h2 i]
  calc _ ≤ 4 * (tupleDiam T : ℝ) + ∑ _i : Fin m, (4 * (tupleDiam T : ℝ) + 1) := add_le_add a1 (Finset.sum_le_sum fun i _ => a2 i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The derivatives of order `m` of the inverse in the directions `Ã^{(1)}`. -/
def gI (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (b : ℕ) (X : Lie N) (m : ℕ) (q : (GLab N × GLab N) × (Fin m → Link ℤ)) : ℝ :=
  dD (fI inv q.1.1 q.1.2) 0 (List.ofFn fun i => (q.2 i, magTildeA1 b X (q.2 i)))

include hc hN hδ hc0 in
theorem fb_gI [hn : Nonempty (LieIdx N)] (hb : 0 < b) (X : Lie N) (m : ℕ) : FB (fun q : (GLab N × GLab N) × (Fin m → Link ℤ) => dP q.1 + ∑ i, dS q.1 (q.2 i))
    (fun q => rG q.1.1) fun q => gI inv b X m q • (1 : T3) := by
  obtain ⟨α⟩ := hn
  set c' : ℝ := c / (4 * (m + 1)) with hc'
  have hm : (0 : ℝ) < 4 * (m + 1) := by positivity
  have hc1 : 0 < c' := div_pos hc0 hm
  obtain ⟨B, hB, h1⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (half_pos hc1) m
  set D : ℝ := Fintype.card (Fin m → LieIdx N) * ((8 * ‖X‖) ^ m * |C m|) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨c' / 2, half_pos hc1, D * B * Real.exp (c' * m), by positivity, m, fun q => ?_⟩
  obtain ⟨p, es⟩ := q
  rw [n3_scal]
  set S := dP p + ∑ i, dS p (es i) with hS
  have hd0 : ∀ i, 0 ≤ dS p (es i) := fun i => Lib.Misc.enorm4_nonneg _
  have hP0 : 0 ≤ dP p := Lib.Misc.enorm4_nonneg _
  have hdS : ∀ i, dS p (es i) ≤ S := fun i => by
    have := Finset.single_le_sum (fun i _ => hd0 i) (Finset.mem_univ i)
    linarith
  have hS0 : 0 ≤ S := add_nonneg hP0 (Finset.sum_nonneg fun i _ => hd0 i)
  have hr : 0 ≤ rG p.1 := Lib.Misc.enorm4_nonneg _
  have b1 := dir_tilde hb X (SmA.of_length fun l => sm_inv hc hN hδ p.1 p.2 _ _) α es fun β =>
    (inv_basis hc hN hδ es β p.1 p.2).trans (mul_le_mul_of_nonneg_right (le_abs_self (C m)) (Real.exp_pos _).le)
  have b2 : ∏ i, (1 + enorm4 (midpt (es i))) ≤ (1 + rG p.1) ^ m * (B * Real.exp (c' / 2 * S)) := by
    have c1 : ∏ i, (1 + enorm4 (midpt (es i))) ≤ ∏ _i : Fin m, ((1 + rG p.1) * (1 + S)) :=
      Finset.prod_le_prod (fun i _ => by linarith [Lib.Misc.enorm4_nonneg (midpt (es i))]) fun i _ => by
        have d1 := YMFlow.Lib.Taylor.enorm4_add_le (midpt (es i) - lG p.1) (lG p.1)
        rw [sub_add_cancel] at d1
        have d2 : enorm4 (midpt (es i) - lG p.1) ≤ S := hdS i
        have d3 : enorm4 (lG p.1) = rG p.1 := rfl
        have d4 := mul_nonneg hr hS0
        calc 1 + enorm4 (midpt (es i)) ≤ 1 + (S + rG p.1) := by linarith
          _ ≤ (1 + rG p.1) * (1 + S) := by linarith [show (1 + rG p.1) * (1 + S) = 1 + (S + rG p.1) + rG p.1 * S by ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] at c1
    exact c1.trans (mul_le_mul_of_nonneg_left (h1 S hS0) (by positivity))
  have b3 : Real.exp (-(c * (tupleDiam (Matrix.vecCons (p.1.1, (0 : Dir)) (Matrix.vecCons (p.2.1, (0 : Dir)) es)) : ℝ))) ≤
      Real.exp (c' * m) * Real.exp (-(c' * S)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have d2 : c' * (4 * (m + 1)) = c := by rw [hc']; field_simp
    have d1 := mul_le_mul_of_nonneg_left (diam_ge p es) hc1.le
    rw [mul_add c' (4 * (m + 1 : ℝ) * _), ← mul_assoc, d2, ← hS] at d1
    linarith
  refine b1.trans ?_
  have e1 : Real.exp (c' / 2 * S) * Real.exp (-(c' * S)) = Real.exp (-(c' / 2 * S)) := by rw [← Real.exp_add]; congr 1; ring
  have k1 : 0 ≤ (8 * ‖X‖) ^ m := pow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _
  calc _ ≤ Fintype.card (Fin m → LieIdx N) * ((8 * ‖X‖) ^ m * ((1 + rG p.1) ^ m * (B * Real.exp (c' / 2 * S))) *
        (|C m| * (Real.exp (c' * m) * Real.exp (-(c' * S))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left b2 k1) (mul_le_mul_of_nonneg_left b3 (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (mul_nonneg k1 (by positivity))) (Nat.cast_nonneg _)
    _ = D * B * Real.exp (c' * m) * (1 + rG p.1) ^ m * (Real.exp (c' / 2 * S) * Real.exp (-(c' * S))) := by rw [hD]; ring
    _ = _ := by rw [e1]

include hc hN hδ hc0 in
theorem sum_gI [Nonempty (LieIdx N)] (hb : 0 < b) (X : Lie N) (m : ℕ) : (∀ p, Sm fun es : Fin m → Link ℤ => gI inv b X m (p, es) • (1 : T3)) ∧
    FB dP (fun p : GLab N × GLab N => rG p.1) fun p => ∑' es : Fin m → Link ℤ, gI inv b X m (p, es) • (1 : T3) := by
  have hT : SU fun (p : GLab N × GLab N) (es : Fin m → Link ℤ) => ∑ r, dS p (es r) :=
    ((su_site sok_link finCell_link).reindex fun p : GLab N × GLab N => lG p.1).pow m
  refine (fb_gI hc hN hδ hc0 hb X m).sm_keep hT one_pos (fun q => ?_) dP (fun q => ?_) _ (fun q => rfl) fun p => Lib.Misc.enorm4_nonneg _
  · rw [one_mul]; exact le_add_of_nonneg_left (Lib.Misc.enorm4_nonneg _)
  · rw [one_mul]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Lib.Misc.enorm4_nonneg _)

omit hc hN hδ in
theorem sum_fin1 {f : List (Link ℤ × Lie N) → ℝ} (A : Field ℤ (Lie N)) :
    (Summable (fun es : Fin 1 → Link ℤ => f (List.ofFn fun i => (es i, A (es i)))) ↔ Summable fun e => f [(e, A e)]) ∧
      ∑' es : Fin 1 → Link ℤ, f (List.ofFn fun i => (es i, A (es i))) = ∑' e, f [(e, A e)] :=
  ⟨((Equiv.funUnique (Fin 1) (Link ℤ)).symm.summable_iff).symm, ((Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq _).symm⟩

omit hc hN hδ in
theorem sum_fin2 {f : List (Link ℤ × Lie N) → ℝ} (A : Field ℤ (Lie N)) :
    (Summable (fun es : Fin 2 → Link ℤ => f (List.ofFn fun i => (es i, A (es i)))) ↔
      Summable fun p : Link ℤ × Link ℤ => f [(p.1, A p.1), (p.2, A p.2)]) ∧
      ∑' es : Fin 2 → Link ℤ, f (List.ofFn fun i => (es i, A (es i))) = ∑' p : Link ℤ × Link ℤ, f [(p.1, A p.1), (p.2, A p.2)] :=
  ⟨((finTwoArrowEquiv (Link ℤ)).symm.summable_iff).symm, ((finTwoArrowEquiv (Link ℤ)).symm.tsum_eq _).symm⟩

include hc hN hδ hc0 in
/-- **`Ã^{(1)}` can be inserted into the inverse.** -/
theorem ic_inv [Nonempty (LieIdx N)] (hb : 0 < b) (X : Lie N) (φ τ : GLab N) : IC (fI inv φ τ) (magTildeA1 b X) where
  sm l := sm_inv hc hN hδ φ τ 2 l
  s1 := (sum_fin1 (f := dD (fI inv φ τ) 0) _).1.1 (scal_sum ((sum_gI hc hN hδ hc0 hb X 1).1 (φ, τ))).1
  s2 := (sum_fin2 (f := dD (fI inv φ τ) 0) _).1.1 (scal_sum ((sum_gI hc hN hδ hc0 hb X 2).1 (φ, τ))).1

/-- The series of the inverse. -/
def iH (inv : Field ℤ (YMFlow.SU N) → GLab N → GLab N → ℝ) (b : ℕ) (X : Lie N) (φ τ : GLab N) : T3 := insC (fI inv φ τ) (magTildeA1 b X)

include hc hN hδ hc0 in
/-- **The series of the inverse decays.** -/
theorem exd_inv [Nonempty (LieIdx N)] (hb : 0 < b) (X : Lie N) : ExD (fun φ : GLab N => lG φ) (fun φ : GLab N => lG φ) (iH inv b X) := by
  have h := fun m => (sum_gI hc hN hδ hc0 hb X m)
  have h01 : FB dP (fun p : GLab N × GLab N => rG p.1) fun p => n3 (∑' es : Fin 0 → Link ℤ, gI inv b X 0 (p, es) • (1 : T3)) • (1 : T3) :=
    (h 0).2.of_le fun p => by rw [n3_scal, abs_of_nonneg (n3_nonneg _)]
  have h11 : FB dP (fun p : GLab N × GLab N => rG p.1) fun p => n3 (∑' es : Fin 1 → Link ℤ, gI inv b X 1 (p, es) • (1 : T3)) • (1 : T3) :=
    (h 1).2.of_le fun p => by rw [n3_scal, abs_of_nonneg (n3_nonneg _)]
  have h21 : FB dP (fun p : GLab N × GLab N => rG p.1) fun p => n3 (∑' es : Fin 2 → Link ℤ, gI inv b X 2 (p, es) • (1 : T3)) • (1 : T3) :=
    (h 2).2.of_le fun p => by rw [n3_scal, abs_of_nonneg (n3_nonneg _)]
  have hs := (h01.add (fun _ => Lib.Misc.enorm4_nonneg _) (fun _ => Lib.Misc.enorm4_nonneg _) h11).add (fun _ => Lib.Misc.enorm4_nonneg _) (fun _ => Lib.Misc.enorm4_nonneg _) h21
  have key : FB dP (fun p : GLab N × GLab N => rG p.1) fun p => iH inv b X p.1 p.2 := hs.of_le fun p => by
    have a0 : |iH inv b X p.1 p.2 0| ≤ n3 (∑' es : Fin 0 → Link ℤ, gI inv b X 0 (p, es) • (1 : T3)) := by
      refine le_trans (le_of_eq (congrArg abs ?_)) (scal_sum ((h 0).1 p)).2
      rw [tsum_fintype, Fintype.sum_unique]
      exact (YMFlow.Lib.Taylor.dD_nil (fI inv p.1 p.2) 0).symm
    have a1 : |iH inv b X p.1 p.2 1| ≤ n3 (∑' es : Fin 1 → Link ℤ, gI inv b X 1 (p, es) • (1 : T3)) := by
      refine le_trans (le_of_eq (congrArg abs ?_)) (scal_sum ((h 1).1 p)).2
      exact (sum_fin1 (f := dD (fI inv p.1 p.2) 0) _).2.symm
    have a2 : |iH inv b X p.1 p.2 2| ≤ n3 (∑' es : Fin 2 → Link ℤ, gI inv b X 2 (p, es) • (1 : T3)) := by
      have e : iH inv b X p.1 p.2 2 = 1 / 2 * ∑' es : Fin 2 → Link ℤ, gI inv b X 2 (p, es) :=
        congrArg (fun z => 1 / 2 * z) (sum_fin2 (f := dD (fI inv p.1 p.2) 0) _).2.symm
      have e2 := (scal_sum ((h 2).1 p)).2
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg (∑' es : Fin 2 → Link ℤ, gI inv b X 2 (p, es))]
    rw [← add_smul, ← add_smul, n3_scal, abs_of_nonneg (add_nonneg (add_nonneg (n3_nonneg _) (n3_nonneg _)) (n3_nonneg _))]
    exact add_le_add (add_le_add a0 a1) a2
  obtain ⟨κ, hκ, K, hK, j, hj⟩ := key
  exact ⟨κ, hκ, K, hK, j, fun φ τ => hj (φ, τ)⟩

end Inv

end YMFlow.M3.Proofs.Graphs
