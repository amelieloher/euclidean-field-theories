module

public import YMFlow.M456.Proofs.QuadApprox.Quad
public import YMFlow.M456.Proofs.QuadApprox.Pair
public import YMFlow.M456.Proofs.QuadApprox.Scalar

/-!
# l.quadapprox, helper: `V(lift Σ_m D_m u_{m₀} ⊗ u_{m₁})`

The four-fold sum of `V` is bilinear on finite sums of absolutely summable matrices (`tsum4_sum`), and for two
lifted tensors it is `dim · ⟨b, Γc⟩⟨d, Γa⟩` (`tsum4_tens`). Hence
`V(lift(Ev u D)) = (dim/2) Σ_{m,m'} D_m D_{m'} ⟨u_{m₁}, Γ u_{m'₀}⟩⟨u_{m'₁}, Γ u_{m₀}⟩` (`Vq_liftM_Ev`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ} {Γ : Kern}

/-- The four-fold sum of `V` for a pair of matrices. -/
def T4 (Γ : Kern) (q q' : LMat N) : ℝ :=
  ∑' xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
    q xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 * scalarCov Γ xyzw.2.2 xyzw.1.1

theorem Vq_eq_T4 (q : LMat N) : Vq Γ q = (1 / 2) * T4 Γ q q := rfl

theorem summable_T4 {S : ℝ} (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S) {q q' : LMat N}
    (hq : q.AbsSummable) (hq' : q'.AbsSummable) :
    Summable fun xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
        ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) =>
      q xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 * q' xyzw.2.1 xyzw.2.2 *
        scalarCov Γ xyzw.2.2 xyzw.1.1 := by
  have hp := Summable.mul_of_nonneg hq hq' (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  refine Summable.of_norm_bounded (hp.mul_left (S ^ 2)) fun xyzw => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h1 := hS xyzw.1.2 xyzw.2.1
  have h2 := hS xyzw.2.2 xyzw.1.1
  have h3 := abs_nonneg (q xyzw.1.1 xyzw.1.2)
  have h4 := abs_nonneg (q' xyzw.2.1 xyzw.2.2)
  have h5 := abs_nonneg (scalarCov Γ xyzw.1.2 xyzw.2.1)
  have h6 : 0 ≤ S := (abs_nonneg _).trans h1
  calc |q xyzw.1.1 xyzw.1.2| * |scalarCov Γ xyzw.1.2 xyzw.2.1| * |q' xyzw.2.1 xyzw.2.2| *
        |scalarCov Γ xyzw.2.2 xyzw.1.1|
      ≤ |q xyzw.1.1 xyzw.1.2| * S * |q' xyzw.2.1 xyzw.2.2| * S := by gcongr
    _ = S ^ 2 * (|q xyzw.1.1 xyzw.1.2| * |q' xyzw.2.1 xyzw.2.2|) := by ring

theorem tsum4_sum {S : ℝ} (hS : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S) {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (q : ι → LMat N) (hq : ∀ i, (q i).AbsSummable) :
    T4 Γ (∑ i ∈ s, c i • q i) (∑ i ∈ s, c i • q i) = ∑ i ∈ s, ∑ i' ∈ s, c i * c i' * T4 Γ (q i) (q i') := by
  unfold T4
  have hpt : ∀ xyzw : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ×
      ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)),
      (∑ i ∈ s, c i • q i) xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 *
        (∑ i ∈ s, c i • q i) xyzw.2.1 xyzw.2.2 * scalarCov Γ xyzw.2.2 xyzw.1.1 =
      ∑ i ∈ s, ∑ i' ∈ s, c i * c i' * (q i xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 *
        q i' xyzw.2.1 xyzw.2.2 * scalarCov Γ xyzw.2.2 xyzw.1.1) := fun xyzw => by
    have e : (∑ i ∈ s, c i • q i) xyzw.1.1 xyzw.1.2 * scalarCov Γ xyzw.1.2 xyzw.2.1 *
        (∑ i ∈ s, c i • q i) xyzw.2.1 xyzw.2.2 * scalarCov Γ xyzw.2.2 xyzw.1.1 =
        (∑ i ∈ s, c i * q i xyzw.1.1 xyzw.1.2) * (∑ i' ∈ s, c i' * q i' xyzw.2.1 xyzw.2.2) *
          (scalarCov Γ xyzw.1.2 xyzw.2.1 * scalarCov Γ xyzw.2.2 xyzw.1.1) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ => by ring
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun i' _ => (summable_T4 hS (hq i) (hq i')).mul_left _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun i' _ => (summable_T4 hS (hq i) (hq i')).mul_left _]
  exact Finset.sum_congr rfl fun i' _ => tsum_mul_left

/-- `((x,α),(y,β)) ↦ ((x,y),(α,β))`. -/
def sw2 : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N) ≃ (Link ℤ × Link ℤ) × (LieIdx N × LieIdx N) :=
  Equiv.prodProdProdComm _ _ _ _

/-- The links and the basis indices of a quadruple. -/
def sw4 : ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) × ((Link ℤ × LieIdx N) × (Link ℤ × LieIdx N)) ≃
    ((Link ℤ × Link ℤ) × (Link ℤ × Link ℤ)) × ((LieIdx N × LieIdx N) × (LieIdx N × LieIdx N)) :=
  (Equiv.prodCongr sw2 sw2).trans (Equiv.prodProdProdComm _ _ _ _)

/-- `((e₁,e₂),(e₃,e₄)) ↦ ((e₂,e₃),(e₄,e₁))`. -/
def rot4 : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) ≃ (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) where
  toFun E := ((E.1.2, E.2.1), (E.2.2, E.1.1))
  invFun E := ((E.2.2, E.1.1), (E.1.2, E.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem summable_pairT {S : ℝ} (hS : ∀ e e', |Γ e e'| ≤ S) {u v : Link ℤ → ℝ} (hu : Lib.Torus.L1 u)
    (hv : Lib.Torus.L1 v) : Summable fun ee : Link ℤ × Link ℤ => ‖u ee.1 * Γ ee.1 ee.2 * v ee.2‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ee => ?_) ((summable_uv hu hv).mul_left S)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have := hS ee.1 ee.2
  have h1 := abs_nonneg (u ee.1); have h2 := abs_nonneg (v ee.2)
  calc |u ee.1| * |Γ ee.1 ee.2| * |v ee.2| ≤ |u ee.1| * S * |v ee.2| := by gcongr
    _ = S * (|u ee.1| * |v ee.2|) := by ring

/-- `T4` of two lifted tensors. -/
theorem tsum4_tens {S : ℝ} (hS : ∀ e e', |Γ e e'| ≤ S) {a b c d : Link ℤ → ℝ} (ha : Lib.Torus.L1 a)
    (hb : Lib.Torus.L1 b) (hc : Lib.Torus.L1 c) (hd : Lib.Torus.L1 d) :
    T4 Γ (liftM (N := N) (tens a b)) (liftM (tens c d)) =
      (Fintype.card (LieIdx N) : ℝ) * (pairM Γ b c * pairM Γ d a) := by
  set F : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) → ℝ := fun E =>
    (b E.1.2 * Γ E.1.2 E.2.1 * c E.2.1) * (d E.2.2 * Γ E.2.2 E.1.1 * a E.1.1)
  set I : (LieIdx N × LieIdx N) × (LieIdx N × LieIdx N) → ℝ := fun L =>
    (if L.1.1 = L.1.2 then 1 else 0) * (if L.1.2 = L.2.1 then 1 else 0) * (if L.2.1 = L.2.2 then 1 else 0) *
      (if L.2.2 = L.1.1 then 1 else 0)
  have hF : Summable fun E => ‖F E‖ := by
    have h := Summable.mul_norm (summable_pairT hS hb hc) (summable_pairT hS hd ha)
    have h2 := (rot4.summable_iff).2 h
    refine h2.congr fun E => ?_
    simp only [rot4, Equiv.coe_fn_mk, F, Function.comp_apply]
  have hFI : Summable fun EL : ((Link ℤ × Link ℤ) × (Link ℤ × Link ℤ)) ×
      ((LieIdx N × LieIdx N) × (LieIdx N × LieIdx N)) => F EL.1 * I EL.2 :=
    (Summable.mul_norm hF (Summable.of_finite (f := fun L => ‖I L‖))).of_norm
  have hpt : ∀ EL : ((Link ℤ × Link ℤ) × (Link ℤ × Link ℤ)) × ((LieIdx N × LieIdx N) × (LieIdx N × LieIdx N)),
      liftM (N := N) (tens a b) (sw4.symm EL).1.1 (sw4.symm EL).1.2 *
        scalarCov Γ (sw4.symm EL).1.2 (sw4.symm EL).2.1 * liftM (tens c d) (sw4.symm EL).2.1 (sw4.symm EL).2.2 *
          scalarCov Γ (sw4.symm EL).2.2 (sw4.symm EL).1.1 = F EL.1 * I EL.2 := by
    rintro ⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨⟨α1, α2⟩, ⟨α3, α4⟩⟩⟩
    show liftM (N := N) (tens a b) (e1, α1) (e2, α2) * scalarCov Γ (e2, α2) (e3, α3) *
        liftM (tens c d) (e3, α3) (e4, α4) * scalarCov Γ (e4, α4) (e1, α1) = _
    simp only [liftM, tens, scalarCov, F, I]
    split_ifs <;> ring
  unfold T4
  rw [← sw4.symm.tsum_eq]
  simp_rw [hpt]
  rw [hFI.tsum_prod' fun E => hFI.prod_factor E]
  simp_rw [tsum_fintype, ← Finset.mul_sum]
  have hI : ∑ L : (LieIdx N × LieIdx N) × (LieIdx N × LieIdx N), I L = (Fintype.card (LieIdx N) : ℝ) := by
    simp only [I, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', Finset.card_univ]
  rw [hI, tsum_mul_right, mul_comm]
  congr 1
  rw [show (∑' E, F E) = ∑' E' : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ),
      (b E'.1.1 * Γ E'.1.1 E'.1.2 * c E'.1.2) * (d E'.2.1 * Γ E'.2.1 E'.2.2 * a E'.2.2) from
    rot4.tsum_eq (fun E' : (Link ℤ × Link ℤ) × (Link ℤ × Link ℤ) =>
      (b E'.1.1 * Γ E'.1.1 E'.1.2 * c E'.1.2) * (d E'.2.1 * Γ E'.2.1 E'.2.2 * a E'.2.2)),
    ← tsum_mul_tsum_of_summable_norm (summable_pairT hS hb hc) (summable_pairT hS hd ha)]
  rfl

theorem L1_lift {a : Link ℤ → ℝ} (ha : Lib.Torus.L1 a) :
    Summable fun x : Link ℤ × LieIdx N => |a x.1| := by
  have h := Summable.mul_norm (f := fun e => |a e|) (g := fun _ : LieIdx N => (1 : ℝ))
    (Summable.congr ha fun e => by rw [Real.norm_eq_abs, abs_abs]) (Summable.of_finite)
  refine h.congr fun x => ?_
  simp only [Real.norm_eq_abs, abs_abs, mul_one]

theorem L1_tens_liftM {a b : Link ℤ → ℝ} (ha : Lib.Torus.L1 a) (hb : Lib.Torus.L1 b) :
    (liftM (N := N) (tens a b)).AbsSummable := by
  have h2 := Summable.mul_of_nonneg (L1_lift (N := N) ha) (L1_lift (N := N) hb) (fun _ => abs_nonneg _)
    fun _ => abs_nonneg _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun xy => ?_) h2
  simp only [liftM, tens]
  split_ifs
  · rw [abs_mul]
  · simp only [abs_zero]; positivity

/-- `V(lift(Ev u D)) = (dim/2) Σ_{m,m'} D_m D_{m'} ⟨u_{m₁}, Γ u_{m'₀}⟩⟨u_{m'₁}, Γ u_{m₀}⟩`. -/
theorem Vq_liftM_Ev {S : ℝ} (hS : ∀ e e', |Γ e e'| ≤ S) (hS0 : 0 ≤ S) {u : ℕ → Link ℤ → ℝ}
    (hu : ∀ a, Lib.Torus.L1 (u a)) (D : MvPolynomial (Fin 2) ℝ) :
    Vq Γ (liftM (N := N) (Ev u D)) = (Fintype.card (LieIdx N) : ℝ) / 2 *
      ∑ mm ∈ D.support ×ˢ D.support, D.coeff mm.1 * D.coeff mm.2 *
        (pairM Γ (u (mm.1 1)) (u (mm.2 0)) * pairM Γ (u (mm.2 1)) (u (mm.1 0))) := by
  have hS' : ∀ x y : Link ℤ × LieIdx N, |scalarCov Γ x y| ≤ S := fun x y => by
    unfold scalarCov; split_ifs
    · exact hS _ _
    · simpa using hS0
  have hL : liftM (N := N) (Ev u D) = ∑ m ∈ D.support, D.coeff m • liftM (tens (u (m 0)) (u (m 1))) := by
    unfold Ev; rw [liftM_sum]; simp_rw [liftM_smul]
  rw [Vq_eq_T4, hL, tsum4_sum hS' _ _ _ fun m => L1_tens_liftM (hu _) (hu _), Finset.sum_product,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [tsum4_tens hS (hu _) (hu _) (hu _) (hu _)]
  ring

end YMFlow.M456.Proofs.QuadApprox
