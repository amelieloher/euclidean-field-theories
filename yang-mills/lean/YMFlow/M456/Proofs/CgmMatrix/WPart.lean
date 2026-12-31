module

public import YMFlow.M456.Proofs.CgmMatrix.Chain
public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.LatticeSym.LatticeSym03

/-!
# c.matrix, helper: the action part

`w(A) = W^Λ(exp A)` for a local action `W` with the constants `(c, C_j)`: the weighted rows of its periodic
kernel, the block of its form, and the second derivative in the coordinates of `LinkMap`.
All constants are uniform in `W` and in the torus.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.CgmMatrix

open YMFlow YMFlow.Lib.OneStep
open scoped ENNReal

variable {N : ℕ}

theorem ldist_proj_le {L : ℕ+} (e : Link (Torus L)) (f' : Link ℤ) :
    ldist e (projLink L f') ≤ ldist (liftLink e) f' := by
  have h := YMFlow.Lib.LatticeSym.pdist_proj_le L (liftLink e).1 f'.1
  have he : proj L (liftLink e).1 = e.1 := congrArg Prod.fst (projLink_liftLink e)
  rw [he] at h
  exact h

theorem weight_mono {a b : ℕ} (h : a ≤ b) {D : ℝ} (hD : 0 ≤ D) : (1 + (a : ℝ)) ^ D ≤ (1 + (b : ℝ)) ^ D := by
  have : (a : ℝ) ≤ b := by exact_mod_cast h
  exact Real.rpow_le_rpow (by positivity) (by linarith) hD

theorem one_le_weight (a : ℕ) {D : ℝ} (hD : 0 ≤ D) : 1 ≤ (1 + (a : ℝ)) ^ D :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) hD

/-- The weighted rows of the periodic kernel of a local action. -/
theorem kern_row {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj) (L : ℕ+) (e : Link (Torus L)),
      ∑ f, (1 + (ldist e f : ℝ)) ^ D * |perKern L L W.kernel e f| ≤ C := by
  obtain ⟨K₂, hK₂, hK⟩ := YMFlow.Lib.Resolvent.exists_wnorm (N := N) hc
  set B := K₂ * max (Cj 2) 0 with hB
  have hB0 : 0 ≤ B := mul_nonneg hK₂.le (le_max_right _ _)
  set K₀ := ((⌈D⌉₊.factorial : ℝ) * (4 / c) ^ ⌈D⌉₊ * Real.exp (c / 4)) with hK0
  have hK00 : 0 ≤ K₀ := by positivity
  have hwt : ∀ n : ℕ, (1 + (n : ℝ)) ^ D ≤ K₀ * Real.exp (c / 2 * n) := by
    intro n
    have h := YMFlow.Lib.Series.one_add_rpow_le_exp hc D (r := n) (Nat.cast_nonneg n)
    have h2 : (1 + (n : ℝ)) ^ D ≤ (1 + 2 * (n : ℝ)) ^ D :=
      Real.rpow_le_rpow (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hD
    refine h2.trans (h.trans (le_of_eq ?_))
    rw [show c * (n : ℝ) / 2 = c / 2 * n by ring]
  refine ⟨K₀ * B, mul_nonneg hK00 hB0, fun W L e => ?_⟩
  obtain ⟨hs, hle⟩ := wrow hB0 (hK Cj W) (liftLink e)
  set w : Link ℤ → ℝ := fun f' => Real.exp (c / 2 * ldist (liftLink e) f') * |W.kernel (liftLink e) f'|
    with hw
  have hfib := hs.hasSum.tsum_fiberwise (projLink L)
  have hsum : ∑ f : Link (Torus L), ∑' b : (projLink L ⁻¹' {f}), w b = ∑' f', w f' :=
    (hasSum_fintype _).unique hfib
  have hterm : ∀ f : Link (Torus L), (1 + (ldist e f : ℝ)) ^ D * |perKern L L W.kernel e f| ≤
      K₀ * ∑' b : (projLink L ⁻¹' {f}), w b := by
    intro f
    have hsb : Summable fun b : (projLink L ⁻¹' {f}) => w b := hs.subtype _
    have hle1 : ∀ b : (projLink L ⁻¹' {f}),
        ‖(1 + (ldist e f : ℝ)) ^ D * W.kernel (liftLink e) b‖ ≤ K₀ * w b := by
      rintro ⟨b, rfl⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), hw, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((weight_mono (ldist_proj_le e b) hD).trans (hwt _)) (abs_nonneg _)
    unfold perKern
    have heq : (1 + (ldist e f : ℝ)) ^ D * |∑' f' : (projLink L ⁻¹' {f}), W.kernel (liftLink e) f'| =
        ‖∑' f' : (projLink L ⁻¹' {f}), (1 + (ldist e f : ℝ)) ^ D * W.kernel (liftLink e) f'‖ := by
      rw [tsum_mul_left, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (zero_le_one.trans (one_le_weight (ldist e f) hD))]
    rw [heq, ← tsum_mul_left]
    exact tsum_of_norm_bounded (hsb.mul_left K₀).hasSum hle1
  calc _ ≤ ∑ f : Link (Torus L), K₀ * ∑' b : (projLink L ⁻¹' {f}), w b :=
        Finset.sum_le_sum fun f _ => hterm f
    _ = K₀ * ∑' f', w f' := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hK00

/-- The block of the form of a local action is its periodic kernel times the identity. -/
theorem perFormBlock_eq {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) (e f : Link (Torus L))
    (a b : LieIdx N) : perFormBlock L (coverForm W.a 2 (by norm_num)) e f a b =
      perKern L L W.kernel e f * inner ℝ (lieBasis N a) (lieBasis N b) := by
  unfold perFormBlock perKern
  rw [← tsum_mul_right]
  exact tsum_congr fun f' => YMFlow.Lib.Resolvent.coverForm_scalar W (coverForm_eq_hessian' W)
    (coverForm_summable W) _ _ _ _

/-- The bound of the rows of `D²w(0)` in the form used by `schur_form`. -/
theorem w_hess_le {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) (e f : Link (Torus L)) (X Y : Lie N) :
    |iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) 0
      ![atLink e X, atLink f Y]| ≤ |perKern L L W.kernel e f| * (‖X‖ * ‖Y‖) := by
  rw [psi_hess_atLink, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg _)

theorem w_row {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (W : LocalTerms N c Cj) (L : ℕ+) (e : Link (Torus L)),
      ∑ f, |perKern L L W.kernel e f| ≤ S := by
  obtain ⟨S, hS, h⟩ := kern_row (N := N) hc Cj (D := 0) le_rfl
  exact ⟨S, hS, fun W L e => by simpa using h W L e⟩

section Ball

variable {r C : ℝ} (hch : ChartBound N r C) (hC : 0 ≤ C) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+)

include hch hC in
/-- The first derivative of one term, at a field which is bounded by `κ‖B‖²` link by link. -/
theorem wterm_d1_le (p : Pt (Torus L) × Finset (Link ℤ)) {A : Field (Torus L) (Lie N)} (hA : ‖A‖ < r)
    {κ : ℝ} {B u : Field (Torus L) (Lie N)} (hu : ∀ e, ‖u e‖ ≤ κ * ‖B e‖ ^ 2) :
    |iteratedFDeriv ℝ 1 (wterm W p) A ![u]| ≤ C * κ * ((cNorm (W.a p.2) p.2 3).toReal *
      ∑ f ∈ p.2, ‖B (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2) := by
  have hM : ∀ (V' : Field ℤ (SU N)) (m : ℕ), m ≤ 3 →
      ‖derivX (W.a p.2) p.2 V' m‖ ≤ (cNorm (W.a p.2) p.2 3).toReal :=
    fun V' m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (cNorm_ne_top W p.2 3) V' hm
  obtain ⟨h1, h2⟩ := hch ℤ p.2 (W.a p.2) (W.dep p.2) (W.smooth p.2) 1 _ hM (piX p.1 p.2 A)
    ((norm_piX_apply_le _ _ A).trans_lt hA)
  have e : iteratedFDeriv ℝ 1 (wterm W p) A ![u] =
      iteratedFDeriv ℝ 1 (chart (W.a p.2) p.2 1) (piX p.1 p.2 A) (fun _ => piX p.1 p.2 u) := by
    have h := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (piX p.1 p.2) h1 (i := 1) (by norm_num)
    change iteratedFDeriv ℝ 1 (chart (W.a p.2) p.2 1 ∘ piX p.1 p.2) A ![u] = _
    rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i; rfl
  have hpi : ‖piX p.1 p.2 u‖ ≤ κ * ∑ f ∈ p.2, ‖B (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hnn : ∀ f ∈ p.2, 0 ≤ κ * ‖B (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 :=
      fun f _ => (norm_nonneg _).trans (hu _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hnn)).2 fun f => ?_
    exact (hu _).trans (Finset.single_le_sum hnn f.2)
  have hCM : 0 ≤ C * (cNorm (W.a p.2) p.2 3).toReal := mul_nonneg hC ENNReal.toReal_nonneg
  rw [e, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [Finset.univ_unique, Finset.prod_singleton]
  calc _ ≤ C * (cNorm (W.a p.2) p.2 3).toReal *
        (κ * ∑ f ∈ p.2, ‖B (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2) :=
        mul_le_mul (h2 1 (by norm_num)) hpi (norm_nonneg _) hCM
    _ = _ := by ring

include hch hC in
/-- `|Dw(A)u| ≤ C κ Σ_X ‖W(X)‖|X| ‖B‖²` if `|u_e| ≤ κ|B_e|²`. -/
theorem w_d1_le {A : Field (Torus L) (Lie N)} (hA : ‖A‖ < r) {κ : ℝ} (hκ : 0 ≤ κ)
    {B u : Field (Torus L) (Lie N)} (hu : ∀ e, ‖u e‖ ≤ κ * ‖B e‖ ^ 2) :
    |fderiv ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A u| ≤
      C * (∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * X.card) * κ * ∑ e, ‖B e‖ ^ 2 := by
  have e1 : fderiv ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A u =
      iteratedFDeriv ℝ 1 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A ![u] := by
    rw [iteratedFDeriv_one_apply]; rfl
  rw [e1, psi_iteratedFDeriv hch hC W L hA (by norm_num),
    eval_tsum _ (summable_wterm_deriv hch hC W L hA (k := 1) (by norm_num)).of_norm, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded ((summable_gamma W L B).mul_left (C * κ)).hasSum fun p => ?_).trans ?_
  · rw [Real.norm_eq_abs]; exact wterm_d1_le hch hC W L p hA hu
  rw [tsum_mul_left]
  calc _ ≤ C * κ * ((∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * X.card) * ∑ e, ‖B e‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (tsum_gamma_le W L B) (mul_nonneg hC hκ)
    _ = _ := by ring

end Ball

/-- The sum `Σ_X ‖W(X)‖_{C³}|X|` is bounded uniformly in the action. -/
theorem card_sum_le {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ W : LocalTerms N c Cj,
    ∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * (X.card : ℝ) ≤ Q := by
  obtain ⟨K, hK0, hK⟩ := YMFlow.Lib.Graphs.pow_le_mul_exp hc 1
  exact ⟨K * (ENNReal.ofReal (Cj 3)).toReal, by positivity, fun W =>
    YMFlow.Lib.Taylor.tsum_card_le W 3 hK0.le hK⟩

/-- **The action part in the coordinates of `LinkMap`**. -/
theorem w_second {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (W : LocalTerms N c Cj) (L : ℕ+) (A : Field (Torus L) (Lie N)), ‖A‖ < r →
      ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A ∧
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ 1 → ∀ B v u : Field (Torus L) (Lie N), (∀ e, ‖v e - B e‖ ≤ κ * ‖B e‖) →
        (∀ e, ‖u e‖ ≤ κ * ‖B e‖ ^ 2) →
        |iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A ![v, v] +
            fderiv ℝ (fun A : Field (Torus L) (Lie N) => W.onTorus (expField A)) A u -
            ∑ e, ∑ f, perKern L L W.kernel e f * inner ℝ (B e) (B f)| ≤
          C * (‖A‖ + κ) * ∑ e, ‖B e‖ ^ 2 := by
  obtain ⟨r, hr, C₀, hC₀, hch⟩ := YMFlow.Lib.SUChart.exists_chart_bound (N := N) 3
  obtain ⟨S, hS, hrow⟩ := w_row (N := N) hc Cj
  obtain ⟨Q, hQ, hcard⟩ := card_sum_le (N := N) hc Cj
  have hch' : ChartBound N r C₀ := hch
  refine ⟨r, 4 * (C₀ * Q) + 3 * S, hr, by positivity, fun W L A hA =>
    ⟨psi_contDiffAt hch' hC₀ W L hA, fun κ hκ0 hκ1 B v u hv hu => ?_⟩⟩
  set ψ := fun A : Field (Torus L) (Lie N) => W.onTorus (expField A) with hψ
  set S₂ : ℝ := ∑ e, ‖B e‖ ^ 2 with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => by positivity
  set T := iteratedFDeriv ℝ 2 ψ 0 with hT
  have hC2 : ContDiffAt ℝ 2 ψ 0 := psi_contDiffAt_zero W L
  have hv2 : ∀ e, ‖v e‖ ≤ 2 * ‖B e‖ := fun e => by
    have h1 := norm_add_le (v e - B e) (B e)
    rw [sub_add_cancel] at h1
    nlinarith [hv e, norm_nonneg (B e)]
  have hv2s : ∑ e, ‖v e‖ ^ 2 ≤ 4 * S₂ := by
    rw [hS₂, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by nlinarith [hv2 e, norm_nonneg (B e), norm_nonneg (v e)]
  have hQ' := mul_le_mul_of_nonneg_left (hcard W) hC₀
  have hCQ : 0 ≤ C₀ * Q := mul_nonneg hC₀ hQ
  have t1 : |iteratedFDeriv ℝ 2 ψ A ![v, v] - T ![v, v]| ≤ C₀ * Q * ‖A‖ * (4 * S₂) :=
    (psi_lip hch' hC₀ W L hA v).trans (mul_le_mul (mul_le_mul_of_nonneg_right hQ' (norm_nonneg _)) hv2s
      (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hCQ (norm_nonneg _)))
  have t2 : |fderiv ℝ ψ A u| ≤ C₀ * Q * κ * S₂ :=
    (w_d1_le hch' hC₀ W L hA hκ0 hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ' hκ0) hS₂0)
  have hdiff : T ![v, v] - T ![B, B] = T ![v - B, v] + T ![B, v - B] := by
    simp only [hT, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, sub_apply]
    ring
  have hg := fun e f X Y => w_hess_le W L e f X Y
  have t3 : |T ![v - B, v]| ≤ κ * 2 * S * S₂ :=
    schur_form (hess_symm hC2) (fun _ _ => abs_nonneg _) hg (hrow W L) (x := fun e => ‖B e‖)
      (fun _ => norm_nonneg _) hκ0 (by norm_num) hv hv2
  have t4 : |T ![B, v - B]| ≤ 1 * κ * S * S₂ :=
    schur_form (hess_symm hC2) (fun _ _ => abs_nonneg _) hg (hrow W L) (x := fun e => ‖B e‖)
      (fun _ => norm_nonneg _) zero_le_one hκ0 (fun e => by rw [one_mul]) hv
  rw [← psi_hess W L B]
  have hid : iteratedFDeriv ℝ 2 ψ A ![v, v] + fderiv ℝ ψ A u - T ![B, B] =
      (iteratedFDeriv ℝ 2 ψ A ![v, v] - T ![v, v]) + fderiv ℝ ψ A u + (T ![v - B, v] + T ![B, v - B]) := by
    rw [← hdiff]; ring
  rw [hid]
  have tri := abs_add_three (iteratedFDeriv ℝ 2 ψ A ![v, v] - T ![v, v]) (fderiv ℝ ψ A u)
    (T ![v - B, v] + T ![B, v - B])
  have tri2 := abs_add_le (T ![v - B, v]) (T ![B, v - B])
  have hA0 := norm_nonneg A
  have p1 : 0 ≤ C₀ * Q * κ * S₂ := by positivity
  have p2 : 0 ≤ S * ‖A‖ * S₂ := by positivity
  calc _ ≤ C₀ * Q * ‖A‖ * (4 * S₂) + C₀ * Q * κ * S₂ + (κ * 2 * S * S₂ + 1 * κ * S * S₂) := by linarith
    _ ≤ _ := by nlinarith

/-- `|Σ K^Λ(e,f)⟨B_e,B_f⟩| ≤ S‖B‖²`. -/
theorem kform_le {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ (W : LocalTerms N c Cj) (L : ℕ+) (B : Field (Torus L) (Lie N)),
      |∑ e, ∑ f, perKern L L W.kernel e f * inner ℝ (B e) (B f)| ≤ S * ∑ e, ‖B e‖ ^ 2 := by
  obtain ⟨S, hS, hrow⟩ := w_row (N := N) hc Cj
  refine ⟨S, hS, fun W L B => ?_⟩
  rw [← psi_hess W L B]
  refine (schur_form (hess_symm (psi_contDiffAt_zero W L)) (fun _ _ => abs_nonneg _)
    (fun e f X Y => w_hess_le W L e f X Y) (hrow W L) (x := fun e => ‖B e‖)
      (fun _ => norm_nonneg _) zero_le_one zero_le_one (fun e => by rw [one_mul])
        (fun e => by rw [one_mul])).trans (le_of_eq (by ring))

end YMFlow.M456.Proofs.CgmMatrix
