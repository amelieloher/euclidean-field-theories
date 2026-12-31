module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S20.Weights.Fibre
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Weak
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The quartic cumulant tested with a product of kernels

Paper `paper/phi44eps.tex`, lines 9088–9100 (Step 3 of the proof of Lemma 20.11). For two kernels `K`, `C` on the torus, `tri K C v = ∑_w K(w - v₁) C(w - v₃) C(w - v₄)`. The tree `Π_R` tested with
`tri K C` is `∑_w (P_R * K)(w) (P_R * C)(w)²`, with the periodisation of the profile (`hasSum_tree`). The remainder `μ₂ - 6g_R Π_R` is tested with a Lipschitz function on `ℝ³ × ℝ³` that extends the values of
`tri K C` at the points of the scaled lattice (McShane's extension; `remainder_test`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

variable {N : ℕ} [NeZero N]

/-- `∑_w K(w - v₁) C(w - v₃) C(w - v₄)`: the product of the three kernels that are attached to the points `1`, `3`, `4` of a configuration of four points. -/
@[expose] def tri (K C : TorusField N) (v : Fin 4 → TorusSite N) : ℝ := ∑ w, K (w - v 0) * (C (w - v 2) * C (w - v 3))

theorem tri_add (K C : TorusField N) (v : Fin 4 → TorusSite N) (a : TorusSite N) : tri K C (fun i => v i + a) = tri K C v := by
  rw [tri, tri]
  refine (Equiv.sum_comp (Equiv.addRight a) fun w => K (w - (v 0 + a)) * (C (w - (v 2 + a)) * C (w - (v 3 + a)))).symm.trans (sum_congr rfl fun w _ => ?_)
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]

/-! ### Products over the points of a configuration -/

private theorem hasSum_prod_fin {X : Type*} (m : ℕ) : ∀ (f : Fin m → X → ℝ) (s : Fin m → ℝ) (_ : ∀ i, HasSum (f i) (s i)),
    HasSum (fun v : Fin m → X => ∏ i, f i (v i)) (∏ i, s i) := by
  induction m with
  | zero =>
    intro f s h
    have h1 : HasSum (fun _ : Fin 0 → X => (1 : ℝ)) 1 := hasSum_unique _
    rw [Fin.prod_univ_zero]
    exact h1.congr_fun fun v => Fin.prod_univ_zero _
  | succ m ih =>
    intro f s h
    have h1 := ih (fun i => f i.succ) (fun i => s i.succ) fun i => h i.succ
    have h2 := Coupling.hasSum_mul_pair (h 0) h1
    rw [← Fin.prod_univ_succ s] at h2
    let e : X × (Fin m → X) ≃ (Fin (m + 1) → X) := Fin.consEquiv (fun _ : Fin (m + 1) => X)
    have h3 : HasSum ((fun v : Fin (m + 1) → X => ∏ i, f i (v i)) ∘ e) (∏ i, s i) := by
      refine h2.congr_fun fun p => ?_
      change ∏ i, f i (Fin.cons (α := fun _ => X) p.1 p.2 i) = f 0 p.1 * ∏ i, f (Fin.succ i) (p.2 i)
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    exact e.hasSum_iff.mp h3

private def starCoords : (PinnedFamily Site 4 × Site) ≃ (Fin 4 → Site) where
  toFun p i := p.1.1 i - p.2
  invFun v := (⟨fun i => v i - v 0, fun i hi => by
    rw [show i = 0 from Fin.ext hi]
    exact sub_self _⟩, -v 0)
  left_inv p := by
    have h := p.1.2 0 rfl
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change p.1.1 i - p.2 - (p.1.1 0 - p.2) = p.1.1 i
      rw [h]
      abel
    · change -(p.1.1 0 - p.2) = p.2
      rw [h, zero_sub, neg_neg]
  right_inv v := by
    funext i
    change v i - v 0 - -v 0 = v i
    abel

omit [NeZero N] in
private theorem torusProj_sub' (x y : Site) : torusProj N (x - y) = torusProj N x - torusProj N y := by
  funext i
  simp [torusProj]

/-- A function on the torus tested with a function on the lattice. -/
theorem hasSum_periodic {q : Site → ℝ} {P : TorusField N} (hP : MovingWeights.IsPeriodisation q P) (F : TorusField N) :
    HasSum (fun z => q z * F (torusProj N z)) (∑ y, F y * P y) := by
  classical
  refine (hasSum_sum fun y (_ : y ∈ univ) => (hP y).mul_left (F y)).congr_fun fun z => ?_
  rw [sum_eq_single (torusProj N z) (fun y _ hy => by rw [ite_eq_right hy.symm, mul_zero]) (fun h => absurd (mem_univ _) h), ite_eq_left rfl, mul_comm]

/-- **The tree tested with three kernels.** `P` is the periodisation of the weights `G_R/χ_R` of `P_R`. -/
theorem hasSum_tree {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hq : HasSum (profileWeight ε g lam R) 1) {P : TorusField N} (hP : MovingWeights.IsPeriodisation (profileWeight ε g lam R) P) (K C : TorusField N) :
    HasSum (fun x : PinnedFamily Site 4 => quarticTree ε g lam R x.1 * tri K C fun i => torusProj N (x.1 i))
      (∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2) := by
  set q := profileWeight ε g lam R with hqd
  have h1 (w : TorusSite N) : HasSum (fun v : Fin 4 → Site => (∏ i, q (v i)) * (K (w - torusProj N (v 0)) * (C (w - torusProj N (v 2)) * C (w - torusProj N (v 3)))))
      ((∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2) := by
    have h := hasSum_prod_fin 4 ![fun z => q z * K (w - torusProj N z), q, fun z => q z * C (w - torusProj N z), fun z => q z * C (w - torusProj N z)]
      ![∑ y, K (w - y) * P y, 1, ∑ y, C (w - y) * P y, ∑ y, C (w - y) * P y] fun i => by
        fin_cases i
        · exact hasSum_periodic hP fun y => K (w - y)
        · exact hq
        · exact hasSum_periodic hP fun y => C (w - y)
        · exact hasSum_periodic hP fun y => C (w - y)
    have h2 : (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2 =
        ∏ i, ![∑ y, K (w - y) * P y, 1, ∑ y, C (w - y) * P y, ∑ y, C (w - y) * P y] i := by
      simp [Fin.prod_univ_four]
      ring
    rw [h2]
    refine h.congr_fun fun v => ?_
    simp [Fin.prod_univ_four]
    ring
  have h2 : HasSum (fun v : Fin 4 → Site => (∏ i, q (v i)) * tri K C fun i => torusProj N (v i)) (∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2) := by
    refine (hasSum_sum fun w (_ : w ∈ univ) => h1 w).congr_fun fun v => ?_
    rw [tri, mul_sum]
  have h3 := starCoords.hasSum_iff.mpr h2
  refine h3.prod_fiberwise fun x => ?_
  have h4 := (h3.summable.prod_factor x).hasSum
  have h5 : (∑' w : Site, (∏ i, q (starCoords (x, w) i)) * tri K C fun i => torusProj N (starCoords (x, w) i)) = quarticTree ε g lam R x.1 * tri K C fun i => torusProj N (x.1 i) := by
    rw [quarticTree, starShape, ← tsum_mul_right]
    refine tsum_congr fun w => ?_
    have h6 : (fun i => torusProj N (starCoords (x, w) i)) = fun i => torusProj N (x.1 i) + torusProj N (-w) := by
      funext i
      change torusProj N (x.1 i - w) = _
      rw [torusProj_sub']
      funext k
      simp [torusProj, sub_eq_add_neg]
    rw [h6, tri_add]
    rfl
  exact h5 ▸ h4

/-! ### The extension of a function on the scaled lattice -/

private theorem scaledSite_injective {R : ℝ} (hR : 0 < R) : Function.Injective (scaledSite R) := fun x y h => by
  have h1 := smul_right_injective Space (inv_ne_zero hR.ne') h
  funext i
  have h2 := congrArg (fun v : Space => v i) h1
  simpa [siteToSpace] using h2

private theorem scaledSite_sub (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext i
  simp [scaledSite, siteToSpace, mul_sub]

/-- A function of two sites with the Lipschitz constant `L` at the scale `R` is `2L` times a Lipschitz test of configurations of four points, at the points of the lattice. -/
theorem exists_test {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (ψ : Site → Site → ℝ)
    (h : ∀ a b a' b' : Site, |ψ a b - ψ a' b'| ≤ L * (‖scaledSite R a - scaledSite R a'‖ + ‖scaledSite R b - scaledSite R b'‖)) :
    ∃ f : (Fin 4 → Space) → ℝ, IsLipschitzTest f ∧ ∀ x : Fin 4 → Site, 2 * L * f (fun i => scaledSite R (x i)) = ψ (x 2 - x 0) (x 3 - x 0) := by
  let ι : Site × Site → Space × Space := fun p => (scaledSite R p.1, scaledSite R p.2)
  have hι : Function.Injective ι := fun p q hpq => Prod.ext (scaledSite_injective hR (congrArg Prod.fst hpq)) (scaledSite_injective hR (congrArg Prod.snd hpq))
  let e : Space × Space → ℝ := Function.extend ι (fun p => ψ p.1 p.2) 0
  have he (p : Site × Site) : e (ι p) = ψ p.1 p.2 := hι.extend_apply _ _ p
  have h1 : LipschitzOnWith (Real.toNNReal (2 * L)) e (Set.range ι) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [he, he, Real.dist_eq, Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
    refine (h _ _ _ _).trans ?_
    have h2 := le_max_left (dist (ι p).1 (ι q).1) (dist (ι p).2 (ι q).2)
    have h3 := le_max_right (dist (ι p).1 (ι q).1) (dist (ι p).2 (ι q).2)
    simp only [dist_eq_norm, ι] at h2 h3 ⊢
    nlinarith
  obtain ⟨F, hF, hFe⟩ := h1.extend_real
  refine ⟨fun z => F (z 2 - z 0, z 3 - z 0) / (2 * L), ⟨fun z c => by simp only [add_sub_add_right_eq_sub], fun z z' => ?_⟩, fun x => ?_⟩
  · have h2 := hF.dist_le_mul (z 2 - z 0, z 3 - z 0) (z' 2 - z' 0, z' 3 - z' 0)
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Prod.dist_eq] at h2
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * L), div_le_iff₀ (by positivity), mul_comm _ (2 * L)]
    refine h2.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity))
    · rw [dist_eq_norm, Fin.sum_univ_four, show z 2 - z 0 - (z' 2 - z' 0) = (z 2 - z' 2) - (z 0 - z' 0) by abel]
      linarith [norm_sub_le (z 2 - z' 2) (z 0 - z' 0), norm_nonneg (z 1 - z' 1), norm_nonneg (z 3 - z' 3)]
    · rw [dist_eq_norm, Fin.sum_univ_four, show z 3 - z 0 - (z' 3 - z' 0) = (z 3 - z' 3) - (z 0 - z' 0) by abel]
      linarith [norm_sub_le (z 3 - z' 3) (z 0 - z' 0), norm_nonneg (z 1 - z' 1), norm_nonneg (z 2 - z' 2)]
  · have h2 := hFe (Set.mem_range_self (x 2 - x 0, x 3 - x 0))
    rw [he] at h2
    simp only [ι, scaledSite_sub] at h2
    rw [mul_div_cancel₀ _ (by positivity : 2 * L ≠ 0), ← h2]

/-- The remainder `μ₂ - 6g_R Π_R` tested with a function of two differences. -/
theorem remainder_test {ε : ℝ} {g : ℝ≥0∞} {lam R Cw L : ℝ} (hCw : 0 ≤ Cw) (hR : 0 < R) (hL : 0 < L) (hw : WeakBounds Cw ε g lam R) (ψ : Site → Site → ℝ)
    (h : ∀ a b a' b' : Site, |ψ a b - ψ a' b'| ≤ L * (‖scaledSite R a - scaledSite R a'‖ + ‖scaledSite R b - scaledSite R b'‖)) :
    |∑' x : PinnedFamily Site 4, quarticRemainder ε g lam R x.1 * ψ (x.1 2 - x.1 0) (x.1 3 - x.1 0)| ≤ 2 * L * (Cw * runningCoupling ε g lam R ^ 2) := by
  obtain ⟨f, hf, he⟩ := exists_test hR hL ψ h
  have h1 (u : (Fin 4 → Space) → ℝ) (hu : IsLipschitzTest u) : shapeIntegral R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) u ≤ Cw * runningCoupling ε g lam R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCw (sq_nonneg _))).1 (le_trans (le_iSup₂ (f := fun (f : (Fin 4 → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R (quarticRemainder ε g lam R) f)) u hu) hw.quarticShape)
  have h2 : ∑' x : PinnedFamily Site 4, quarticRemainder ε g lam R x.1 * ψ (x.1 2 - x.1 0) (x.1 3 - x.1 0) = 2 * L * shapeIntegral R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) f := by
    rw [shapeIntegral, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← he]
    ring
  have h3 : shapeIntegral R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) (fun z => -f z) = -shapeIntegral R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) f := by
    rw [shapeIntegral, shapeIntegral, ← tsum_neg]
    exact tsum_congr fun x => by ring
  have h4 : IsLipschitzTest fun z => -f z := ⟨fun z c => congrArg Neg.neg (hf.1 z c), fun z z' => by rw [neg_sub_neg, abs_sub_comm]; exact hf.2 z z'⟩
  have h5 := h1 _ h4
  rw [h3] at h5
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * L)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h1 f hf⟩) (by positivity)

theorem summable_tri {ε : ℝ} {g : ℝ≥0∞} {lam R A : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {K C : TorusField N} (hA : ∀ v, |tri K C v| ≤ A) :
    Summable fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1 * tri K C fun i => torusProj N (x.1 i) := by
  obtain ⟨h5, c, hc, h6⟩ := (shapeSeries ε g lam R hp hR hχ).shape 2 (by norm_num)
  refine Summable.of_norm_bounded (h6.mul_right A) fun x => ?_
  have h7 : 1 ≤ Real.exp (c * familyNorm x.1) := Real.one_le_exp (mul_nonneg hc.le (Real.iSup_nonneg fun _ => norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h5 _)]
  exact mul_le_mul (le_mul_of_one_le_right (h5 _) h7) (hA _) (abs_nonneg _) (mul_nonneg (h5 _) (Real.exp_pos _).le)

/-- **The critical quartic cumulant tested with three kernels.** `P` is the periodisation of the two-point function. -/
theorem quartic_test {ε : ℝ} {g : ℝ≥0∞} {lam R Cw L A : ℝ} (hCw : 0 ≤ Cw) (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hL : 0 < L) (hw : WeakBounds Cw ε g lam R)
    {P : TorusField N} (hP : MovingWeights.IsPeriodisation (twoPoint (cutLaw ε g lam R 0)) P) {K C : TorusField N} (hA : ∀ v, |tri K C v| ≤ A)
    (h : ∀ a b a' b' : Site, |tri K C (fun i => torusProj N ((![0, 0, a, b] : Fin 4 → Site) i)) - tri K C (fun i => torusProj N ((![0, 0, a', b'] : Fin 4 → Site) i))| ≤
      L * (‖scaledSite R a - scaledSite R a'‖ + ‖scaledSite R b - scaledSite R b'‖)) :
    |∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 * tri K C (fun i => torusProj N (x.1 i)) -
        6 * runningCoupling ε g lam R * cutChi ε g lam R * R ^ (-ε) * ∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2| ≤
      cutChi ε g lam R ^ 4 * R ^ (-ε) * (2 * L * (Cw * runningCoupling ε g lam R ^ 2)) := by
  have hs := shapeSeries ε g lam R hp hR hχ
  have hX := hs.chi_pos
  set X := cutChi ε g lam R with hXd
  have hRe : 0 < R ^ ε := Real.rpow_pos_of_pos hR _
  have hRi : R ^ (-ε) = (R ^ ε)⁻¹ := Real.rpow_neg hR.le _
  have hV (x : PinnedFamily Site 4) : shapeWeight ε g lam R x.1 = R ^ ε / X ^ 4 * signedCumulant (cutLaw ε g lam R 0) x.1 := by
    have e2 := shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 2 x.1
    rw [InsertionResponse.rpow_two] at e2
    exact e2
  -- the tree
  have hP' : MovingWeights.IsPeriodisation (profileWeight ε g lam R) fun y => X⁻¹ * P y := by
    refine fun y => ((hP y).mul_left X⁻¹).congr_fun fun z => ?_
    rw [profileWeight, div_eq_inv_mul, ← hXd]
    split_ifs <;> simp
  have h1 := hasSum_tree hs.profile.2 hP' K C
  have h2 : ∑ w, (∑ y, K (w - y) * (X⁻¹ * P y)) * (∑ y, C (w - y) * (X⁻¹ * P y)) ^ 2 = (X ^ 3)⁻¹ * ∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2 := by
    have h3 (F : TorusField N) (w : TorusSite N) : ∑ y, F (w - y) * (X⁻¹ * P y) = X⁻¹ * ∑ y, F (w - y) * P y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [h3, h3]
    ring
  rw [h2] at h1
  -- the sum
  have h4 := summable_tri hp hR hχ hA
  have h5 := remainder_test hCw hR hL hw (fun a b => tri K C fun i => torusProj N ((![0, 0, a, b] : Fin 4 → Site) i)) h
  have h6 (x : PinnedFamily Site 4) : (tri K C fun i => torusProj N ((![0, 0, x.1 2 - x.1 0, x.1 3 - x.1 0] : Fin 4 → Site) i)) = tri K C fun i => torusProj N (x.1 i) := by
    have h0 : x.1 0 = 0 := x.2 0 rfl
    simp [tri, h0]
  simp only [h6] at h5
  have h7 : ∑' x : PinnedFamily Site 4, quarticRemainder ε g lam R x.1 * tri K C (fun i => torusProj N (x.1 i)) =
      R ^ ε / X ^ 4 * (∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 * tri K C (fun i => torusProj N (x.1 i))) -
        6 * runningCoupling ε g lam R * ((X ^ 3)⁻¹ * ∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2) := by
    refine (((h4.hasSum.mul_left (R ^ ε / X ^ 4)).sub (h1.mul_left (6 * runningCoupling ε g lam R))).congr_fun fun x => ?_).tsum_eq
    rw [quarticRemainder, hV]
    ring
  rw [h7] at h5
  set V := ∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1 * tri K C (fun i => torusProj N (x.1 i))
  set T := ∑ w, (∑ y, K (w - y) * P y) * (∑ y, C (w - y) * P y) ^ 2
  have h8 : V - 6 * runningCoupling ε g lam R * X * R ^ (-ε) * T = X ^ 4 * R ^ (-ε) * (R ^ ε / X ^ 4 * V - 6 * runningCoupling ε g lam R * ((X ^ 3)⁻¹ * T)) := by
    rw [hRi]
    field_simp
  have h9 : 0 < X ^ 4 * R ^ (-ε) := mul_pos (pow_pos hX 4) (Real.rpow_pos_of_pos hR _)
  rw [h8, abs_mul, abs_of_pos h9]
  exact mul_le_mul_of_nonneg_left h5 h9.le

end Phi44Eps.Proofs.LongWave
