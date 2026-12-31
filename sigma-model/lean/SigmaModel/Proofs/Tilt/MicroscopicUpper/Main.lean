module

public import SigmaModel.Statements.Tilt.Upper
public import SigmaModel.Proofs.Tilt.CumulantSum.Proof
public import SigmaModel.Proofs.Tilt.AxialBound.Proof
public import SigmaModel.Proofs.Tilt.AxialBound.LogMGF
public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Analytic
public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Torus
public import SigmaModel.Proofs.Tilt.MicroscopicUpper.Tests

/-!
# l.tilt.upper on the microscopic torus

Target: `TiltMicroscopicUpper.Stmt`, P2:L5232–5283, from the cumulant bound by the diameter
`TiltCumulantDiameter.Stmt` (P2:L5247–5254), which enters also through `TiltCumulantSum`.
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.TiltMicroscopicUpper

/-- The axial sub-Gaussian bound for one offset, with the second cumulant as variance,
P2:L5276–5280. -/
private theorem axial_offset {d R : ℕ} [NeZero R] (hd : 2 ≤ d) (hR : 3 ≤ R) {β : ℝ}
    (hβ : 0 ≤ β) (e : Sph (d + 1)) (w : Site R R → ℝ) (hw : ∀ y, 0 ≤ w y) (t K : ℝ)
    (Y : Config (Site R R) (d + 1) → ℝ)
    (hY : ∀ q, Y q = ∑ y, w y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫)
    (hK : ‖Bg.jointCumulant (torusLaw β R R (d + 1))
      (fun _ : Fin 2 => fun q => (Y q : ℂ))‖ ≤ K) :
    Real.log (∫ q, Real.exp (t * Y q) ∂torusLaw β R R (d + 1)) ≤ t ^ 2 * K / 2 := by
  have : IsProbabilityMeasure (torusLaw β R R (d + 1)) :=
    isProbabilityMeasure_torusLaw (Nat.succ_pos d) β R R
  have h := TiltAxialBound.proof (d + 1) R (by omega) hR β hβ e w hw t
  dsimp only at h
  simp only [← hY] at h
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    two_pos.le)
  have hc : Continuous Y := by
    have he : Y = fun q => ∑ y, w y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫ := funext hY
    rw [he]
    exact continuous_finsetSum _ fun y _ => continuous_const.mul
      (continuous_const.inner (continuous_subtype_val.comp (continuous_apply y)))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hbound (q : Config (Site R R) (d + 1)) : |Y q| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM q (Set.mem_univ q)
  rw [← TiltAxialBound.iteratedDeriv_two_log_complexMGF _ Y hc.measurable M hbound]
  have h2 := iteratedDeriv_log_transform (torusLaw β R R (d + 1))
    (Y := fun q => (Y q : ℂ)) (by fun_prop) (M := M)
    (fun q => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbound q) 2 two_pos
  unfold ProbabilityTheory.complexMGF
  rw [h2]
  exact (Complex.re_le_norm _).trans hK

end SigmaModel.TiltMicroscopicUpper

namespace SigmaModel

open TiltMicroscopicUpper

/-- l.tilt.upper on the microscopic torus (P2:L5232–5283), from the diameter bound for the
cumulants. -/
theorem TiltMicroscopicUpper.proof_of (h : TiltCumulantDiameter.Stmt) :
    TiltMicroscopicUpper.Stmt := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨β₁, hβ₁, hD⟩ := h (d + 1) hn
  obtain ⟨β₂, _, hS⟩ := TiltCumulantSum.proof_of h (d + 1) hn
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro L hL a b ha hb M j A hAne u hu p hp
  obtain ⟨e, he⟩ := hu
  have : Nonempty A := hAne.coe_sort
  -- the splitting of the profile into the axial and the transverse part, P2:L5261
  let α : A → ℝ := fun o => ∑ i, u (o, i) * (e : Amb (d + 1)) i
  have hα (o : A) : 0 < α o := he o
  let w : A → Amb (d + 1) := fun o =>
    WithLp.toLp 2 (fun i => u (o, i)) - α o • (e : Amb (d + 1))
  have he1 : ‖(e : Amb (d + 1))‖ = 1 := norm_eq_of_mem_sphere e
  have hwe (o : A) : ⟪(e : Amb (d + 1)), w o⟫ = 0 := by
    have h1 : ⟪(e : Amb (d + 1)), WithLp.toLp 2 (fun i => u (o, i))⟫ = α o := by
      rw [PiLp.inner_apply]
      exact sum_congr rfl fun i _ => by simp
    simp only [w, inner_sub_right, inner_smul_right, h1, real_inner_self_eq_norm_sq, he1]
    ring
  have hsplit (o : A) (i : Fin (d + 1)) :
      u (o, i) = (α o • (e : Amb (d + 1))) i + w o i := by
    simp [w]
  -- the width of the rectangle
  obtain ⟨δ, hδ, hδ1, hδw⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ o : A, 3 * δ * ‖w o‖ ≤ α o := by
    let f : A → ℝ := fun o => α o / (3 * ‖w o‖ + 1)
    have hf (o : A) : 0 < f o := div_pos (hα o) (by positivity)
    have hmin : 0 < univ.inf' univ_nonempty f := (lt_inf'_iff _).2 fun o _ => hf o
    refine ⟨min 1 (univ.inf' univ_nonempty f), lt_min one_pos hmin, min_le_left _ _,
      fun o => ?_⟩
    have h1 : min 1 (univ.inf' univ_nonempty f) ≤ f o :=
      (min_le_right _ _).trans (inf'_le _ (mem_univ o))
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 3 * ‖w o‖ + 1 by positivity)).1 h1
    have h3 := (lt_min one_pos hmin).le
    nlinarith
  obtain ⟨l, hlog⟩ := log_mgf_le_cumulants δ hδ hδ1 p
  -- the bounded complex profiles
  let U : ℝ := ∑ o : A, ∑ i : Fin (d + 1),
    (|(α o • (e : Amb (d + 1))) i| + 6 * |w o i|)
  have hU : 0 ≤ U := sum_nonneg fun o _ => sum_nonneg fun i _ => by positivity
  have hUb (o : A) (i : Fin (d + 1)) :
      |(α o • (e : Amb (d + 1))) i| + 6 * |w o i| ≤ U :=
    (single_le_sum (f := fun i => |(α o • (e : Amb (d + 1))) i| + 6 * |w o i|)
      (fun _ _ => by positivity) (mem_univ i)).trans
      (single_le_sum (f := fun o => ∑ i, (|(α o • (e : Amb (d + 1))) i| + 6 * |w o i|))
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ o))
  choose CD cD hCD hcD hDb using fun k : ℕ =>
    hD L hL a b ha hb M j A U (k + 1) hU (Nat.succ_pos k)
  choose CS cS hCS hcS hSb using fun k : ℕ =>
    hS L hL a b ha hb M j A U (k + 1) hU (Nat.succ_pos k)
  let T : Finset ℕ := range (2 * l + 2 + p)
  have hT : T.Nonempty := nonempty_range_iff.2 (by omega)
  let K : ℝ := ∑ k ∈ T, (CS k + CD k)
  have hK : 0 ≤ K := sum_nonneg fun k _ => (add_pos (hCS k) (hCD k)).le
  have hKk (k : ℕ) (hk : k ∈ T) : CS k + CD k ≤ K :=
    single_le_sum (f := fun k => CS k + CD k) (fun k _ => (add_pos (hCS k) (hCD k)).le) hk
  let c : ℝ := T.inf' hT cS
  have hc : 0 < c := (lt_inf'_iff _).2 fun k _ => hcS k
  let K' : ℝ := K * (1 + (Fintype.card A : ℝ) ^ 2)
  have hK' : 0 ≤ K' := mul_nonneg hK (by positivity)
  have hKK' : K ≤ K' := le_mul_of_one_le_right hK (by nlinarith [sq_nonneg (Fintype.card A : ℝ)])
  obtain ⟨C, hC, hlog⟩ := hlog K' hK'
  refine ⟨C + K, c, by positivity, hc, ?_⟩
  intro β hβ J hJ haJ hbJ m hm _ _ _ X hX P hM I s t hs ht ht1 hsep Z
  have hβ1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 ≤ β := by linarith
  have hR : 3 ≤ m * L ^ J := le_mul_of_le_of_one_le hm (Nat.one_le_pow J L (by omega))
  have : IsProbabilityMeasure P := isProbabilityMeasure_torusLaw (Nat.succ_pos d) β _ _
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  have hN : (0 : ℝ) < I.card := by exact_mod_cast hIne.card_pos
  -- the tests as linear functionals of the spins
  let c₀ : ℝ := β ^ spinNu (d + 1) 1 / ((L ^ (J - j) : ℕ) : ℝ) ^ 2
  have hc₀ : 0 ≤ c₀ := div_nonneg (Real.rpow_nonneg hβ0 _) (sq_nonneg _)
  let S (x : Site m m) (o : A) : Finset (Site (m * L ^ J) (m * L ^ J)) :=
    square (Tilt.placed L (J - j) (Tilt.placed (R' := m * L ^ j) L j x o.1) (0 : Site 0 0))
      (L ^ (J - j))
  have hXS (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) (x : Site m m) (o : A) :
      X q (Tilt.placed L j x o.1) = c₀ • ∑ y ∈ S x o, (q y : Amb (d + 1)) := hX q _
  let ind (x : Site m m) (o : A) (y : Site (m * L ^ J) (m * L ^ J)) : ℝ :=
    if y ∈ S x o then c₀ else 0
  have hind (x : Site m m) (o : A) (y : Site (m * L ^ J) (m * L ^ J)) : 0 ≤ ind x o y := by
    dsimp only [ind]
    split_ifs
    exacts [hc₀, le_rfl]
  have hlin (v : A → Amb (d + 1)) (I' : Finset (Site m m))
      (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      ∑ x ∈ I', ∑ o : A, ⟪v o, X q (Tilt.placed L j x o.1)⟫ =
        ∑ y, ⟪∑ o : A, (∑ x ∈ I', ind x o y) • v o, (q y : Amb (d + 1))⟫ := by
    rw [sum_comm]
    simp only [sum_inner]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    simp only [hXS]
    exact sum_inner_smul_sum I' (fun x => S x o) c₀ (v o) (fun y => (q y : Amb (d + 1)))
  let ay (y : Site (m * L ^ J) (m * L ^ J)) : ℝ := ∑ o : A, (∑ x ∈ I, ind x o y) * α o
  let by_ (y : Site (m * L ^ J) (m * L ^ J)) : Amb (d + 1) :=
    ∑ o : A, (∑ x ∈ I, ind x o y) • w o
  have hay (y : Site (m * L ^ J) (m * L ^ J)) : 0 ≤ ay y :=
    sum_nonneg fun o _ => mul_nonneg (sum_nonneg fun x _ => hind x o y) (hα o).le
  have hby (y : Site (m * L ^ J) (m * L ^ J)) : ⟪(e : Amb (d + 1)), by_ y⟫ = 0 := by
    simp only [by_, inner_sum, inner_smul_right, hwe, mul_zero, sum_const_zero]
  have hab (y : Site (m * L ^ J) (m * L ^ J)) : 3 * δ * ‖by_ y‖ ≤ ay y := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    have h0 : 0 ≤ ∑ x ∈ I, ind x o y := sum_nonneg fun x _ => hind x o y
    rw [norm_smul, Real.norm_of_nonneg h0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hδw o) h0
  let Z0 (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) : ℝ :=
    ∑ y, ay y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫
  let W (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) : ℝ :=
    ∑ y, ⟪by_ y, (q y : Amb (d + 1))⟫
  have hZ0X (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      ∑ x ∈ I, ∑ o : A, ⟪α o • (e : Amb (d + 1)), X q (Tilt.placed L j x o.1)⟫ = Z0 q := by
    rw [hlin]
    refine sum_congr rfl fun y _ => ?_
    simp only [smul_smul, ← sum_smul, real_inner_smul_left, ay]
  have hWX (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      ∑ x ∈ I, ∑ o : A, ⟪w o, X q (Tilt.placed L j x o.1)⟫ = W q := hlin w I q
  have hspin (y : Site (m * L ^ J) (m * L ^ J)) :
      Continuous fun q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1) =>
        (q y : Amb (d + 1)) := continuous_subtype_val.comp (continuous_apply y)
  have hZ0c : Continuous Z0 :=
    continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_const.inner (hspin y))
  have hWc : Continuous W :=
    continuous_finsetSum _ fun y _ => continuous_const.inner (hspin y)
  -- the complex and the real tests
  have htest (z : ℂ) (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      ∑ x ∈ I, Tilt.complexTest L j A X (fun k =>
          (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + z * (w k.1 k.2 : ℂ)) x q =
        (Z0 q : ℂ) + z * (W q : ℂ) := by
    simp only [complexTest_eq L j A X (fun o => α o • (e : Amb (d + 1))) w z]
    rw [sum_add_distrib, ← mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hZ0X, hWX]
  have hUz (z : ℂ) (hz : ‖z‖ ≤ 6) (k : A × Fin (d + 1)) :
      ‖(((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + z * (w k.1 k.2 : ℂ)‖ ≤ U := by
    refine (norm_add_le _ _).trans (le_trans ?_ (hUb k.1 k.2))
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  -- cumulants of the sum, P2:L5247–5259
  have hsum (z : ℂ) (hz : ‖z‖ ≤ 6) (k : ℕ) (s' : ℝ) (hs' : 0 ≤ s')
      (hsep' : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → s' ≤ siteDist x y) :=
    hSb k _ (hUz z hz) β hβ2 J hJ haJ hbJ m hm X hX hM I s' hs' hsep'
  have hsumfun (z : ℂ) : (fun q => ∑ x ∈ I, Tilt.complexTest L j A X (fun k =>
        (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + z * (w k.1 k.2 : ℂ)) x q) =
      fun q => (Z0 q : ℂ) + z * (W q : ℂ) := funext (htest z)
  have hcum (z : ℂ) (hz : ‖z‖ ≤ 6) (k : ℕ) (hk : k ∈ T) :
      ‖Bg.jointCumulant P (fun _ : Fin (k + 1) => fun q => (Z0 q : ℂ) + z * (W q : ℂ))‖ ≤
        K * I.card := by
    have h1 := hsum z hz k 0 le_rfl fun _ _ _ _ _ => Nat.cast_nonneg _
    dsimp only at h1
    rw [hsumfun, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : ‖∑ x ∈ I, Bg.jointCumulant P (fun _ : Fin (k + 1) =>
        Tilt.complexTest L j A X (fun k =>
          (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + z * (w k.1 k.2 : ℂ)) x)‖ ≤
        CD k * I.card := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (CD k) fun x _ => ?_).trans_eq
        (by rw [nsmul_eq_mul, mul_comm]))
      refine (hDb k _ (hUz z hz) β hβ1 J hJ haJ hbJ m hm X hX hM fun _ => x).trans ?_
      refine mul_le_of_le_one_right (hCD k).le (Real.exp_le_one_iff.2 ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hcD k).le)
        (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Nat.cast_nonneg _)
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hKk k hk) (Nat.cast_nonneg _)
  -- the real axis, P2:L5276–5280
  have hreal (x : ℝ) (hx1 : -1 < x) (hx3 : x < 3) :
      Real.log (∫ q, Real.exp (t * (Z0 q + x * W q)) ∂P) ≤ K' * I.card * t ^ 2 := by
    have hxa : |x| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
    let v : A → Amb (d + 1) := fun o => α o • (e : Amb (d + 1)) + x • w o
    let Y (o : A) (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) : ℝ :=
      ∑ x' ∈ I, ⟪v o, X q (Tilt.placed L j x' o.1)⟫
    have hYsum (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
        t * (Z0 q + x * W q) = ∑ o, t * Y o q := by
      rw [← mul_sum, ← hZ0X, ← hWX]
      congr 1
      simp only [Y, v, inner_add_left, real_inner_smul_left, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_comm
      · exact sum_comm
    have hYc (o : A) : Continuous (Y o) := by
      have hc : Continuous fun q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1) => ∑ y, ⟪∑ o' : A,
          (∑ x' ∈ I, ind x' o' y) • (Pi.single o (v o) : A → Amb (d + 1)) o',
          (q y : Amb (d + 1))⟫ :=
        continuous_finsetSum _ fun y _ => continuous_const.inner (hspin y)
      refine hc.congr fun q => ?_
      rw [← hlin]
      refine sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_eq_single o fun o' ho' => by rw [Pi.single_eq_of_ne ho', inner_zero_left],
        Pi.single_eq_same]
    have hint (g : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1) → ℝ) (hg : Continuous g) :
        Integrable (fun q => Real.exp (g q)) P :=
      hg.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hone (o : A) : Real.log (∫ q, Real.exp (Fintype.card A * (t * Y o q)) ∂P) ≤
        (Fintype.card A * t) ^ 2 * (K * I.card) / 2 := by
      have hv : 0 < ⟪(e : Amb (d + 1)), v o⟫ := by
        have h1 : ⟪(e : Amb (d + 1)), v o⟫ = α o := by
          simp only [v, inner_add_right, inner_smul_right, hwe, real_inner_self_eq_norm_sq, he1]
          ring
        rw [h1]
        exact hα o
      have hv0 : 0 < ‖v o‖ := norm_pos_iff.2 fun h0 => by
        rw [h0, inner_zero_right] at hv
        exact lt_irrefl _ hv
      let eo : Sph (d + 1) := ⟨‖v o‖⁻¹ • v o, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv0.ne']⟩
      -- the second cumulant of one offset
      let uo : A × Fin (d + 1) → ℂ := fun k =>
        (((Pi.single o (v o) : A → Amb (d + 1)) k.1 k.2 : ℝ) : ℂ)
      have huo (k : A × Fin (d + 1)) : ‖uo k‖ ≤ U := by
        simp only [uo, Complex.norm_real, Real.norm_eq_abs]
        rcases eq_or_ne k.1 o with hk | hk
        · rw [hk, Pi.single_eq_same]
          refine le_trans ?_ (hUb o k.2)
          have h1 : v o k.2 = (α o • (e : Amb (d + 1))) k.2 + x * w o k.2 := by
            simp [v]
          rw [h1]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hxa (abs_nonneg _)
        · rw [Pi.single_eq_of_ne hk]
          simpa using hU
      have huoeq (x' : Site m m) (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
          Tilt.complexTest L j A X uo x' q =
            ((⟪v o, X q (Tilt.placed L j x' o.1)⟫ : ℝ) : ℂ) := by
        have h1 := complexTest_eq L j A X (Pi.single o (v o) : A → Amb (d + 1)) 0 0 x' q
        simp only [zero_mul, add_zero] at h1
        rw [h1]
        congr 1
        rw [Fintype.sum_eq_single o fun o' ho' => by
            rw [Pi.single_eq_of_ne ho', inner_zero_left], Pi.single_eq_same]
      have hsingle : (fun q => ∑ x' ∈ I, Tilt.complexTest L j A X uo x' q) =
          fun q => (Y o q : ℂ) := by
        funext q
        simp only [huoeq, Y, Complex.ofReal_sum]
      have h2 : ‖Bg.jointCumulant P (fun _ : Fin 2 => fun q => (Y o q : ℂ))‖ ≤ K * I.card := by
        have h2T : 1 ∈ T := mem_range.2 (by omega)
        have h1 := hSb 1 _ huo β hβ2 J hJ haJ hbJ m hm X hX hM I 0 le_rfl
          fun _ _ _ _ _ => Nat.cast_nonneg _
        dsimp only at h1
        rw [hsingle, mul_zero, Real.exp_zero, mul_one] at h1
        have h3 : ‖∑ x' ∈ I, Bg.jointCumulant P (fun _ : Fin (1 + 1) =>
            Tilt.complexTest L j A X uo x')‖ ≤ CD 1 * I.card := by
          refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (CD 1) fun x' _ => ?_).trans_eq
            (by rw [nsmul_eq_mul, mul_comm]))
          refine (hDb 1 _ huo β hβ1 J hJ haJ hbJ m hm X hX hM fun _ => x').trans ?_
          refine mul_le_of_le_one_right (hCD 1).le (Real.exp_le_one_iff.2 ?_)
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hcD 1).le)
            (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Nat.cast_nonneg _)
        refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h3).trans ?_)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hKk 1 h2T) (Nat.cast_nonneg _)
      have hax := axial_offset hd hR hβ0 eo (fun y => ‖v o‖ * ∑ x' ∈ I, ind x' o y)
        (fun y => mul_nonneg hv0.le (sum_nonneg fun x' _ => hind x' o y))
        (Fintype.card A * t) (K * I.card) (Y o) (fun q => by
          have h1 := sum_inner_smul_sum I (fun x' => S x' o) c₀ (v o)
            (fun y => (q y : Amb (d + 1)))
          simp only [← hXS] at h1
          refine h1.trans (sum_congr rfl fun y _ => ?_)
          simp only [eo, real_inner_smul_left, ind]
          rw [mul_comm ‖v o‖, mul_assoc, mul_inv_cancel_left₀ hv0.ne']) h2
      simpa only [mul_assoc] using hax
    have htY : Continuous fun q => ∑ o, t * Y o q :=
      continuous_finsetSum _ fun o _ => continuous_const.mul (hYc o)
    simp only [hYsum]
    refine (log_integral_exp_sum_le P (fun o q => t * Y o q)
      (fun o => hint _ (continuous_const.mul (continuous_const.mul (hYc o))))
      (hint _ htY)).trans ?_
    have hA0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hA0]
    refine (sum_le_sum fun o _ => hone o).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm _ (Fintype.card A : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    have h1 : 0 ≤ K * I.card * t ^ 2 :=
      mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (sq_nonneg _)
    have e1 : K' * I.card * t ^ 2 =
        K * I.card * t ^ 2 + (Fintype.card A : ℝ) ^ 2 * (K * I.card * t ^ 2) := by
      rw [show K' = K * (1 + (Fintype.card A : ℝ) ^ 2) from rfl]
      ring
    have e2 : (Fintype.card A * t) ^ 2 * (K * I.card) / 2 =
        (Fintype.card A : ℝ) ^ 2 * (K * I.card * t ^ 2) / 2 := by ring
    have h2 : 0 ≤ (Fintype.card A : ℝ) ^ 2 * (K * I.card * t ^ 2) :=
      mul_nonneg (sq_nonneg _) h1
    linarith
  -- the analytic argument
  have hbdd : ∃ B : ℝ, ∀ q, |Z0 q| ≤ B ∧ |W q| ≤ B := by
    obtain ⟨B1, hB1⟩ := isCompact_univ.exists_bound_of_continuousOn hZ0c.continuousOn
    obtain ⟨B2, hB2⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
    exact ⟨max B1 B2, fun q => ⟨(hB1 q (Set.mem_univ q)).trans (le_max_left _ _),
      (hB2 q (Set.mem_univ q)).trans (le_max_right _ _)⟩⟩
  obtain ⟨B, hB⟩ := hbdd
  have hcent (v : Amb (d + 1)) (y : Site (m * L ^ J) (m * L ^ J)) :
      Integrable (fun q => ⟪v, (q y : Amb (d + 1))⟫) P ∧
        ∫ q, ⟪v, (q y : Amb (d + 1))⟫ ∂P = 0 :=
    ⟨(continuous_const.inner (hspin y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), torus_integral_inner_eq_zero β e v y⟩
  have h0 : ∫ q, Z0 q ∂P = 0 := by
    rw [integral_finsetSum _ fun y _ => (hcent _ y).1.const_mul _]
    exact sum_eq_zero fun y _ => by rw [integral_const_mul, (hcent _ y).2, mul_zero]
  have h1 : ∫ q, W q ∂P = 0 := by
    rw [integral_finsetSum _ fun y _ => (hcent _ y).1]
    exact sum_eq_zero fun y _ => (hcent _ y).2
  have hnz (z : ℂ) (hz : |z.im| < 3 * δ) :
      ∫ q, Complex.exp (t * ((Z0 q : ℂ) + z * W q)) ∂P ≠ 0 := by
    have h2 := torus_transform_ne_zero hd hR hβ0 e (fun y => t * ay y) (fun y => t • by_ y)
      (fun y => mul_nonneg ht.le (hay y))
      (fun y => by rw [inner_smul_right, hby, mul_zero]) (r := 3 * δ)
      (fun y => by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hab y) ht.le) z hz
    refine fun h3 => h2 (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) h3)
    have e0 : ∑ y, t * ay y * ⟪(e : Amb (d + 1)), (q y : Amb (d + 1))⟫ = t * Z0 q := by
      simp only [Z0, mul_sum, mul_assoc]
    have e1 : ∑ y, ⟪t • by_ y, (q y : Amb (d + 1))⟫ = t * W q := by
      simp only [W, mul_sum, real_inner_smul_left]
    dsimp only
    rw [e0, e1]
    congr 1
    push_cast
    ring
  have happ (y : ℝ) (hy : |y| ≤ δ) :=
    torus_approximants hd hR hβ0 e ay by_ hay hby hab y (lt_of_le_of_lt hy (by linarith))
  have hmain := hlog _ P Z0 W hZ0c.measurable hWc.measurable B hB h0 h1 I.card t hN ht ht1
    (fun z _ _ hz => hnz z hz)
    (fun k hk z hz => by
      rw [mem_Icc] at hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (hcum z hz k' (mem_range.2 (by omega))).trans
        (mul_le_mul_of_nonneg_right hKK' (Nat.cast_nonneg _)))
    happ hreal
  -- the separated sum, P2:L5255–5259
  have hZ (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      ∑ x ∈ I, Z x q = Z0 q + W q := by
    have h2 (x : Site m m) : Z x q =
        (∑ o : A, ⟪α o • (e : Amb (d + 1)), X q (Tilt.placed L j x o.1)⟫) +
          ∑ o : A, ⟪w o, X q (Tilt.placed L j x o.1)⟫ :=
      test_eq L j A X u (fun o => α o • (e : Amb (d + 1))) w hsplit x q
    simp only [h2, sum_add_distrib, hZ0X, hWX]
  have hZc (x : Site m m) (q : Config (Site (m * L ^ J) (m * L ^ J)) (d + 1)) :
      Tilt.complexTest L j A X (fun k =>
          (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + 1 * (w k.1 k.2 : ℂ)) x q =
        (Z x q : ℂ) := by
    rw [complexTest_eq L j A X (fun o => α o • (e : Amb (d + 1))) w 1, one_mul,
      ← Complex.ofReal_add]
    exact congrArg _ (test_eq L j A X u (fun o => α o • (e : Amb (d + 1))) w hsplit x q).symm
  have hsep1 (k : ℕ) (hk : k ∈ T) :
      Bg.jointCumulant P (fun _ : Fin (k + 1) => fun q => Z0 q + W q) ≤
        (∑ x ∈ I, Bg.jointCumulant P (fun _ : Fin (k + 1) => Z x)) +
          CS k * I.card * Real.exp (-c * s) := by
    have h2 := hsum 1 (by norm_num) k s hs hsep
    dsimp only at h2
    have h3 : (fun q => ∑ x ∈ I, Tilt.complexTest L j A X (fun k =>
          (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + 1 * (w k.1 k.2 : ℂ)) x q) =
        fun q => ((Z0 q + W q : ℝ) : ℂ) := by
      rw [hsumfun]
      funext q
      push_cast
      ring
    have h4 (x : Site m m) : Tilt.complexTest L j A X (fun k =>
          (((α k.1 • (e : Amb (d + 1))) k.2 : ℝ) : ℂ) + 1 * (w k.1 k.2 : ℂ)) x =
        fun q => (Z x q : ℂ) := funext (hZc x)
    rw [h3] at h2
    simp only [h4] at h2
    rw [jointCumulant_ofReal P (fun _ : Fin (k + 1) => fun q => Z0 q + W q)] at h2
    have h5 : ∑ x ∈ I, Bg.jointCumulant P (fun _ : Fin (k + 1) => fun q => (Z x q : ℂ)) =
        ((∑ x ∈ I, Bg.jointCumulant P (fun _ : Fin (k + 1) => Z x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun x _ => jointCumulant_ofReal P fun _ : Fin (k + 1) => Z x
    rw [h5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    have h6 := (le_abs_self _).trans h2
    have h7 : CS k * I.card * Real.exp (-cS k * s) ≤ CS k * I.card * Real.exp (-c * s) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg (hCS k).le (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right (neg_le_neg (inf'_le cS hk)) hs
    linarith
  have hfinal : ∑ k ∈ Icc 1 p, t ^ k / (k.factorial : ℝ) *
        Bg.jointCumulant P (fun _ : Fin k => fun q => Z0 q + W q) ≤
      (∑ x ∈ I, ∑ k ∈ Icc 1 p,
        t ^ k / (k.factorial : ℝ) * Bg.jointCumulant P (fun _ : Fin k => Z x)) +
        K * I.card * Real.exp (-c * s) := by
    have hterm : ∀ k ∈ Icc 1 p, t ^ k / (k.factorial : ℝ) *
          Bg.jointCumulant P (fun _ : Fin k => fun q => Z0 q + W q) ≤
        (∑ x ∈ I, t ^ k / (k.factorial : ℝ) * Bg.jointCumulant P (fun _ : Fin k => Z x)) +
          CS (k - 1) * I.card * Real.exp (-c * s) := by
      intro k hk
      rw [mem_Icc] at hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 := hsep1 k' (mem_range.2 (by omega))
      have hfac : (1 : ℝ) ≤ ((k' + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have htk : t ^ (k' + 1) / ((k' + 1).factorial : ℝ) ≤ 1 :=
        (div_le_self (pow_nonneg ht.le _) hfac).trans (pow_le_one₀ ht.le ht1)
      have h0k : 0 ≤ t ^ (k' + 1) / ((k' + 1).factorial : ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left h2 h0k).trans ?_
      rw [mul_add, mul_sum, Nat.add_sub_cancel]
      exact add_le_add le_rfl (mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (hCS k').le (Nat.cast_nonneg _)) (Real.exp_pos _).le) htk)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_comm]
    refine add_le_add le_rfl ?_
    rw [← sum_mul, ← sum_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Real.exp_pos _).le
    have hinj : ∀ k ∈ Icc 1 p, ∀ k' ∈ Icc 1 p, k - 1 = k' - 1 → k = k' := by
      intro k hk k' hk' h
      rw [mem_Icc] at hk hk'
      omega
    rw [← sum_image (f := CS) hinj]
    have hsub : (Icc 1 p).image (fun k => k - 1) ⊆ T := by
      intro k hk
      obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
      rw [mem_Icc] at hk'
      exact mem_range.2 (by omega)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hCS k).le).trans ?_
    exact sum_le_sum fun k _ => le_add_of_nonneg_right (hCD k).le
  simp only [hZ]
  refine hmain.trans ?_
  have h2 : 0 ≤ C * I.card * Real.exp (-c * s) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have h3 : 0 ≤ K * I.card * t ^ (p + 1) :=
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (pow_nonneg ht.le _)
  have e1 : (C + K) * I.card * (t ^ (p + 1) + Real.exp (-c * s)) =
      C * I.card * t ^ (p + 1) + K * I.card * Real.exp (-c * s) +
        (C * I.card * Real.exp (-c * s) + K * I.card * t ^ (p + 1)) := by ring
  linarith

end SigmaModel
