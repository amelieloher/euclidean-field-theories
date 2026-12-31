module

public import YMFlow.M3.Proofs.Compare.Gs

/-!
# l.compare: `sG(𝕊G̊_R𝕊*)` has the size `R^{-2}` (B:724)

On the annulus the coefficients are `|e||e'|R^{2j-2}` times the smooth profiles at `x/R` (`gsA_scale`), whose
derivatives are bounded by compactness (`gs_scaled_bd`); at the other displacements they are bounded by `gsA_glob`,
since the displacements of the joint links are `0` or at least `(2b)⁻¹` (`gs_esq_ge`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The length of a joint link of a type. -/
@[expose] def gsTl (b : ℕ) (τ : Bool × Pt ℤ × Dir) : ℝ := if τ.1 then (b : ℝ)⁻¹ else 1

theorem jlen_eq_tl (e : JLink) : jlen b e = gsTl b (jType b e) := by
  rcases e with e | e <;> rfl

theorem jdir_eq_tl (e : JLink) : jdir e = (jType b e).2.2 := by
  rcases e with e | e <;> rfl

theorem gsTl_bd (hb : 0 < b) (τ : Bool × Pt ℤ × Dir) : 0 ≤ gsTl b τ ∧ gsTl b τ ≤ 1 := by
  unfold gsTl
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  split_ifs
  · exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The functions of `sG(𝕊G̊_R𝕊*)` per pair of types. -/
@[expose] def gsF (b : ℕ) (X : Lie N) (τ τ' : TwoVertices.STyp) (α β : LieIdx N) (R : ℝ) (j : Fin 3)
    (x : Dir → ℝ) : ℝ :=
  Sum.elim (fun τ => Sum.elim (fun τ' => gsTl b τ * gsTl b τ' * (gsM X j α β * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) *
    gsP j τ.2.2 τ'.2.2 (R⁻¹ • x)) (fun _ => 0) τ') (fun _ => 0) τ

/-- A bound of the entries of `1`, `ad_X`, `ad_X²`. -/
@[expose] def gsKM (X : Lie N) : ℝ := ∑ j : Fin 3, ∑ α : LieIdx N, ∑ β : LieIdx N, |gsM X j α β|

theorem gsM_le (X : Lie N) (j : Fin 3) (α β : LieIdx N) : |gsM X j α β| ≤ gsKM X := by
  unfold gsKM
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ α : LieIdx N, ∑ β : LieIdx N, |gsM X j α β|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine le_trans ?_ (Finset.single_le_sum (f := fun α => ∑ β : LieIdx N, |gsM X j α β|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ α))
  exact Finset.single_le_sum (f := fun β => |gsM X j α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)

theorem gsKM_nonneg (X : Lie N) : 0 ≤ gsKM X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gs_coef_eq (hb : 0 < b) {R : ℝ} (hR : 2 ≤ R) (j : Fin 3) (e e' : JLink) (α β : LieIdx N)
    (h1 : R / 4 ≤ enorm4 ((jointLinkSites b).pos e - (jointLinkSites b).pos e')) :
    taylorCoeff j (fun t => (sGsKer b X R).frame X (jointLinkSites b) (jointLinkSites b) t e e' α β) =
      gsF b X (sType b (.inl e)) (sType b (.inl e')) α β R j
        ((jointLinkSites b).pos e - (jointLinkSites b).pos e') := by
  have _hb := hb
  have hR0 : 0 < R := by linarith
  set x := (jointLinkSites b).pos e - (jointLinkSites b).pos e'
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at h1
    have : enorm4 (0 : Dir → ℝ) = 0 := by simp [enorm4, esq]
    linarith
  have hsc : 1 / 64 ≤ esq (R⁻¹ • x) := by
    rw [YMFlow.Lib.Misc.esq_smul, Lib.Misc.esq_eq_sq]
    have h2 : (R / 4) ^ 2 ≤ enorm4 x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have : R⁻¹ ^ 2 * (R / 4) ^ 2 = 1 / 16 := by field_simp; norm_num
    nlinarith [sq_nonneg R⁻¹]
  rw [gs_frame, if_neg hx0, gsA_scale j _ _ hR0 hsc, jlen_eq_tl, jlen_eq_tl, jdir_eq_tl, jdir_eq_tl]
  show _ = gsTl b (jType b e) * gsTl b (jType b e') * (gsM X j α β * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) *
    gsP j (jType b e).2.2 (jType b e').2.2 (R⁻¹ • x)
  ring

theorem gs_hsf (hb : 0 < b) (τ τ' : TwoVertices.STyp) (α β : LieIdx N) :
    HasSizeFun (gsF b X τ τ' α β) fun R => R ^ (-2 : ℝ) := by
  have hS0 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R ^ (-2 : ℝ) := fun R hR => Real.rpow_nonneg (by linarith) _
  rcases τ with τ | τ
  · rcases τ' with τ' | τ'
    · choose M hM0 hM using fun (j : Fin 3) (q : ℕ) => gs_scaled_bd (contDiff_gsP j τ.2.2 τ'.2.2) q
      refine ⟨hS0, 0, fun q => gsKM X * ∑ j : Fin 3, M j q, fun R hR j x h1 h2 => ?_⟩
      have hR0 : 0 < R := by linarith
      set c : ℝ := gsTl b τ * gsTl b τ' * (gsM X j α β * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹))
      have hf : ContDiff ℝ ∞ fun x : Dir → ℝ => gsP j τ.2.2 τ'.2.2 (R⁻¹ • x) :=
        (contDiff_gsP j _ _).comp (contDiff_id.const_smul R⁻¹)
      have e : gsF b X (.inl τ) (.inl τ') α β R j = fun x => c • gsP j τ.2.2 τ'.2.2 (R⁻¹ • x) := rfl
      refine ⟨by rw [e]; exact (hf.const_smul c).contDiffAt, fun q => ?_⟩
      rw [e, iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
        Real.norm_eq_abs]
      obtain ⟨t0, t1⟩ := gsTl_bd hb τ
      obtain ⟨t0', t1'⟩ := gsTl_bd hb τ'
      have hc : |c| ≤ gsKM X * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹) := by
        simp only [c, abs_mul, abs_of_nonneg t0, abs_of_nonneg t0', abs_of_nonneg (by positivity :
          (0 : ℝ) ≤ R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)]
        have := gsM_le X j α β
        have h01 : gsTl b τ * gsTl b τ' ≤ 1 := mul_le_one₀ t1 t0' t1'
        calc _ ≤ 1 * (gsKM X * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) := by gcongr
          _ = _ := one_mul _
      have hMj : M j q ≤ ∑ j : Fin 3, M j q :=
        Finset.single_le_sum (f := fun j => M j q) (fun j _ => hM0 j q) (Finset.mem_univ j)
      have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
        rw [Real.rpow_neg hR0.le]; norm_cast
      show _ ≤ gsKM X * (∑ j : Fin 3, M j q) * R ^ (-2 : ℝ) * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) *
        (1 + Real.log R) ^ (0 : ℝ)
      rw [hR2, Real.rpow_zero, mul_one]
      calc |c| * ‖iteratedFDeriv ℝ q (fun x => gsP j τ.2.2 τ'.2.2 (R⁻¹ • x)) x‖
          ≤ (gsKM X * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) * (M j q * R ^ (-(q : ℝ))) :=
            mul_le_mul hc (hM j q R hR0 x h2) (norm_nonneg _) (mul_nonneg (gsKM_nonneg X) (by positivity))
        _ ≤ (gsKM X * (R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹)) * ((∑ j : Fin 3, M j q) * R ^ (-(q : ℝ))) := by
            gcongr
            exact mul_nonneg (gsKM_nonneg X) (by positivity)
        _ = gsKM X * (∑ j : Fin 3, M j q) * (R ^ 2)⁻¹ * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) := by ring
    · refine ⟨hS0, 0, fun _ => 0, fun R hR j x _ _ => ⟨contDiffAt_const, fun q => ?_⟩⟩
      have e : gsF b X (.inl τ) (.inr τ') α β R j = fun _ => 0 := rfl
      rw [e, show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      simp
  · refine ⟨hS0, 0, fun _ => 0, fun R hR j x _ _ => ⟨contDiffAt_const, fun q => ?_⟩⟩
    have e : gsF b X (.inr τ) τ' α β R j = fun _ => 0 := rfl
    rw [e, show (fun _ : Dir → ℝ => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    simp

/-- The global bound of the coefficients of `𝕊G̊_R𝕊*`. -/
theorem gs_glob (hb : 0 < b) (X : Lie N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (e e' : JLink) α β,
    |taylorCoeff j (fun t => (sGsKer b X R).frame X (jointLinkSites b) (jointLinkSites b) t e e' α β)| ≤
      C * R ^ (-2 : ℝ) * (R + enorm4 ((jointLinkSites b).pos e - (jointLinkSites b).pos e')) ^ C := by
  set δ : ℝ := (2 * (b : ℝ))⁻¹
  have hδ : 0 < δ := by positivity
  set K : ℝ := (2 + δ⁻¹ + (δ ^ 2)⁻¹) * gsKM X
  have hK : 0 ≤ K := mul_nonneg (by positivity) (gsKM_nonneg X)
  refine ⟨max K 5, by positivity, fun R hR j e e' α β => ?_⟩
  have hR0 : 0 < R := by linarith
  rw [gs_frame]
  set x := (jointLinkSites b).pos e - (jointLinkSites b).pos e'
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  set Y := R + enorm4 x
  have hY : 1 ≤ Y := by linarith
  have hRY : R ≤ Y := by linarith
  have hRHS : 0 ≤ max K 5 * R ^ (-2 : ℝ) * Y ^ max K 5 := by positivity
  split_ifs with hx
  · rw [mul_zero, abs_zero]; exact hRHS
  have hA := gsA_glob hδ hR (gs_esq_ge hb hx) j (jdir e) (jdir e')
  obtain ⟨t0, t1⟩ := gsTl_bd hb (jType b e)
  obtain ⟨t0', t1'⟩ := gsTl_bd hb (jType b e')
  rw [jlen_eq_tl, jlen_eq_tl, abs_mul, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg t0']
  have hM := gsM_le X j α β
  have h1 : |gsA j (jdir e) (jdir e') R x| * |gsM X j α β| ≤ K * Y ^ 3 := by
    calc _ ≤ ((2 + δ⁻¹ + (δ ^ 2)⁻¹) * Y ^ 3) * gsKM X := mul_le_mul hA hM (abs_nonneg _) (by positivity)
      _ = K * Y ^ 3 := by ring
  have h2 : Y ^ 3 ≤ R ^ (-2 : ℝ) * Y ^ (5 : ℝ) := by
    rw [Real.rpow_neg hR0.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two]
    rw [show Y ^ 5 = Y ^ 3 * Y ^ 2 by ring, ← mul_assoc, mul_comm (R ^ 2)⁻¹, mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hR0.le hRY 2
  have h3 : Y ^ (5 : ℝ) ≤ Y ^ max K 5 := Real.rpow_le_rpow_of_exponent_le hY (le_max_right _ _)
  have h01 : gsTl b (jType b e) * gsTl b (jType b e') ≤ 1 := mul_le_one₀ t1 t0' t1'
  calc gsTl b (jType b e) * gsTl b (jType b e') * (|gsA j (jdir e) (jdir e') R x| * |gsM X j α β|)
      ≤ 1 * (K * Y ^ 3) := mul_le_mul h01 h1 (by positivity) zero_le_one
    _ ≤ max K 5 * (R ^ (-2 : ℝ) * Y ^ max K 5) := by
        rw [one_mul]
        exact mul_le_mul (le_max_left _ _) (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
          (by positivity) (by positivity)
    _ = _ := by ring

/-- **`sG(𝕊G̊_R𝕊*)` has the size `R^{-2}`** (B:724). -/
theorem hasSize_sGs (hb : 0 < b) (X : Lie N) :
    TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (fun R => sG (sGsKer b X R))
      fun R => R ^ (-2 : ℝ) := by
  have hS0 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R ^ (-2 : ℝ) := fun R hR => Real.rpow_nonneg (by linarith) _
  obtain ⟨C, hC0, hC⟩ := gs_glob hb X
  refine ⟨hS0, ⟨gsF b X, fun R hR j s s' α β h1 _ => ?_, fun τ τ' α β => gs_hsf hb τ τ' α β⟩,
    ⟨C, fun R hR j s s' α β => ?_⟩⟩
  · rcases s with e | x <;> rcases s' with e' | x'
    · exact gs_coef_eq hb hR j e e' α β h1
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
    · exact sz_frame_zero (fun _ => rfl) j α β
  · have hRHS : 0 ≤ C * R ^ (-2 : ℝ) *
        (R + enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s')) ^ C := by
      have := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos s - (jointSiteSites b).pos s')
      have : 0 ≤ R ^ (-2 : ℝ) := hS0 R hR
      have : 0 ≤ (R + enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s')) ^ C :=
        Real.rpow_nonneg (by linarith) _
      positivity
    rcases s with e | x <;> rcases s' with e' | x'
    · exact hC R hR j e e' α β
    · rw [sz_frame_zero (fun _ => rfl) j α β, abs_zero]; exact hRHS
    · rw [sz_frame_zero (fun _ => rfl) j α β, abs_zero]; exact hRHS
    · rw [sz_frame_zero (fun _ => rfl) j α β, abs_zero]; exact hRHS

end YMFlow.M3.Proofs.Compare
