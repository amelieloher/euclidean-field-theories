module

public import YMFlow.M456.Proofs.QuadApprox.Approx
public import YMFlow.M456.Proofs.QuadApprox.CoreBound
public import YMFlow.M456.Proofs.QuadApprox.Cov

/-!
# l.quadapprox, helper: the estimate at one level and one `R`

For `s = ψ_j(𝒦)(g ⊗ g)`, `s_R` its restriction to `Y_R` and `𝔪_R = lift s_R`: `𝔪_R` is symmetric, supported
in `Y_R`, commutes with constant conjugation, `‖𝔪_R‖_HS ≤ ‖ψ_j(𝒦)𝔣‖_HS`, `𝒦𝒲₀^*𝔪_R𝒲₀` is absolutely summable,
and `E[(𝔣° - (𝒦𝒲₀^*𝔪_R𝒲₀)°)²] ≤ dim · V₀ + S²(dim · 128 c⁻¹ B₂)²`, where `V₀` bounds the core sum of
`χ_j(𝒦)(g ⊗ g)` and `B₂` the weighted tail of `s` outside `Y_R × Y_R`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ} {K : Kern}

theorem uK_succ (K : Kern) (a : ℕ) : uK K (a + 1) = K.act (uK K a) :=
  Function.iterate_succ_apply' _ _ _

theorem poly_fS {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hcl : InClass c ν K) (P : ℝ[X]) :
    polyApply P (sK K) fS = Ev (uK K) (DP P) :=
  polyApply_sK_tens hcl.isSymm (Lib.Torus.kgood_of_inClass hc hν hcl).row
    (fun a => (Lib.Torus.kgood_of_inClass hc hν hcl).iterate_L1 L1_g0 a) (uK_succ K) P

theorem sVanish_poly {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hcl : InClass c ν K) (P : ℝ[X]) :
    SVanish (polyApply P (sK K) fS) := by
  rw [poly_fS hc hν hcl]
  exact sVanish_Ev (fun a => perpGrad_iterate hcl hc (Lib.Torus.kgood_of_inClass hc hν hcl).row L1_g0
    (perpGrad_curlTest _) a) _

theorem summable_sK (hKs : K.IsSymm) {SK : ℝ} (hK : Lib.Misc.RowB K SK) {u : Link ℤ → Link ℤ → ℝ}
    (hu : Summable fun ff : Link ℤ × Link ℤ => |u ff.1 ff.2|) :
    Summable fun ff : Link ℤ × Link ℤ => |sK K u ff.1 ff.2| := by
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ?_ (sK_abs_le hKs hK u))).congr
    fun _ => ENNReal.toReal_ofReal (abs_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hu]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem summable_abs_sub {s t : Link ℤ → Link ℤ → ℝ} (hs : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2|)
    (ht : Summable fun ff : Link ℤ × Link ℤ => |t ff.1 ff.2|) :
    Summable fun ff : Link ℤ × Link ℤ => |(s - t) ff.1 ff.2| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_sub _ _) (hs.add ht)

theorem one_le_wt (ff : Link ℤ × Link ℤ) : 1 ≤ wt ff :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (nrm_nonneg _)) (le_add_of_nonneg_right (nrm_nonneg _))

/-- The scalar decomposition `g ⊗ g = 𝒦𝒲₀^* s_R 𝒲₀ + (χ + d)`, `d = 𝒦𝒲₀^*(s - s_R)𝒲₀`, with the properties of
its pieces. -/
theorem scalar_decomp (α₀ : LieIdx N) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hcl : InClass c ν K)
    {ψ χ : ℝ[X]}
    (hid : calK K (polyCalK K ψ (flatHess (N := N) (plaqJ 0))) =
      flatHess (plaqJ 0) - polyCalK K χ (flatHess (plaqJ 0)))
    {ν' B1 : ℝ} (hν' : 0 < ν')
    (hl1 : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal
        (Real.exp (ν' * max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0)) *
          |polyCalK K ψ (flatHess (N := N) (plaqJ 0)) xy.1 xy.2|) ≤ ENNReal.ofReal B1)
    {R : ℕ} {B2 : ℝ} (hB2 : 0 ≤ B2)
    (htail : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        (if (R : ℝ) / 2 ≤ max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) then ENNReal.ofReal
          ((1 + (max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) : ℝ)) ^ 12 *
            |polyCalK K ψ (flatHess (N := N) (plaqJ 0)) xy.1 xy.2|) else 0) ≤ ENNReal.ofReal B2) :
    (∀ e e', polyApply ψ (sK K) fS e e' = polyApply ψ (sK K) fS e' e) ∧
    (∀ e e', fS e e' = sK K (sW0 (restrS R (polyApply ψ (sK K) fS))) e e' +
      (polyApply χ (sK K) fS e e' + sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS))) e e')) ∧
    (Summable fun ff : Link ℤ × Link ℤ => |sK K (sW0 (restrS R (polyApply ψ (sK K) fS))) ff.1 ff.2|) ∧
    (Summable fun ff : Link ℤ × Link ℤ => |polyApply χ (sK K) fS ff.1 ff.2|) ∧
    (Summable fun ff : Link ℤ × Link ℤ =>
      |sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS))) ff.1 ff.2|) ∧
    (∀ e e', sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS))) e e' =
      sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS))) e' e) ∧
    SVanish (sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS)))) ∧
    ∑' ff : Link ℤ × Link ℤ,
        |sK K (sW0 (polyApply ψ (sK K) fS - restrS R (polyApply ψ (sK K) fS))) ff.1 ff.2| ≤
      128 * c⁻¹ * B2 := by
  have hKs := hcl.isSymm
  have hK := (Lib.Torus.kgood_of_inClass hc hν hcl).row
  have hlift : polyCalK K ψ (flatHess (N := N) (plaqJ 0)) = liftM (polyApply ψ (sK K) fS) := by
    rw [flatHess_eq_fS, polyCalK_liftM]
  rw [hlift] at hl1 htail
  set s := polyApply ψ (sK K) fS with hs_def
  set χs := polyApply χ (sK K) fS with hχ_def
  set sR := restrS R s with hsR_def
  have hsK : sK K s = fS - χs := sK_psi α₀ hid
  have hsym : ∀ e e', s e e' = s e' e := symm_poly α₀ hKs ψ
  have hw : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| * wt ff := summable_wt_of α₀ hν' hl1
  have hs1 : Summable fun ff : Link ℤ × Link ℤ => |s ff.1 ff.2| :=
    hw.of_nonneg_of_le (fun _ => abs_nonneg _) fun ff => le_mul_of_one_le_right (abs_nonneg _) (one_le_wt ff)
  have hW : sW0 s = s := sW0_eq_self hsym (sVanish_poly hc hν hcl ψ) hw
  have hwR : Summable fun ff : Link ℤ × Link ℤ => |sR ff.1 ff.2| * wt ff := summable_of_suppS (suppS_restrS R s) wt
  have hbR1 : Summable fun ff : Link ℤ × Link ℤ => |sW0 sR ff.1 ff.2| := by
    simpa using summable_of_suppS (suppS_sW0_restrS R s) (fun _ => (1 : ℝ))
  have hb1 := summable_sK hKs hK hbR1
  have hd_eq : sK K (sW0 (s - sR)) = fS - sK K (sW0 sR) - χs := by
    rw [sW0_sub hw hwR, hW, sK_sub (goodM_of_abs hKs hK hs1) (goodM_of_abs hKs hK hbR1), hsK]
    abel
  have hχ_eq : χs = fS - sK K s := by rw [hsK]; abel
  have hχ1 : Summable fun ff : Link ℤ × Link ℤ => |χs ff.1 ff.2| := by
    rw [hχ_eq]; exact summable_abs_sub summable_fS (summable_sK hKs hK hs1)
  have hfv : SVanish fS := sVanish_tens g0 (perpGrad_curlTest _)
  have hbv : SVanish (sK K (sW0 sR)) :=
    sVanish_sK_supp hcl hc (suppS_sW0_restrS R s) (sVanish_sW0 (suppS_restrS R s))
  have hbound : ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |sK K (sW0 (s - sR)) ff.1 ff.2| ≤
      ENNReal.ofReal (128 * c⁻¹ * B2) := by
    have h3 : ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal (|(s - sR) ff.1 ff.2| * wt ff) ≤ 16 * ENNReal.ofReal B2 :=
      tail_of α₀ htail
    calc ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |sK K (sW0 (s - sR)) ff.1 ff.2|
        ≤ 2 * ENNReal.ofReal c⁻¹ * ∑' ff : Link ℤ × Link ℤ, ENNReal.ofReal |sW0 (s - sR) ff.1 ff.2| :=
          sK_abs_le hKs hK _
      _ ≤ 2 * ENNReal.ofReal c⁻¹ * (4 * (16 * ENNReal.ofReal B2)) := by
          gcongr
          exact sW0_abs_le.trans (by gcongr)
      _ = ENNReal.ofReal (128 * c⁻¹ * B2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
          ring
  refine ⟨hsym, fun e e' => ?_, hb1, hχ1, ?_, fun e e' => ?_, ?_, ?_⟩
  · have := congrFun (congrFun hd_eq e) e'
    simp only [Pi.sub_apply] at this
    rw [this]; ring
  · rw [hd_eq]; exact summable_abs_sub (summable_abs_sub summable_fS hb1) hχ1
  · refine sK_symm hKs (sW0_symm fun a b => ?_) e e'
    simp only [Pi.sub_apply, hsR_def, hsym a b, restrS_symm hsym a b]
  · rw [hd_eq]
    exact sVanish_sub (sVanish_sub hfv hbv) (sVanish_poly hc hν hcl χ)
  · exact tsum_le_of_ofReal (fun _ => abs_nonneg _) (by positivity) hbound

/-- `𝔪_R = lift s_R`. -/
def mRof (K : Kern) (ψ : ℝ[X]) (R : ℕ) : LMat N := liftM (restrS R (polyApply ψ (sK K) fS))

/-- The estimate at one level and one `R`. -/
theorem level_bound (α₀ : LieIdx N) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (hcl : InClass c ν K)
    {Γ : Kern} {S : ℝ} (hS0 : 0 ≤ S) (hSb : ∀ e e', |Γ e e'| ≤ S)
    {ψ χ : ℝ[X]}
    (hid : calK K (polyCalK K ψ (flatHess (N := N) (plaqJ 0))) =
      flatHess (plaqJ 0) - polyCalK K χ (flatHess (plaqJ 0)))
    {ν' B1 : ℝ} (hν' : 0 < ν')
    (hl1 : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal
        (Real.exp (ν' * max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0)) *
          |polyCalK K ψ (flatHess (N := N) (plaqJ 0)) xy.1 xy.2|) ≤ ENNReal.ofReal B1)
    {R : ℕ} {B2 : ℝ} (hB2 : 0 ≤ B2)
    (htail : ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
        (if (R : ℝ) / 2 ≤ max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) then ENNReal.ofReal
          ((1 + (max (pdist xy.1.1.1 0) (pdist xy.2.1.1 0) : ℝ)) ^ 12 *
            |polyCalK K ψ (flatHess (N := N) (plaqJ 0)) xy.1 xy.2|) else 0) ≤ ENNReal.ofReal B2)
    {V0 : ℝ}
    (hcore : ∑ mm ∈ (DP χ).support ×ˢ (DP χ).support, (DP χ).coeff mm.1 * (DP χ).coeff mm.2 *
        (pairM Γ (uK K (mm.1 1)) (uK K (mm.2 0)) * pairM Γ (uK K (mm.2 1)) (uK K (mm.1 0))) ≤ V0) :
    (mRof (N := N) K ψ R).IsSymm ∧ (mRof (N := N) K ψ R).SupportedIn R ∧ (mRof (N := N) K ψ R).ConjInv ∧
    (mRof (N := N) K ψ R).hsNorm ≤ (polyCalK K ψ (flatHess (N := N) (plaqJ 0))).hsNorm ∧
    (calK K (W0conj (mRof (N := N) K ψ R))).AbsSummable ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N)),
      (∀ q : LMat N, q.AbsSummable →
        (∀ᵐ υ ∂P, CoordSum q (A υ)) ∧ MemLp (fun υ => centredQuad q Γ (A υ)) 2 P) →
      (∀ q : LMat N, q.AbsSummable → q.IsSymm → q.VanishesOnGrad →
        ∫ υ, centredQuad q Γ (A υ) * centredQuad q Γ (A υ) ∂P = Vq Γ q) →
      MemLp (fun υ => centredQuad (flatHess (plaqJ 0)) Γ (A υ) -
          centredQuad (calK K (W0conj (mRof (N := N) K ψ R))) Γ (A υ)) 2 P ∧
      ∫ υ, (centredQuad (flatHess (plaqJ 0)) Γ (A υ) -
          centredQuad (calK K (W0conj (mRof (N := N) K ψ R))) Γ (A υ)) ^ 2 ∂P ≤
        (Fintype.card (LieIdx N) : ℝ) * V0 +
          S ^ 2 * ((Fintype.card (LieIdx N) : ℝ) * (128 * c⁻¹ * B2)) ^ 2 := by
  obtain ⟨hsym, hpt, hb1, hχ1, hd1, hdsym, hdv, hdsum⟩ :=
    scalar_decomp α₀ hc hν hcl hid hν' hl1 hB2 htail
  set s := polyApply ψ (sK K) fS with hs_def
  set dS := sK K (sW0 (s - restrS R s)) with hdS_def
  have hk := Lib.Torus.kgood_of_inClass hc hν hcl
  have hb : calK K (W0conj (mRof (N := N) K ψ R)) = liftM (sK K (sW0 (restrS R s))) := by
    rw [mRof, W0conj_liftM, calK_liftM]
  have hlift : polyCalK K ψ (flatHess (N := N) (plaqJ 0)) = liftM s := by
    rw [flatHess_eq_fS, polyCalK_liftM]
  refine ⟨isSymm_liftM (restrS_symm hsym), fun x y h => ?_, conjInv_liftM _, ?_, ?_, ?_⟩
  · simp only [mRof, liftM_apply] at h
    split_ifs at h
    · exact restrS_supp h
    · exact absurd rfl h
  · rw [hlift]; exact hsNorm_restrS_le R s
  · rw [hb]; exact absSummable_liftM hb1
  intro Ω₀ _ P A H1 H2
  have hS := Lib.Gaussian.abs_scalarCov_le (N := N) hS0 hSb
  have habcd : ∀ x y, flatHess (N := N) (plaqJ 0) x y =
      liftM (sK K (sW0 (restrS R s))) x y + (liftM (polyApply χ (sK K) fS) x y + liftM dS x y) := by
    intro x y
    rw [flatHess_eq_fS]
    simp only [liftM_apply]
    split_ifs
    · exact hpt _ _
    · ring
  have hχv : SVanish (polyApply χ (sK K) fS) := sVanish_poly hc hν hcl χ
  have hχs : ∀ e e', polyApply χ (sK K) fS e e' = polyApply χ (sK K) fS e' e := symm_poly α₀ hcl.isSymm χ
  obtain ⟨hmem, hE⟩ := quad_diff_bound hS H1 H2 habcd
    (by rw [flatHess_eq_fS]; exact absSummable_liftM summable_fS) (absSummable_liftM hb1)
    (absSummable_liftM hχ1) (absSummable_liftM hd1) (isSymm_liftM hχs) (vanishesOnGrad_liftM hχv)
    (isSymm_liftM hdsym) (vanishesOnGrad_liftM hdv)
  rw [hb]
  refine ⟨hmem, hE.trans ?_⟩
  have hcard : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  have h1 : Vq Γ (liftM (N := N) (polyApply χ (sK K) fS)) ≤ (Fintype.card (LieIdx N) : ℝ) / 2 * V0 := by
    rw [poly_fS hc hν hcl χ, Vq_liftM_Ev (u := uK K) hSb hS0 (fun a => hk.iterate_L1 L1_g0 a)]
    exact mul_le_mul_of_nonneg_left hcore (by positivity)
  have h2 : Vq Γ (liftM (N := N) dS) ≤
      (1 / 2) * S ^ 2 * ((Fintype.card (LieIdx N) : ℝ) * (128 * c⁻¹ * B2)) ^ 2 := by
    refine (le_abs_self _).trans ((abs_Vq_le hS0 hS (absSummable_liftM hd1)).trans ?_)
    rw [absSum_liftM hd1]
    gcongr
  linarith

end YMFlow.M456.Proofs.QuadApprox
