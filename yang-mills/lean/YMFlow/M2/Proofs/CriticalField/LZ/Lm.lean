module

public import YMFlow.M2.Proofs.CriticalField.LZ.Pk
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Misc.PD1
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor23
import YMFlow.Lib.Taylor.Taylor38

/-!
# l.criticalfield, helper: the insertion of `A^{(1)}` into `log 𝒞`, as a contour integral

`insert_log`: inserting `A = magA1 X` into the Taylor series of `log 𝒞(exp B)` at `B = 0` gives
`-Re (2πi)⁻¹∮ log z PK_n(z)(p,p') dz`, where `PK_n` is built from the resolvent of `H₀ = 𝒞⁻¹(1)` and the
insertions of `A` into the Taylor series of `𝒞⁻¹(exp B)`. Proof: for the cutoffs `B_R` (finite support) this is
`coeff_fixed`; let `R → ∞` (`tendsto_insert_cut` on both sides, bounds uniform in `R` by `coeff_two_one` and
`abs_insert_le`, `KL.PK`, dominated convergence on the circle).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The Taylor coefficients along the curve are the insertions, for `B` of finite support. -/
theorem coeff_eq_insert {F : Field ℤ (SU N) → ℝ} {B : Field ℤ (Lie N)} {S : Finset (Link ℤ)}
    (hB : ∀ f, f ∉ S → B f = 0) {n : ℕ} (hG : SmoothSlicesAt n (M2.coarseChart F 1) 0) :
    taylorCoeff n (fcur F B) = M2.taylorInsert (M2.coarseChart F 1) B n := by
  have e : fcur F B = fun s => M2.coarseChart F 1 (0 + s • B) := by
    funext s; unfold fcur M2.coarseChart; simp
  rw [e, Lib.Taylor.taylorCoeff_line _ 0 B S hB n hG]
  rfl

theorem norm_cutF_magA1_le (X : Lie N) (hX : ‖X‖ = 1) (R : ℕ) (f : Link ℤ) :
    ‖Lib.Taylor.cutF R (magA1 X) f‖ ≤ 1 + R := by
  unfold Lib.Taylor.cutF
  split_ifs with h
  · refine (Lib.Taylor.norm_magA1_le_CriticalField X hX f).trans ?_
    rw [one_mul, pow_one]
    have : (pdist f.1 0 : ℝ) ≤ R := by exact_mod_cast h
    linarith
  · rw [norm_zero]; positivity

/-- The insertion of `B` into the second derivative at `U_*`. -/
def hIns (K : Construction N ε) (W0 : LocalAction N c Cj) (Ustar : Field ℤ (SU N) → Field ℤ (SU N))
    (B : Field ℤ (Lie N)) (j : ℕ) (p q : FreeLinkZ K.b N) : ℝ :=
  M2.taylorInsert (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p q) 1) B j

/-- **The insertion into `log 𝒞`.** -/
theorem insert_log {K : Construction N ε} {W0 : LocalAction N c Cj} {r rb : ℝ} (hrb : 0 < rb)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r rb Ustar Cst Lst)
    (hBZ : ∀ n, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ M2.CritCoeff.BoundZ K W0 r rb n c₁ C₁)
    {M ν cH c₁ : ℝ} (hHD : Lib.Resolvent.HData (dC (N := N) K.b) (SdC K.b N) (critHessZ K W0 1 (Ustar 1)) M ν cH c₁)
    {c' ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ < c') (hcirc : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → c₁ - cH / 2 ≤ ‖z - c₁‖)
    (X : Lie N) (hX : ‖X‖ = 1) (p q : FreeLinkZ K.b N) (k : Fin 3) :
    M2.taylorInsert (M2.coarseChart (fun V => Lst V p q) 1) (magA1 X) k =
      -((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((c' : ℂ), ρ), Complex.log z *
        PK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z))
          (fun p q => (hIns K W0 Ustar (magA1 X) 1 p q : ℂ)) (fun p q => (hIns K W0 Ustar (magA1 X) 2 p q : ℂ))
          k p q).re := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  have hS := erows_dC (N := N) hb
  have h1 : ∀ f, absSU ((1 : Field ℤ (SU N)) f) < rb := fun f => by
    rw [Pi.one_apply, Lib.SUChart.absSU_one' hN]; exact hrb
  choose cn Cn hcn hBn using hBZ
  have hCB : ∀ n (p q : FreeLinkZ K.b N),
      M2.CoeffBound (M2.coarseChart (fun V => critHessZ K W0 V (Ustar V) p q) 1) 0
        ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b q.1.1.1] n (cn n) (Cn n) ∧
      M2.CoeffBound (M2.coarseChart (fun V => Lst V p q) 1) 0
        ![M2.cellZ K.b p.1.1.1, M2.cellZ K.b q.1.1.1] n (cn n) (Cn n) := fun n p q =>
    ⟨((hBn n Ustar Cst Lst hfam 1 h1).2 p q).1, ((hBn n Ustar Cst Lst hfam 1 h1).2 p q).2.2⟩
  have hA := Lib.Taylor.norm_magA1_le_CriticalField X hX
  have hAR : ∀ (R : ℕ) f, ‖Lib.Taylor.cutF R (magA1 X) f‖ ≤ 1 * (1 + (pdist f.1 0 : ℝ)) ^ 1 := fun R f =>
    (Lib.Taylor.norm_cutF_le R _ f).trans (hA f)
  have hsupp : ∀ (R : ℕ) f, f ∉ Lib.Taylor.ballF R → Lib.Taylor.cutF R (magA1 X) f = 0 := fun R f hf => Lib.Taylor.cutF_support R _ f hf
  -- the identity at fixed `R`
  have hfix : ∀ R : ℕ, M2.taylorInsert (M2.coarseChart (fun V => Lst V p q) 1) (Lib.Taylor.cutF R (magA1 X)) k =
      -(aC (critHessZ K W0 1 (Ustar 1)) (hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) 1)
        (hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) 2) c' ρ p q k).re := by
    intro R
    have h := coeff_fixed hrb hfam (fun n => ⟨cn n, Cn n, hcn n, hBn n⟩) hHD hρ hρc hcirc (hsupp R)
      (by positivity) (norm_cutF_magA1_le X hX R) p q k
    rw [coeff_eq_insert (hsupp R) (hCB k p q).2.1] at h
    have e0 : (fun p q => fcur (fun V => critHessZ K W0 V (Ustar V) p q) (Lib.Taylor.cutF R (magA1 X)) 0) =
        critHessZ K W0 1 (Ustar 1) :=
      funext fun p => funext fun q => fcur_zero _ _
    have ej : ∀ j : ℕ, (fun p q => taylorCoeff j (fcur (fun V => critHessZ K W0 V (Ustar V) p q) (Lib.Taylor.cutF R (magA1 X)))) =
        hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) j := fun j => funext fun p => funext fun q =>
      coeff_eq_insert (hsupp R) (hCB j p q).1.1
    rw [e0, ej 1, ej 2] at h
    exact h
  -- the resolvents on the circle
  have hsph : ∀ z ∈ sphere (c' : ℂ) ρ, c₁ - cH / 2 ≤ ‖z - c₁‖ := fun z hz =>
    hcirc z (le_of_eq (mem_sphere_iff_norm.1 hz).symm)
  have hres : ∀ z ∈ sphere (c' : ℂ) ρ, z ∈ resolventSet ℂ (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) ∧
      resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z =
        Lib.Resolvent.opK (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z)) ∧
      (∃ S, Lib.Resolvent.RS (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z)) S) ∧
      WD (Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (critHessZ K W0 1 (Ustar 1))) z)) 0 (4 / cH) (Lib.Resolvent.rrate (SdC K.b N) M ν cH) := by
    intro z hz
    obtain ⟨h1, h2, -, h4, h5, -⟩ := hHD.res (hsph z hz)
    refine ⟨h1, h4, ⟨_, h5⟩, fun p q => ?_⟩
    rw [pow_zero, mul_one]; exact h2 p q
  -- the inserted kernels: bounds uniform in `R`, row sums at fixed `R`, limits
  have hkUB : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℕ,
      WD (fun p q => (hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) j p q : ℂ)) (1 * j) C (cn j / 2) := by
    intro j
    obtain ⟨Mj, -, hMj⟩ := Lib.Taylor.abs_insert_le (N := N) (half_pos (hcn j)) j 1
    refine ⟨|Cn j| * Mj, fun R p q => ?_⟩
    have h2 := Lib.Misc.coeff_two_one (hcn j).le (hCB j p q).1
    have h3 := hMj h2 zero_le_one (hAR R)
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine h3.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), one_pow, mul_one]
    simp only [xw, dC]
    ring
  have hkRS : ∀ (j R : ℕ), ∃ S, Lib.Resolvent.RS (fun p q => (hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) j p q : ℂ)) S := by
    intro j R
    have hb' : ∀ p q, |hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) j p q| ≤
        ((Lib.Taylor.ballF R).card : ℝ) ^ j * (|Cn j| * (1 + (R : ℝ)) ^ j) * Real.exp (-(cn j * dC K.b p q)) := by
      intro p q
      have := curve_coeff_le (hsupp R) (by positivity) (norm_cutF_magA1_le X hX R) (hcn j).le (hCB j p q).1
      rw [coeff_eq_insert (hsupp R) (hCB j p q).1.1] at this
      exact this
    exact ⟨_, (kdec_of_abs hb').rs hS (by positivity) (hcn j)⟩
  have hkKL : ∀ j : ℕ, KL (fun R p q => (hIns K W0 Ustar (Lib.Taylor.cutF R (magA1 X)) j p q : ℂ))
      (fun p q => (hIns K W0 Ustar (magA1 X) j p q : ℂ)) := by
    intro j
    obtain ⟨C, hC⟩ := hkUB j
    refine ⟨⟨1 * j, C, cn j / 2, half_pos (hcn j), hC⟩, fun p q => ?_⟩
    exact (Complex.continuous_ofReal.tendsto _).comp
      (Lib.Taylor.tendsto_insert_cut (hcn j) (Lib.Misc.coeff_anchor (hcn j).le (hCB j p q).1) hA)
  have hlim := tendsto_aC hb hρ hρc hHD.rrate_pos hres hkRS hkKL p q k
  have hL := Lib.Taylor.tendsto_insert_cut (hcn k) (Lib.Misc.coeff_anchor (hcn k).le (hCB k p q).2) hA
  refine tendsto_nhds_unique hL ?_
  refine Tendsto.congr (fun R => (hfix R).symm) ?_
  exact ((Complex.continuous_re.tendsto _).comp hlim).neg

end YMFlow.M2.Proofs.CriticalField
