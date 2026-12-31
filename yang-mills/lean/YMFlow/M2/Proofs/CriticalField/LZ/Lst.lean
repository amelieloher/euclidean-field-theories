module

public import YMFlow.M2.Proofs.CriticalField.LZ.Cur
public import YMFlow.M2.Proofs.CriticalField.LZ.Fou
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.SUChart.SUChart07

/-!
# l.criticalfield, helper: `log 𝒞(V)` over a fixed circle

The resolvents of `IsLogCfieldZ` are the resolvents of the operator `opR H` on `ℓ∞` (`isRes_of_inv`, uniqueness),
so `log 𝒞(V)` is `-Re logI` over every circle outside of which `z - opR H` is invertible (`lst_eq_logI`, Cauchy).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem natAbs_div_le (b : ℕ) (hb : 0 < b) (x x' : ℤ) :
    (b : ℤ) * ((x / (b : ℤ) - x' / (b : ℤ)).natAbs : ℤ) ≤ ((x - x').natAbs : ℤ) + b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have h1 := Int.emod_nonneg x hb'.ne'
  have h2 := Int.emod_lt_of_pos x hb'
  have h3 := Int.emod_nonneg x' hb'.ne'
  have h4 := Int.emod_lt_of_pos x' hb'
  have e1 := Int.mul_ediv_add_emod x b
  have e2 := Int.mul_ediv_add_emod x' b
  rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_of_pos hb', ← abs_mul, abs_of_pos hb']
  have key : (b : ℤ) * (x / b - x' / b) = (x - x') - (x % b - x' % b) := by linarith
  rw [key]
  have : |x % (b : ℤ) - x' % b| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  calc |(x - x') - (x % (b : ℤ) - x' % b)| ≤ |x - x'| + |x % (b : ℤ) - x' % b| := abs_sub _ _
    _ ≤ |x - x'| + b := by linarith

/-- `b |⌊x/b⌋ - ⌊x'/b⌋| ≤ |x - x'| + b`. -/
theorem cell_le_pdist (b : ℕ) (hb : 0 < b) (x x' : Pt ℤ) :
    (b : ℝ) * pdist (M2.cellZ b x) (M2.cellZ b x') ≤ pdist x x' + b := by
  have h : b * pdist (M2.cellZ b x) (M2.cellZ b x') ≤ pdist x x' + b := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset Dir) Finset.univ_nonempty
      (fun i => CoordAbs.cabs (M2.cellZ b x i - M2.cellZ b x' i))
    have hle := Finset.le_sup (f := fun i => CoordAbs.cabs (x i - x' i)) (Finset.mem_univ i)
    have h1 := natAbs_div_le b hb (x i) (x' i)
    unfold pdist
    rw [hi]
    simp only [CoordAbs.cabs, M2.cellZ] at hle ⊢
    have h2 : ((b * (x i / (b : ℤ) - x' i / (b : ℤ)).natAbs : ℕ) : ℤ) ≤
        ((Finset.univ.sup fun i => (x i - x' i).natAbs : ℕ) : ℤ) + b := by
      rw [Nat.cast_mul]
      refine h1.trans ?_
      have : ((x i - x' i).natAbs : ℤ) ≤ ((Finset.univ.sup fun i => (x i - x' i).natAbs : ℕ) : ℤ) := by
        exact_mod_cast hle
      linarith
    exact_mod_cast h2
  exact_mod_cast h

/-- The value at `V₀` from the coefficient bound of order `0`. -/
theorem coeff0_abs_le {F : Field ℤ (SU N) → ℝ} {V₀ : Field ℤ (SU N)} {x x' : Pt ℤ} {c₀ C₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : M2.CoeffBound (M2.coarseChart F V₀) 0 ![x, x'] 0 c₀ C₀) :
    |F V₀| ≤ C₀ * Real.exp (-(c₀ * pdist x x')) := by
  have h0 := h.2 Fin.elim0 Fin.elim0
  have he : expMul (0 : Field ℤ (Lie N)) V₀ = V₀ := by
    funext f; simp [expMul, Lib.SUChart.expSU_zero']
  have hd : dirDeriv (M2.coarseChart F V₀) 0 (Fin.elim0 : Fin 0 → Link ℤ) Fin.elim0 = F V₀ := by
    simp only [dirDeriv, iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      M2.coarseChart]
    rw [he]
  rw [hd, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) (Real.exp_pos _)
  refine h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC₀)
  refine mul_le_mul_of_nonneg_left ?_ hc₀
  have hle : pdist x x' ≤ M2.ptDiam (Fin.append ![x, x'] fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) :=
    Finset.le_sup (f := fun st : Fin (2 + 0) × Fin (2 + 0) => pdist
      (Fin.append ![x, x'] (fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) st.1)
      (Fin.append ![x, x'] (fun i : Fin 0 => ((Fin.elim0 i : Link ℤ)).1) st.2))
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  exact_mod_cast hle

/-- **The inverses of `IsInvExpZ` are resolvent kernels.** -/
theorem isRes_of_inv {b : ℕ} (hb : 0 < b) {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {z : ℂ}
    {R : FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (h : IsInvExpZ (fun p p' => (if p = p' then z else 0) - (H p p' : ℂ)) R) : Lib.Resolvent.IsRes H z R := by
  classical
  obtain ⟨⟨c₀, C₀, hc₀, hR⟩, -, -, h4, h5⟩ := h
  have hK : Lib.Resolvent.KDec (dC (N := N) b) R (max C₀ 0 * Real.exp (c₀ * b)) (c₀ * b) := by
    intro p q
    refine (hR p q).trans ?_
    have hd := cell_le_pdist b hb p.1.1.1 q.1.1.1
    have he : Real.exp (-(c₀ * pdist p.1.1.1 q.1.1.1)) ≤ Real.exp (c₀ * b) * Real.exp (-(c₀ * b * dC b p q)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      unfold dC
      nlinarith
    calc C₀ * Real.exp (-(c₀ * pdist p.1.1.1 q.1.1.1)) ≤ max C₀ 0 * Real.exp (-(c₀ * pdist p.1.1.1 q.1.1.1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * (Real.exp (c₀ * b) * Real.exp (-(c₀ * b * dC b p q))) :=
          mul_le_mul_of_nonneg_left he (le_max_right _ _)
      _ = _ := by ring
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hrs := hK.rs (erows_dC hb) (by positivity) (by positivity)
  have ez : ∀ p q, Lib.Resolvent.zH H z p q = (if p = q then z else 0) - (H p q : ℂ) := fun p q => by
    unfold Lib.Resolvent.zH; by_cases h : p = q <;> simp [h]
  refine ⟨⟨_, hrs⟩, fun p q => ?_, fun p q => ?_⟩
  · simp only [ez]
    rw [h4 p q]; by_cases h : p = q <;> simp [h]
  · simp only [ez]
    rw [h5 p q]; by_cases h : p = q <;> simp [h]

/-- **Any admissible circle**: the contour integral with resolvent kernels over one circle is `logI` over another
one, if `z - opR H` is invertible outside both. -/
theorem logI_of_res {ι : Type} {H : ι → ι → ℝ} {S : ℝ} (hH : Lib.Resolvent.RS (fun p q => (H p q : ℂ)) S) {c₁ r₁ c' ρ : ℝ}
    (hr₁ : 0 < r₁) (hr₁c : r₁ < c₁) (hρ : 0 < ρ) (hρc : ρ < c') {Res : ℂ → ι → ι → ℂ}
    (hRes : ∀ z : ℂ, r₁ ≤ ‖z - c₁‖ → Lib.Resolvent.IsRes H z (Res z))
    (hext : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR H)) (p q : ι) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((c₁ : ℂ), r₁), Complex.log z * Res z p q) =
      Lib.Resolvent.logI (Lib.Resolvent.entL p q) (Lib.Resolvent.opR H) c' ρ := by
  have e : (∮ z in C((c₁ : ℂ), r₁), Complex.log z * Res z p q) =
      ∮ z in C((c₁ : ℂ), r₁), Complex.log z * Lib.Resolvent.entL p q (resolvent (Lib.Resolvent.opR H) z) :=
    circleIntegral.integral_congr hr₁.le fun z hz => by
      have hz' : r₁ ≤ ‖z - c₁‖ := by rw [← dist_eq_norm]; exact (Metric.mem_sphere.1 hz).ge
      simp only [Lib.Resolvent.entL_apply]
      rw [(hRes z hz').entC_eq hH]
  rw [e]
  exact Lib.Resolvent.logI_indep (Lib.Resolvent.entL p q) hr₁ hr₁c hρ hρc (fun z hz => ((hRes z hz).eq hH).1) hext

/-- **`log 𝒞(V)` over a fixed circle.** -/
theorem lst_eq_logI {K : Construction N ε} {W0 : LocalAction N c Cj} {r rb : ℝ}
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : M2.IsCritFamZ K W0 r rb Ustar Cst Lst) {V : Field ℤ (SU N)} (hV : ∀ f, absSU (V f) ≤ rb) {S : ℝ}
    (hH : Lib.Resolvent.RS (fun p q => (critHessZ K W0 V (Ustar V) p q : ℂ)) S) {c' ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ < c')
    (hext : ∀ z : ℂ, ρ ≤ ‖z - c'‖ → z ∈ resolventSet ℂ (Lib.Resolvent.opR (critHessZ K W0 V (Ustar V)))) (p q : FreeLinkZ K.b N) :
    Lst V p q = -(Lib.Resolvent.logI (Lib.Resolvent.entL p q) (Lib.Resolvent.opR (critHessZ K W0 V (Ustar V))) c' ρ).re := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  obtain ⟨-, -, c₁, r₁, Res, hr₁, hr₁c, hinv, -, hL⟩ := (hfam V hV).2
  rw [hL p q, logI_of_res hH hr₁ hr₁c hρ hρc (fun z hz => isRes_of_inv hb (hinv z hz)) hext]

end YMFlow.M2.Proofs.CriticalField
