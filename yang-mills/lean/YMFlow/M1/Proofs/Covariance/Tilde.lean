module

public import YMFlow.M1.Proofs.Covariance.Lim
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the `L²` limit field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The data of the construction of the limit field. -/
structure Setup (P : Measure Ω) (W : Ω → Field ℤ (Lie N)) (Y : Kern) where
  κ : ℝ
  R : ℝ
  Γ0 : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ
  hL : Facts.Fourier.L1Stmt
  hLap : Facts.LaplacianStmt
  hLim : Facts.Gauss.LimitStmt
  hκ : 0 ≤ κ
  hG : ∀ k, hsq k ≠ 0 → Good κ k (Y.transInv k)
  hY : Lib.Torus.RowB Y R
  hW : IsCentredGaussianField P W Γ0
  hQ : ∀ f : Link ℤ →₀ ℝ, IsTestField ⇑f → ∀ a : LieIdx N,
    ∫ ω, gcomb W f a ω ^ 2 ∂P ≤ fourierPair Y.transInv ⇑f ⇑f

theorem eLpNorm_euclid_le {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ω → EuclideanSpace ℝ ι)
    (hv : ∀ p, AEStronglyMeasurable (fun ω => v ω p) P) :
    eLpNorm v 2 P ≤ ∑ p, eLpNorm (fun ω => v ω p) 2 P := by
  have h1 : eLpNorm v 2 P ≤ eLpNorm (fun ω => ∑ p, ‖v ω p‖) 2 P := by
    refine eLpNorm_mono fun ω => ?_
    have h2 := (EuclideanSpace.basisFun ι ℝ).sum_repr (v ω)
    have h3 : ‖v ω‖ ≤ ∑ p, ‖v ω p‖ := by
      calc ‖v ω‖ = ‖∑ p, (v ω p) • (EuclideanSpace.basisFun ι ℝ) p‖ := by
            congr 1; simpa using h2.symm
        _ ≤ ∑ p, ‖(v ω p) • (EuclideanSpace.basisFun ι ℝ) p‖ := norm_sum_le _ _
        _ = ∑ p, ‖v ω p‖ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_smul, (EuclideanSpace.basisFun ι ℝ).orthonormal.1 p, mul_one]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact h3
  have h4 := eLpNorm_sum_le (μ := P) (p := 2) (s := Finset.univ)
    (f := fun p ω => ‖v ω p‖) (fun p _ => (hv p).norm) (by norm_num)
  simp only [eLpNorm_norm] at h4
  refine h1.trans (le_trans (le_of_eq ?_) h4)
  congr 1
  funext ω
  simp

section Build

variable {W : Ω → Field ℤ (Lie N)} {Y : Kern}

/-- The approximant of the coordinate `a` of the combination `g`. -/
def appr (W : Ω → Field ℤ (Lie N)) (g : Link ℤ →₀ ℝ) (a : LieIdx N) (n : ℕ) (ω : Ω) : ℝ :=
  gcomb W (actF ycK (Sn g n)) a ω

theorem cauchy_appr [IsProbabilityMeasure P] (S : Setup P W Y) (g : Link ℤ →₀ ℝ) (a : LieIdx N) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n n' : ℕ, N₀ ≤ n → n ≤ n' →
      (eLpNorm (fun ω => appr W g a n ω - appr W g a n' ω) 2 P).toReal < ε := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := diff_small S.hL S.hLap S.hκ S.hG S.hY g (ε := ε ^ 2) (by positivity)
  refine ⟨N₀, fun n n' hn hnn' => ?_⟩
  have hfun : (fun ω => appr W g a n ω - appr W g a n' ω) =
      gcomb W (actF ycK (Sn g n - Sn g n')) a := by
    funext ω
    simp only [appr, actF_sub, gcomb_sub]
  rw [hfun]
  have hm := memLp_gcomb S.hW (P := P) (actF ycK (Sn g n - Sn g n')) a
  have h1 := eLpNorm_toReal_sq hm
  have h2 := S.hQ (actF ycK (Sn g n - Sn g n')) (isTestField_actY S.hL _) a
  have h3 := hN n n' hn hnn'
  by_contra hcon
  have h4 : ε ≤ (eLpNorm (gcomb W (actF ycK (Sn g n - Sn g n')) a) 2 P).toReal := not_lt.1 hcon
  nlinarith

theorem exists_limits [IsProbabilityMeasure P] (S : Setup P W Y) :
    ∃ L : Link ℤ → LieIdx N → Ω → ℝ, (∀ e a, Measurable (L e a)) ∧ (∀ e a, MemLp (L e a) 2 P) ∧
      ∀ e a, Tendsto (fun n => eLpNorm (fun ω => appr W (Finsupp.single e 1) a n ω - L e a ω) 2 P)
        atTop (𝓝 0) := by
  have := fun e a => exists_L2_limit (P := P) (X := fun n ω => appr W (Finsupp.single e 1) a n ω)
    (fun n => memLp_gcomb S.hW _ a) (cauchy_appr S (Finsupp.single e 1) a)
  choose L hm hl ht using this
  exact ⟨L, hm, hl, ht⟩

/-- The field with the coordinates `L e a`. -/
def tfield (L : Link ℤ → LieIdx N → Ω → ℝ) : Ω → Field ℤ (Lie N) :=
  fun ω e => ∑ a, L e a ω • lieBasis N a

omit [MeasurableSpace Ω] in
theorem yc_tfield (L : Link ℤ → LieIdx N → Ω → ℝ) (e : Link ℤ) (a : LieIdx N) (ω : Ω) :
    Lib.Misc.yc (tfield L) e a ω = L e a ω := by
  simp only [Lib.Misc.yc, tfield, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single a]
  · rw [real_inner_self_eq_norm_sq, (lieBasis N).orthonormal.1 a]; simp
  · intro b _ hb
    rw [orthonormal_iff_ite.1 (lieBasis N).orthonormal a b, if_neg (Ne.symm hb), mul_zero]
  · simp

end Build

end YMFlow.M1.Covariance
