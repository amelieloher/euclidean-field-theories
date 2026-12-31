module

public import Phi44.Proofs.S8b.Shoot.EntryCoords
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.S8b.Shoot.EntryReference
import Phi44.Proofs.S8b.Shoot.EntryMoments
import Phi44.Proofs.S8b.Shoot.SiteMass
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! Regularity of the first fitted coordinates and the derivative
remainder in line 2295. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory Finset Entry
open scoped Matrix ContDiff

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At stiffness one the average Hessian of the bare derivative at the
first observation is a scalar matrix. -/
public theorem shooting_entry_avgBare (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g t : ℝ} (hm : mass ∈ Set.Ioo (-1 : ℝ) 1) (hg : 0 ≤ g) (ht : 0 < t) :
    let N := levelSide Q b M 0
    let H := bareDeriv b 0 (fun l => flowEnergy b Q M l g 0) mass
    let f (u : ℝ) := deriv (fun l => singleSitePotential l g u) mass
    refAvgHessian b 0 N 1 t H =
      (∫ φ, iteratedDeriv 2 f (φ 0) ∂refLaw b 0 N 1 t) •
        (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  intro N H f
  let μ := refLaw b 0 N 1 t
  have hf : ContDiff ℝ ∞ f := shooting_entry_site_bare_smooth hc hm hg
  have hC := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht).2
  have he (x : TorusSite N) :
      (∫ φ, iteratedDeriv 2 f (φ x) ∂μ) =
        ∫ s, iteratedDeriv 2 f s ∂gaussianReal 0 (refCov b 0 N 1 t 0 0).toNNReal := by
    rw [← integral_map (μ := μ) (φ := fun φ : TorusField N => φ x) (f := iteratedDeriv 2 f)
      (continuous_apply x).measurable.aemeasurable
      (hf.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable,
      shooting_refLaw_coordinate b N 0 hC x]
  have hH : H = siteEnergy 0 f := shooting_entry_bareDeriv hm hg
  rw [hH]
  ext x y
  simp only [refAvgHessian, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hpoint (φ : TorusField N) := congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y)
    (hessian_siteEnergy (0 : Matrix (TorusSite N) (TorusSite N) ℝ) (by simp) hf φ)
  simp_rw [hpoint, zero_add]
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    rw [he x, he 0]
  · simp only [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy, mul_zero, integral_zero]

private theorem shooting_entry_avgJet_diagonal {N : ℕ} [NeZero N]
    (F : (Fin 4 → TorusSite N) → ℝ) (a : ℝ)
    (h : F (fun _ => 0) = a * (∑ x : TorusSite N, ∏ _i : Fin 4,
      (Pi.single (0 : TorusSite N) (1 : ℝ) : TorusField N) x)) :
    F (fun _ => 0) = a := by
  classical
  rw [h, sum_eq_single (0 : TorusSite N)]
  · simp
  · intro x _ hx
    apply prod_eq_zero (mem_univ (0 : Fin 4))
    exact Pi.single_eq_of_ne hx _
  · simp

/-- The averaged curvature and quartic jet at level zero are continuously
differentiable in the bare mass. The derivative of the averaged curvature
is the one-site average of the mixed derivative. -/
public theorem shooting_entry_averages_differentiable
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    (havg : FlowGaussianAverages.Stmt) (hb : 3 ≤ b) (hodd : Odd b) (hQ : Even Q)
    {g t : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (ht : t ∈ Set.Ioc 0 1) :
    let N := levelSide Q b M 0
    ContDiffOn ℝ 1 (shootEntryAvg b N t g 2) (Set.Ioo (-1) 1) ∧
    ContDiffOn ℝ 1 (shootEntryAvg b N t g 4) (Set.Ioo (-1) 1) ∧
    ∀ mass ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (shootEntryAvg b N t g 2)
      (∫ φ, iteratedDeriv 2 (fun u => deriv (fun l => singleSitePotential l g u) mass) (φ 0)
          ∂refLaw b 0 N 1 t) mass := by
  intro N
  let H (l : ℝ) := flowEnergy b Q M l g 0
  let F (k : ℕ) (p : ℝ × ℝ × ℝ) :=
    refAvgDeriv b 0 N p.2.1 p.2.2 k (H p.1) (fun _ => 0)
  let A (k : ℕ) (l : ℝ) := F k (l, 1, t)
  have hc' (k : ℕ) (hk : k ∈ ({2, 4, 6} : Finset ℕ)) (l : ℝ) :
      ContDiffAt ℝ 1 (A k) l := by
    have hh := (havg b Q M hb hodd hQ l g hg 0 (Nat.zero_le _) 1
      (by constructor <;> norm_num) t ht k hk (fun _ => 0)).2.2.2.2.1
    have hF : ContDiffAt ℝ 1 (F k) (l, 1, t) := hh
    exact hF.comp l (show ContDiffAt ℝ 1 (fun mass : ℝ => (mass, (1 : ℝ), t)) l by fun_prop)
  have hpos := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht.1).2
  have htuple : (![0, 0] : Fin 2 → TorusSite N) = fun _ => 0 := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  have h2 (l : ℝ) (hl : -1 ≤ l) : A 2 l = entryPrecision N 0 0 + shootEntryAvg b N t g 2 l := by
    have he := congrArg (fun B : Matrix (TorusSite N) (TorusSite N) ℝ => B 0 0)
      (shooting_entry_avgHessian (b := b) (ν := 1) (t := t) hl hg hg₁ hpos)
    simpa only [refAvgHessian, Matrix.of_apply, hessian, refAvgDeriv, A, F, H, flowEnergy,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, shootEntryAvg, htuple] using he
  have h4 (l : ℝ) (hl : -1 ≤ l) : A 4 l = shootEntryAvg b N t g 4 l := by
    apply shooting_entry_avgJet_diagonal (F := fun xs => refAvgDeriv b 0 N 1 t 4 (H l) xs)
    exact shooting_entry_avgJet hl hg hg₁ hpos (by decide) (fun _ => 0)
  refine ⟨?_, ?_, fun mass hm => ?_⟩
  · apply ContDiffOn.congr (f := fun l => A 2 l - entryPrecision N 0 0)
      (fun l _ => ((hc' 2 (by simp) l).sub contDiffAt_const).contDiffWithinAt)
    intro l hl
    rw [h2 l hl.1.le, add_sub_cancel_left]
  · exact (fun l hl => (hc' 4 (by simp) l).contDiffWithinAt.congr
      (fun s hs => (h4 s hs.1.le).symm) (h4 l hl.1.le).symm)
  · have hh := (havg b Q M hb hodd hQ mass g hg 0 (Nat.zero_le _) 1
      (by constructor <;> norm_num) t ht 2 (by simp) (fun _ => 0)).2.2.2.2.2
    have hA : HasDerivAt (A 2)
        (refAvgHessian b 0 N 1 t (bareDeriv b 0 H mass) 0 0) mass := by
      simpa only [A, F, H, refAvgHessian, Matrix.of_apply, hessian, refAvgDeriv,
        pow_zero, one_pow, one_mul, htuple] using hh
    have hmass := congrArg (fun B : Matrix (TorusSite N) (TorusSite N) ℝ => B 0 0)
      (shooting_entry_avgBare (b := b) (Q := Q) (M := M) hc hm hg.le ht.1)
    have hF := hA.sub_const (entryPrecision N 0 0)
    change HasDerivAt (fun l => A 2 l - entryPrecision N 0 0) _ _ at hF
    have he : (fun l => A 2 l - entryPrecision N 0 0) =ᶠ[nhds mass] shootEntryAvg b N t g 2 := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with l hl
      rw [h2 l hl.1.le, add_sub_cancel_left]
    have hres := hF.congr_of_eventuallyEq he.symm
    rw [hmass] at hres
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, H] using hres

/-- The derivative remainder at level zero is bounded by the coupling,
because the averaged Hessian is exactly in the mass direction. -/
public theorem shooting_entry_derivRemainder (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) (hbare : FlowBareDerivative.Stmt) :
    ∃ C ≥ 0, ∀ {b Q M : ℕ} [NeZero b] [NeZero Q], ∀ {ϱ' mass g t : ℝ}, 0 < ϱ' → mass ∈ Set.Ioo (-1 : ℝ) 1 →
      0 < g → g ≤ 1 → t ∈ Set.Ioc 0 1 →
      DerivRemainderLE b 0 (levelSide Q b M 0) ϱ' 1 t
        (bareDeriv b 0 (fun l => flowEnergy b Q M l g 0) mass) (C * g) := by
  obtain ⟨C, hC, hbound⟩ := shooting_site_mass_expansions hs hc
  let D := 1 + ((8 : ℕ).factorial : ℝ)
  refine ⟨C * D, by dsimp [D]; positivity, ?_⟩
  intro b Q M _ _ ϱ' mass g t hϱ hm hg hg₁ ht
  let N := levelSide Q b M 0
  let H := bareDeriv b 0 (fun l => flowEnergy b Q M l g 0) mass
  let f (u : ℝ) := deriv (fun l => singleSitePotential l g u) mass
  have hν : (1 : ℝ) ∈ Set.Icc (1 / 2) 2 := by constructor <;> norm_num
  obtain ⟨_, hbase⟩ := hbare b Q M mass g hg 0 (Nat.zero_le _)
  obtain ⟨ε, hε⟩ := hbase ϱ' hϱ 1 hν t ht
  obtain ⟨hν, ht₀, hpos, htotal, hcont, hint, _, _⟩ := hε
  refine ⟨hν, ht₀, hpos, htotal, hcont, hint, ?_, ?_⟩
  · let d := ∫ φ, iteratedDeriv 2 f (φ 0) ∂refLaw b 0 N 1 t
    have hAvg : refAvgHessian b 0 N 1 t H = d • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) :=
      shooting_entry_avgBare (b := b) (Q := Q) (M := M) hc hm hg.le ht₀
    have hT := shooting_refInvDerivT_zero b N zero_lt_one ht₀
    have hmat : matrixTotal (1 : Matrix (TorusSite N) (TorusSite N) ℝ) = 1 := by
      classical
      simp [matrixTotal, Matrix.one_apply]
    have hmat' : matrixTotal (d • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) = d := by
      simp only [matrixTotal, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      change d * matrixTotal (1 : Matrix (TorusSite N) (TorusSite N) ℝ) = d
      rw [hmat, mul_one]
    intro x
    change (∑ y, Real.exp (ϱ' * torusDist x y) *
      |refAvgHessian b 0 N 1 t H x y - zCirc b 0 N 1 t H * refInvDerivT b 0 N 1 t x y|) ≤ _
    rw [zCirc, hAvg, hT, hmat, hmat', div_one]
    simp only [Matrix.smul_apply, smul_eq_mul, sub_self, abs_zero, mul_zero, sum_const_zero]
    positivity
  · intro φ xs
    have hf := shooting_entry_site_bare_smooth hc hm hg.le
    have hw (x : TorusSite N) : 0 ≤ Real.exp |φ x| := (Real.exp_pos _).le
    have hpoint (x : TorusSite N) :
        |iteratedDeriv 3 f (φ x)| ≤ C * D * g * Real.exp |φ x| := by
      have hh := (hbound hm hg hg₁ (u := φ x)).2
      exact hh.trans ((mul_le_mul_of_nonneg_left (shooting_entry_poly_le_exp (φ x))
        (mul_nonneg hC hg.le)).trans_eq (by dsimp only [D]; ring))
    rw [shooting_entry_bareDeriv hm hg.le]
    change |iteratedFDeriv ℝ 3 (siteEnergy 0 f) φ (fun i => Pi.single (xs i) 1)| ≤ _
    rw [siteEnergy_iteratedFDeriv _ hf (by decide)]
    refine (diagonalJet_bound ϱ' _ _ hw (by positivity) hpoint xs).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold env envGrowth
    apply sum_le_sum
    intro x _
    simp only [Pi.one_apply, one_mul]
    rw [mul_comm (Real.exp |φ x|)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := single_le_sum (f := fun y => Real.exp (-ϱ' * torusDist x y + |φ y|))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ x)
    simpa [torusDist, cdist] using hh

end Phi44.Proofs
