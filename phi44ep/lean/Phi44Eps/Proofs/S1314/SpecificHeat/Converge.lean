module

public import Phi44Eps.Statements.S5.LimitStatements
public import Phi44Eps.Proofs.S1314.SpecificHeat.Kernels
public import Phi44Eps.Proofs.S1314.SpecificHeat.Variance
import Phi44Eps.Proofs.S1314.SpecificHeat.RowBound
import Phi44Eps.Proofs.S1314.SpecificHeat.Tannery
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S5.SourceLimit.Main
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Weight
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The derivative of the energy at a source, on tori and on `ℤ³`

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 3 (lines 5362–5400). The derivative of the mean of the energy in the direction `w_R` at a source `h` of the torus converges to the same expression on `ℤ³`, uniformly for sources
with `|h(x)| ≤ a(1+|x|)`. It is a sum over two sites with the fixed summable weights `w_R(v)` and `K(w)`, of a row of covariances that decays exponentially.

* `rowCov_energy`: the expression on the torus; `latticeRow`: that on `ℤ³`.
* `eventually_rowCov_sub_le`: the convergence. `exists_rowCov_le`: the bound, linear in `a`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open PressureSecond FrozenLimit

/-- `∑ₓ cov(φ(v), φ(x)φ(x+w))` for a law of fields on `ℤ³`. -/
@[expose] noncomputable def rowL (μ : Measure Field) (v w : Site) : ℝ := ∑' x, cov[fun φ => φ v, fun φ => φ x * φ (x + w); μ]

/-- `∑ₓ cov(φ(v), φ(x)φ(x+w))` on a torus. -/
@[expose] noncomputable def rowT (N : ℕ) [NeZero N] (μ : Measure (TorusField N)) (v w : Site) : ℝ :=
  ∑ x, cov[fun φ => φ (torusProj N v), fun φ => φ x * φ (x + torusProj N w); μ]

/-- The derivative of the mean of the energy at the source `h`, in the direction `w_R`, on `ℤ³`. -/
@[expose] noncomputable def latticeRow (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : Field) : ℝ :=
  energyCoef g lam / 2 * ∑' v, halfKernel R v * ∑' w, slopeKernel ε g w * rowL (cutLaw ε g lam R h) v w

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The derivative of the mean of the energy on the torus. -/
theorem rowCov_energy (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {R : ℝ} (hR : 0 < R) (h : TorusField N) :
    rowCov N ε g lam (energy N ε g lam) R h = energyCoef g lam / 2 * ∑' v, halfKernel R v * ∑' w, slopeKernel ε g w * rowT N (torusCutLaw N ε g lam R h) v w := by
  have hJ := ((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hR)
  have hμ : HasExpMoments (torusCutLaw N ε g lam R h) := by
    rw [← ObsLaws.cutLawTop_ofReal hR]
    exact (arbitraryFieldCovariance (TorusSite N) g (-lam) _ h hg hJ).1
  have hP := hμ.1
  have hy (y : TorusSite N) : MemLp (fun φ : TorusField N => φ y) 2 (torusCutLaw N ε g lam R h) := FieldCovariance.memLp_apply hg.1 _ _ _ y
  have hE : MemLp (energy N ε g lam) 2 (torusCutLaw N ε g lam R h) := by
    rw [← ObsLaws.cutLawTop_ofReal hR]
    exact memLp_of_growth hε hg (ENNReal.ofReal_pos.2 hR) h (continuous_energy ε g lam) (growth_energy ε g lam)
  have hy' (y : TorusSite N) : MemLp (fun φ : TorusField N => halfSmoothKernel N R y * φ y) 2 (torusCutLaw N ε g lam R h) := (hy y).const_mul _
  rw [rowCov, covariance_fun_sum_left hy' hE]
  have e (y : TorusSite N) : cov[fun φ => halfSmoothKernel N R y * φ y, energy N ε g lam; torusCutLaw N ε g lam R h] =
      cov[fun φ => φ y, energy N ε g lam; torusCutLaw N ε g lam R h] * halfSmoothKernel N R y := by rw [covariance_const_mul_left, mul_comm]
  rw [sum_congr rfl fun y _ => e y, ← ((folds_halfKernel N R).hasSum fun y => cov[fun φ => φ y, energy N ε g lam; torusCutLaw N ε g lam R h]).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← (cov_energy hε g lam hμ (hy (torusProj N v))).tsum_eq, tsum_mul_left]
  simp only [rowT]
  ring

end Torus

/-- Dominated convergence for differences of sums. -/
private theorem tendsto_tsum_sub {ι β : Type*} {l : Filter ι} {f f' : ι → β → ℝ} {B : β → ℝ} (hB : Summable B) (h : ∀ t, Tendsto (fun i => f i t - f' i t) l (𝓝 0))
    (h1 : ∀ᶠ i in l, ∀ t, |f i t| ≤ B t) (h2 : ∀ᶠ i in l, ∀ t, |f' i t| ≤ B t) : Tendsto (fun i => ∑' t, f i t - ∑' t, f' i t) l (𝓝 0) := by
  have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun i t => f i t - f' i t) (g := fun _ => 0) (hB.add hB) h (by
    filter_upwards [h1, h2] with i a b t
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (a t) (b t)))
  rw [tsum_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h1, h2] with i a b
  exact (Summable.of_norm_bounded hB a).tsum_sub (Summable.of_norm_bounded hB b)

section Limit

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The laws of the tori of side `n+1` in the source `k`. -/
private noncomputable abbrev lawT (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (p : ℕ × Field) : Measure (TorusField (p.1 + 1)) := torusCutLaw (p.1 + 1) ε g lam R (restrictToTorus (p.1 + 1) p.2)

/-- Large tori, and sources of the class. -/
private abbrev flt (a : ℝ) : Filter (ℕ × Field) := atTop ×ˢ 𝓟 {k | HasGrowth a 1 k}

private theorem flt_intro {a : ℝ} {P : ℕ × Field → Prop} (N₀ : ℕ) (h : ∀ n, N₀ ≤ n → ∀ k, HasGrowth a 1 k → P (n, k)) : ∀ᶠ p in flt a, P p :=
  ((eventually_ge_atTop N₀).prod_mk (Filter.mem_principal_self _)).mono fun p hp => h p.1 hp.1 p.2 hp.2

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hR : 0 < R)
include hε hg hR

private theorem tendsto_mean (hχ : cutSusceptibility ε g lam R < ⊤) (a : ℝ) {m : ℕ} (z : Fin m → Site) :
    Tendsto (fun p : ℕ × Field => ∫ φ, ∏ i, φ (torusProj (p.1 + 1) (z i)) ∂lawT ε g lam R p - ∫ φ, ∏ i, φ (z i) ∂cutLaw ε g lam R p.2) (flt a) (𝓝 0) := by
  classical
  have hχ' : chiTop ε g lam (.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  have hP : ParamsConverge (atTop : Filter ℕ) (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ENNReal.ofReal R) ε g lam (.ofReal R) := by
    refine ⟨.of_forall fun _ => ⟨hε, hg, ENNReal.ofReal_pos.2 hR⟩, ⟨hε, hg, ENNReal.ofReal_pos.2 hR⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds, fun h => ?_⟩
    simp only [h, ite_true]
    exact tendsto_const_nhds
  set s : Finset Site := univ.image z with hs
  have hz (i : Fin m) : z i ∈ s := mem_image_of_mem _ (mem_univ i)
  have key := (sourcedLawsConverge ε g lam (.ofReal R) ENNReal.ofReal_lt_top hχ' ℕ atTop _ _ _ _ hP a 1 s (fun u => ∏ i, u ⟨z i, hz i⟩) (by fun_prop) (Sources.expBounded_monomial _)).2
  rw [Metric.tendsto_nhds]
  intro η hη
  have h1 := (key (η / 2) (half_pos hη)).2 (fun n => n + 1) (tendsto_add_atTop_nat 1)
  have h2 := Limits.eventually_cube (Ns := fun n : ℕ => n + 1) (tendsto_add_atTop_nat 1) s
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and h2)
  refine flt_intro N₀ fun n hn k hk => ?_
  obtain ⟨h3, h4⟩ := hN₀ n hn
  have h5 := (h3 k hk).2
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (le_of_eq ?_) (h5.trans_lt (half_lt_self hη))
  rw [cutLawTop_ofReal ε g lam hR, torusFieldLaw, ObsLaws.cutLawTop_ofReal hR]
  have hm : Measurable fun φ : Field => ∏ i, φ (z i) := measurable_fun_prod _ fun i _ => measurable_pi_apply (z i)
  have e : ∫ φ, ∏ i, φ (z i) ∂(torusCutLaw (n + 1) ε g lam R (restrictToTorus (n + 1) k)).map (torusToField (n + 1)) =
      ∫ φ, ∏ i, φ (torusProj (n + 1) (z i)) ∂torusCutLaw (n + 1) ε g lam R (restrictToTorus (n + 1) k) := by
    rw [integral_map (measurable_torusToField (n + 1)).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun φ => prod_congr rfl fun i _ => ?_)
    simp only [torusToField, h4 _ (hz i), ite_true]
  exact congrArg abs (congrArg₂ (· - ·) e.symm rfl)

omit hR in
/-- What the convergence uses: the bounds of `exists_row_bound`. -/
private theorem exists_const (R₁ Cchi : ℝ) : ∃ c > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ R : ℝ, 0 < R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ .ofReal Cchi → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    (∀ x y, pairMoment (torusCutLaw N ε g lam R 0) x y ≤ K) ∧ ∀ a : ℝ, 0 ≤ a → ∀ k : TorusField N, (∀ z, |k z| ≤ a * (1 + torusNorm z)) →
      (∀ z : Site, |fieldMean (torusCutLaw N ε g lam R k) (torusProj N z)| ≤ K * a * (1 + siteNorm z)) ∧
      ∀ (v w : Site) (x : TorusSite N), |cov[fun φ => φ (torusProj N v), fun φ => φ x * φ (x + torusProj N w); torusCutLaw N ε g lam R k]| ≤
        K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w) * (Real.exp (-(c * torusNorm (x - torusProj N v))) + Real.exp (-(c * torusNorm (x - torusProj N (v - w))))) := by
  obtain ⟨c, hc, K, hK, N₀, H⟩ := exists_row_bound R₁ Cchi
  refine ⟨c, hc, K, hK, N₀, fun R hR hR₁ hχ N _ hN => ?_⟩
  obtain ⟨h1, h2⟩ := H ε hε g lam (.ofReal R) hg (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_lt_top (by rwa [ENNReal.toReal_ofReal hR.le]) (by rwa [chiTop_ofReal ε g lam hR]) N hN
  refine ⟨fun x y => ?_, fun a ha k hk' => ?_⟩
  · rw [← ObsLaws.cutLawTop_ofReal hR]
    exact (h1 x y).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (LowerKernel.torusNorm_nonneg _)))))
  obtain ⟨h3, h4⟩ := h2 a ha _ hk'
  rw [ObsLaws.cutLawTop_ofReal hR] at h3 h4
  refine ⟨fun z => (h3 _).trans (mul_le_mul_of_nonneg_left (by linarith [LowerKernel.torusNorm_torusProj_le (N := N) z]) (mul_nonneg hK ha)), fun v w x => ?_⟩
  refine (h4 _ _ _).trans ?_
  have e1 : x + torusProj N w - x = torusProj N w := by abel
  have e2 : x + torusProj N w - torusProj N v = x - torusProj N (v - w) := by
    have : torusProj N v = torusProj N (v - w) + torusProj N w := by rw [← torusProj_add, sub_add_cancel]
    rw [this]
    abel
  rw [e1, e2]
  have h5 := LowerKernel.torusNorm_torusProj_le (N := N) v
  have h6 := LowerKernel.torusNorm_torusProj_le (N := N) w
  have h7 := LowerKernel.torusNorm_nonneg (torusProj N v)
  have h9 : 0 ≤ siteNorm v := h7.trans h5
  have h8 := LowerKernel.torusNorm_nonneg (torusProj N w)
  gcongr

omit hε hg hR in
private theorem growth_restrict {a : ℝ} {k : Field} (hk : HasGrowth a 1 k) (N : ℕ) (z : TorusSite N) : |restrictToTorus N k z| ≤ a * (1 + torusNorm z) := by
  have h := hk (torusRep z)
  rw [pow_one] at h
  exact h

omit hε hg hR in
/-- A bound of the laws on tori passes to the limit. -/
private theorem limit_le {a : ℝ} {f : ℕ × Field → ℝ} {f' : Field → ℝ} {B : ℝ} (h : Tendsto (fun p => f p - f' p.2) (flt a) (𝓝 0)) (hB : ∀ᶠ p in flt a, |f p| ≤ B) :
    ∀ k, HasGrowth a 1 k → |f' k| ≤ B := fun k hk => by
  have hk' : Tendsto (fun n : ℕ => (n, k)) atTop (flt a) := tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ => hk))
  have h1 := h.comp hk'
  have h2 : Tendsto (fun n : ℕ => f (n, k)) atTop (𝓝 (f' k)) := by
    have h3 := h1.add_const (f' k)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h3
  exact le_of_tendsto h2.abs (hk'.eventually hB)

private theorem tendsto_cov (hχ : cutSusceptibility ε g lam R < ⊤) {a : ℝ} (ha : 0 ≤ a) (v z w : Site) :
    Tendsto (fun p : ℕ × Field => cov[fun φ => φ (torusProj (p.1 + 1) v), fun φ => φ (torusProj (p.1 + 1) z) * φ (torusProj (p.1 + 1) z + torusProj (p.1 + 1) w); lawT ε g lam R p] -
      cov[fun φ => φ v, fun φ => φ z * φ (z + w); cutLaw ε g lam R p.2]) (flt a) (𝓝 0) := by
  have hχ' : chiTop ε g lam (.ofReal R) < ⊤ := (chiTop_ofReal ε g lam hR).trans_lt hχ
  obtain ⟨c, hc, K, hK, N₀, H⟩ := exists_const hε hg R (cutSusceptibility ε g lam R).toReal
  replace H := H R hR le_rfl (by rw [ENNReal.ofReal_toReal hχ.ne])
  have m1 := tendsto_mean hε hg hR hχ a ![v]
  have m2 := tendsto_mean hε hg hR hχ a ![z, z + w]
  have m3 := tendsto_mean hε hg hR hχ a ![v, z, z + w]
  simp only [Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one] at m1 m2 m3
  -- the pairs are bounded
  have hexpT (p : ℕ × Field) : HasExpMoments (lawT ε g lam R p) := by
    rw [lawT, ← ObsLaws.cutLawTop_ofReal hR]
    exact (arbitraryFieldCovariance _ g (-lam) _ _ hg (((interactionIncreases ε hε lam).2.2 _).1 _ (ENNReal.ofReal_pos.2 hR))).1
  have b2 : ∀ᶠ p in flt a, |∫ φ, φ (torusProj (p.1 + 1) z) * φ (torusProj (p.1 + 1) (z + w)) ∂lawT ε g lam R p| ≤ K + K * a * (1 + siteNorm z) * (K * a * (1 + siteNorm (z + w))) := by
    refine flt_intro N₀ fun n hn k hk => ?_
    obtain ⟨h1, h2⟩ := H (n + 1) (hn.trans (Nat.le_succ n))
    have h3 := (h2 a ha _ (growth_restrict hk _)).1
    have hμ := hexpT (n, k)
    have hP := hμ.1
    have hJ := ((interactionIncreases ε hε lam).2.2 (n + 1)).1 _ (ENNReal.ofReal_pos.2 hR)
    have hC := (arbitraryFieldCovariance _ g (-lam) _ (restrictToTorus (n + 1) k) hg hJ).2.2 (torusProj (n + 1) z) (torusProj (n + 1) (z + w))
    have hC' : 0 ≤ fieldCov (lawT ε g lam R (n, k)) (torusProj (n + 1) z) (torusProj (n + 1) (z + w)) ∧
        fieldCov (lawT ε g lam R (n, k)) (torusProj (n + 1) z) (torusProj (n + 1) (z + w)) ≤ pairMoment (torusCutLaw (n + 1) ε g lam R 0) (torusProj (n + 1) z) (torusProj (n + 1) (z + w)) := by
      rw [lawT, ← ObsLaws.cutLawTop_ofReal hR, ← ObsLaws.cutLawTop_ofReal hR]
      exact hC
    have hL (x : TorusSite (n + 1)) : MemLp (fun φ : TorusField (n + 1) => φ x) 2 (lawT ε g lam R (n, k)) := FieldCovariance.memLp_apply hg.1 _ _ _ x
    have e : ∫ φ, φ (torusProj (n + 1) z) * φ (torusProj (n + 1) (z + w)) ∂lawT ε g lam R (n, k) = fieldCov (lawT ε g lam R (n, k)) (torusProj (n + 1) z) (torusProj (n + 1) (z + w)) +
        fieldMean (lawT ε g lam R (n, k)) (torusProj (n + 1) z) * fieldMean (lawT ε g lam R (n, k)) (torusProj (n + 1) (z + w)) := by
      rw [fieldCov, covariance_eq_sub (hL _) (hL _)]
      simp only [Pi.mul_apply, fieldMean]
      ring
    simp only
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hC'.1]
      exact hC'.2.trans (h1 _ _)
    · rw [abs_mul]
      exact mul_le_mul (h3 z) (h3 (z + w)) (abs_nonneg _) ((abs_nonneg _).trans (h3 z))
  have b1T : ∀ᶠ p in flt a, |∫ φ, φ (torusProj (p.1 + 1) v) ∂lawT ε g lam R p| ≤ K * a * (1 + siteNorm v) :=
    flt_intro N₀ fun n hn k hk => ((H (n + 1) (hn.trans (Nat.le_succ n))).2 a ha _ (growth_restrict hk _)).1 v
  have b1 := limit_le (f' := fun k => ∫ φ, φ v ∂cutLaw ε g lam R k) m1 b1T
  have b2' : IsBoundedUnder (· ≤ ·) (flt a) (norm ∘ fun p : ℕ × Field => ∫ φ, φ (torusProj (p.1 + 1) z) * φ (torusProj (p.1 + 1) (z + w)) ∂lawT ε g lam R p) :=
    isBoundedUnder_of_eventually_le (a := K + K * a * (1 + siteNorm z) * (K * a * (1 + siteNorm (z + w)))) b2
  have b1' : IsBoundedUnder (· ≤ ·) (flt a) (norm ∘ fun p : ℕ × Field => ∫ φ, φ v ∂cutLaw ε g lam R p.2) :=
    isBoundedUnder_of_eventually_le (a := K * a * (1 + siteNorm v)) (flt_intro 0 fun n _ k hk => b1 k hk)
  have h := (m3.sub (m1.zero_mul_isBoundedUnder_le b2')).sub (isBoundedUnder_le_mul_tendsto_zero b1' m2)
  rw [sub_zero, sub_zero] at h
  refine h.congr' (flt_intro 0 fun n _ k hk => ?_)
  have hμ := hexpT (n, k)
  have hν : HasExpMoments (cutLaw ε g lam R k) := by
    rw [← cutLawTop_ofReal ε g lam hR]
    exact (arbitraryFieldLattice ε hε g lam (.ofReal R) k hg (ENNReal.ofReal_pos.2 hR) (.inr ⟨ENNReal.ofReal_lt_top, hχ', a, 1, hk⟩)).2.1
  have hP := hμ.1
  have hQ := hν.1
  have l1 {X : Type} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![x]
    simpa only [Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] using h
  have l2 {X : Type} {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x y : X) : MemLp (fun φ : X → ℝ => φ x * φ y) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![x, y]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  change _ = cov[fun φ => φ (torusProj (n + 1) v), fun φ => φ (torusProj (n + 1) z) * φ (torusProj (n + 1) z + torusProj (n + 1) w); lawT ε g lam R (n, k)] - _
  rw [covariance_eq_sub (l1 hμ _) (l2 hμ _ _), covariance_eq_sub (l1 hν _) (l2 hν _ _), ← torusProj_add]
  simp only [Pi.mul_apply, ← mul_assoc]
  ring

omit hε hg hR in
private theorem summable_exp {c : ℝ} (hc : 0 < c) : Summable fun x : Site => Real.exp (-(c * siteNorm x)) := by simpa using SourceLimit.summable_exp_mul_pow hc 0

omit hR in
/-- The rows on large tori are bounded. -/
private theorem exists_rowT_le (R₁ Cchi : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ R : ℝ, 0 < R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ .ofReal Cchi → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ a : ℝ, 0 ≤ a → ∀ k : TorusField N, (∀ z, |k z| ≤ a * (1 + torusNorm z)) → ∀ v w, |rowT N (torusCutLaw N ε g lam R k) v w| ≤ K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w) := by
  obtain ⟨c, hc, K, hK, N₀, H⟩ := exists_const hε hg R₁ Cchi
  have hS : 0 ≤ ∑' x : Site, Real.exp (-(c * siteNorm x)) := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K * (2 * ∑' x : Site, Real.exp (-(c * siteNorm x))), by positivity, N₀, fun R hR hR₁ hχ N _ hN a ha k hk v w => ?_⟩
  have h := ((H R hR hR₁ hχ N hN).2 a ha k hk).2 v w
  have hv := FiniteSet.siteNorm_nonneg v
  have hw := FiniteSet.siteNorm_nonneg w
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans ?_)
  rw [← mul_sum, sum_add_distrib]
  calc _ ≤ K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w) * (∑' x : Site, Real.exp (-(c * siteNorm x)) + ∑' x : Site, Real.exp (-(c * siteNorm x))) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_exp_torus_le hc _) (sum_exp_torus_le hc _)) (by positivity)
    _ = _ := by ring

private theorem tendsto_row (hχ : cutSusceptibility ε g lam R < ⊤) {a : ℝ} (ha : 0 ≤ a) (v w : Site) :
    Tendsto (fun p : ℕ × Field => rowT (p.1 + 1) (lawT ε g lam R p) v w - rowL (cutLaw ε g lam R p.2) v w) (flt a) (𝓝 0) := by
  classical
  obtain ⟨c, hc, K, hK, N₀, H⟩ := exists_const hε hg R (cutSusceptibility ε g lam R).toReal
  replace H := H R hR le_rfl (by rw [ENNReal.ofReal_toReal hχ.ne])
  have hv := FiniteSet.siteNorm_nonneg v
  have hw := FiniteSet.siteNorm_nonneg w
  set A := K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w) * (Real.exp (c * siteNorm v) + Real.exp (c * siteNorm (v - w))) with hA
  have hA0 : 0 ≤ A := by positivity
  have hex (N : ℕ) [NeZero N] {z : Site} (hz : InTorusCube N z) (u : Site) : Real.exp (-(c * torusNorm (torusProj N z - torusProj N u))) ≤ Real.exp (c * siteNorm u) * Real.exp (-(c * siteNorm z)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := LowerKernel.torusNorm_add_le (torusProj N z - torusProj N u) (torusProj N u)
    rw [sub_add_cancel, FiniteSet.torusNorm_of_cube hz] at h1
    have h2 := LowerKernel.torusNorm_torusProj_le (N := N) u
    nlinarith
  have hB : Summable fun z : Site => A * Real.exp (-(c * siteNorm z)) := (summable_exp hc).mul_left A
  have h1 (z : Site) := tendsto_cov hε hg hR hχ ha v z w
  have hcov : ∀ᶠ p in flt a, ∀ z, InTorusCube (p.1 + 1) z → |cov[fun φ => φ (torusProj (p.1 + 1) v), fun φ => φ (torusProj (p.1 + 1) z) * φ (torusProj (p.1 + 1) z + torusProj (p.1 + 1) w); lawT ε g lam R p]| ≤
      A * Real.exp (-(c * siteNorm z)) := by
    refine flt_intro N₀ fun n hn k hk z hz => ?_
    refine (((H (n + 1) (hn.trans (Nat.le_succ n))).2 a ha _ (growth_restrict hk _)).2 v w (torusProj (n + 1) z)).trans ?_
    rw [hA, mul_assoc _ (_ + _) (Real.exp _), add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hex _ hz v) (hex _ hz (v - w))) (by positivity)
  have hcube (z : Site) : ∀ᶠ p in flt a, InTorusCube (p.1 + 1) z := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (Limits.eventually_cube (Ns := fun n : ℕ => n + 1) (tendsto_add_atTop_nat 1) {z})
    exact flt_intro n₀ fun n hn _ _ => hn₀ n hn z (mem_singleton_self z)
  have h2 (z : Site) := limit_le (f' := fun k => cov[fun φ => φ v, fun φ => φ z * φ (z + w); cutLaw ε g lam R k]) (h1 z) ((hcov.and (hcube z)).mono fun p hp => hp.1 z hp.2)
  have key := tendsto_tsum_sub (l := flt a) (f := fun p z => if InTorusCube (p.1 + 1) z then
      cov[fun φ => φ (torusProj (p.1 + 1) v), fun φ => φ (torusProj (p.1 + 1) z) * φ (torusProj (p.1 + 1) z + torusProj (p.1 + 1) w); lawT ε g lam R p] else 0)
    (f' := fun p z => cov[fun φ => φ v, fun φ => φ z * φ (z + w); cutLaw ε g lam R p.2]) hB
    (fun z => (h1 z).congr' ((hcube z).mono fun p hp => by simp only [hp, ite_true]))
    (hcov.mono fun p hp z => by
      split_ifs with hz
      · exact hp z hz
      · rw [abs_zero]; positivity)
    (flt_intro 0 fun n _ k hk z => h2 z k hk)
  refine key.congr fun p => ?_
  rw [rowT, rowL, sum_eq_tsum_cube]

omit hε hg hR in
private theorem abs_tsum_le {β : Type*} {f B : β → ℝ} (hB : Summable B) (h : ∀ x, |f x| ≤ B x) : |∑' x, f x| ≤ ∑' x, B x := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hB.hasSum fun x => by rw [Real.norm_eq_abs]; exact h x

omit hε hg hR in
private theorem summable_halfKernel_mul (hR2 : 2 ≤ R) : Summable fun v : Site => halfKernel R v * (1 + siteNorm v) := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_heat_decay R
  refine Summable.of_nonneg_of_le (fun v => mul_nonneg (halfKernel_nonneg R v) (by linarith [FiniteSet.siteNorm_nonneg v])) (fun v => ?_) ((SourceLimit.summable_exp_mul_pow hc 1).mul_left C)
  rw [pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h R hR2 le_rfl v) (by linarith [FiniteSet.siteNorm_nonneg v])

/-- **The convergence**, uniform for the sources of the class. -/
theorem eventually_rowCov_sub_le (hχ : cutSusceptibility ε g lam R < ⊤) (hR2 : 2 ≤ R) {a : ℝ} (ha : 0 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Field, HasGrowth a 1 k → |rowCov (n + 1) ε g lam (energy (n + 1) ε g lam) R (restrictToTorus (n + 1) k) - latticeRow ε g lam R k| ≤ η := by
  obtain ⟨K, hK, N₀, H⟩ := exists_rowT_le hε hg R (cutSusceptibility ε g lam R).toReal
  replace H := H R hR le_rfl (by rw [ENNReal.ofReal_toReal hχ.ne])
  have hSk := summable_slopeKernel_mul hε g
  set S := ∑' w : Site, |slopeKernel ε g w| * (1 + siteNorm w) with hS
  have hpos (v : Site) : 0 ≤ 1 + siteNorm v := by linarith [FiniteSet.siteNorm_nonneg v]
  have hT : ∀ᶠ p in flt a, ∀ v w, |rowT (p.1 + 1) (lawT ε g lam R p) v w| ≤ K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w) :=
    flt_intro N₀ fun n hn k hk => H (n + 1) (hn.trans (Nat.le_succ n)) a ha _ (growth_restrict hk _)
  have hL (v w : Site) := limit_le (f' := fun k => rowL (cutLaw ε g lam R k) v w) (tendsto_row hε hg hR hχ ha v w) (hT.mono fun p hp => hp v w)
  have hin (v : Site) {r : Site → ℝ} (hr : ∀ w, |r w| ≤ K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w)) (w : Site) :
      |slopeKernel ε g w * r w| ≤ K * (1 + a) * (1 + siteNorm v) * (|slopeKernel ε g w| * (1 + siteNorm w)) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr w) (abs_nonneg _)).trans (le_of_eq (by ring))
  have hout (v : Site) {r : Site → ℝ} (hr : ∀ w, |r w| ≤ K * (1 + a) * (1 + siteNorm v) * (1 + siteNorm w)) :
      |halfKernel R v * ∑' w, slopeKernel ε g w * r w| ≤ K * (1 + a) * S * (halfKernel R v * (1 + siteNorm v)) := by
    have h := abs_tsum_le (hSk.mul_left _) (hin v hr)
    rw [tsum_mul_left] at h
    rw [abs_mul, abs_of_nonneg (halfKernel_nonneg R v)]
    exact (mul_le_mul_of_nonneg_left h (halfKernel_nonneg R v)).trans (le_of_eq (by ring))
  have h1 (v : Site) : Tendsto (fun p : ℕ × Field => ∑' w, slopeKernel ε g w * rowT (p.1 + 1) (lawT ε g lam R p) v w - ∑' w, slopeKernel ε g w * rowL (cutLaw ε g lam R p.2) v w) (flt a) (𝓝 0) := by
    refine tendsto_tsum_sub (hSk.mul_left (K * (1 + a) * (1 + siteNorm v))) (fun w => ?_) (hT.mono fun p hp => hin v (hp v)) (flt_intro 0 fun n _ k hk => hin v fun w => hL v w k hk)
    simpa only [mul_sub, mul_zero] using (tendsto_row hε hg hR hχ ha v w).const_mul (slopeKernel ε g w)
  have h2 := tendsto_tsum_sub (l := flt a) (f := fun p v => halfKernel R v * ∑' w, slopeKernel ε g w * rowT (p.1 + 1) (lawT ε g lam R p) v w)
    (f' := fun p v => halfKernel R v * ∑' w, slopeKernel ε g w * rowL (cutLaw ε g lam R p.2) v w) ((summable_halfKernel_mul hR2).mul_left (K * (1 + a) * S))
    (fun v => by simpa only [mul_sub, mul_zero] using (h1 v).const_mul (halfKernel R v)) (hT.mono fun p hp v => hout v (hp v)) (flt_intro 0 fun n _ k hk v => hout v fun w => hL v w k hk)
  have h3 := h2.const_mul (energyCoef g lam / 2)
  rw [mul_zero] at h3
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 ((Metric.tendsto_nhds.1 h3) η hη)
  filter_upwards [hP] with n hn k hk
  have h4 := hPQ hn (Filter.eventually_principal.1 hQ k hk)
  rw [Real.dist_eq, sub_zero, mul_sub] at h4
  rw [rowCov_energy hε hg hR, latticeRow]
  exact h4.le

omit hR in
/-- **The bound on large tori**, for lengths and susceptibilities in bounded sets. -/
theorem exists_rowCov_le (R₁ Cchi : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ R : ℝ, 2 ≤ R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ .ofReal Cchi → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ a : ℝ, 0 ≤ a → ∀ k : TorusField N, (∀ z, |k z| ≤ a * (1 + torusNorm z)) → |rowCov N ε g lam (energy N ε g lam) R k| ≤ C * (1 + a) := by
  obtain ⟨K, hK, N₀, H⟩ := exists_rowT_le hε hg R₁ Cchi
  obtain ⟨c, hc, C, hC, hw⟩ := exists_heat_decay R₁
  have hSk := summable_slopeKernel_mul hε g
  have hSv := SourceLimit.summable_exp_mul_pow hc 1
  have hpos (v : Site) : 0 ≤ 1 + siteNorm v := by linarith [FiniteSet.siteNorm_nonneg v]
  set S := ∑' w : Site, |slopeKernel ε g w| * (1 + siteNorm w) with hS
  set V := ∑' v : Site, Real.exp (-(c * siteNorm v)) * (1 + siteNorm v) ^ 1 with hV
  have hS0 : 0 ≤ S := tsum_nonneg fun w => mul_nonneg (abs_nonneg _) (hpos w)
  have hV0 : 0 ≤ V := tsum_nonneg fun v => mul_nonneg (Real.exp_pos _).le (pow_nonneg (hpos v) 1)
  refine ⟨|energyCoef g lam / 2| * (C * K * S * V), by positivity, N₀, fun R hR hR₁ hχ N _ hN a ha k hk => ?_⟩
  have hR0 : 0 < R := by linarith
  have h := H R hR0 hR₁ hχ N hN a ha k hk
  rw [rowCov_energy hε hg hR0, abs_mul]
  have h1 (v : Site) : |halfKernel R v * ∑' w, slopeKernel ε g w * rowT N (torusCutLaw N ε g lam R k) v w| ≤ C * K * S * (1 + a) * (Real.exp (-(c * siteNorm v)) * (1 + siteNorm v) ^ 1) := by
    have h2 := abs_tsum_le (hSk.mul_left (K * (1 + a) * (1 + siteNorm v))) (f := fun w => slopeKernel ε g w * rowT N (torusCutLaw N ε g lam R k) v w) fun w => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (h v w) (abs_nonneg _)).trans (le_of_eq (by ring))
    rw [tsum_mul_left] at h2
    rw [abs_mul, abs_of_nonneg (halfKernel_nonneg R v)]
    have h3 := hpos v
    exact (mul_le_mul (hw R hR hR₁ v) h2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by rw [pow_one]; ring))
  have h4 := abs_tsum_le (hSv.mul_left (C * K * S * (1 + a))) h1
  rw [tsum_mul_left] at h4
  exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (le_of_eq (by ring))

end Limit

end Phi44Eps.Proofs.SpecificHeat
