module

public import Phi44Eps.Proofs.S1314.SpecificHeat.Energy
public import Phi44Eps.Proofs.Foundations.PressureSecond.Limit
import Phi44Eps.Proofs.S1314.SpecificHeat.Tannery
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.Covariance
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.Sources.Decay

/-!
# The variance of the energy in large tori

Paper `paper/phi44eps.tex`, Proposition 14.5 (lines 5316–5330): `n⁻³ var(B)` converges to the second derivative of the pressure. The sum over the torus is unfolded with the summable kernel on `ℤ³`; the
covariances of two pairs of spins have the majorant `4 G(0)(G(x) + G(x-w))`, which converges in `ℓ¹`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open PressureSecond FrozenLimit

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem ferro (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) : IsFerromagnetic (torusCutInteraction N ε lam R) := ((interactionIncreases ε hε lam).2.2 N).1 R hR

private theorem spinMoment_translate (R : ℝ≥0∞) {m : ℕ} (x : Fin m → TorusSite N) (a : TorusSite N) :
    spinMoment (torusCutLawTop N ε g lam R 0) univ (fun i => x i + a) = spinMoment (torusCutLawTop N ε g lam R 0) univ x := by
  have h := freeStateInvariant.2 N ε g lam (torusCutKernelTop N ε R) 0 a
  have hm : Measurable fun (φ : TorusField N) y => φ (y + a) := by fun_prop
  have h' : (torusCutLawTop N ε g lam R 0).map (fun φ y => φ (y + a)) = torusCutLawTop N ε g lam R 0 := h
  conv_rhs => rw [← h']
  have hc : Measurable fun φ : TorusField N => ∏ i, φ (x i) := measurable_fun_prod _ fun i _ => measurable_pi_apply (x i)
  rw [spinMoment, spinMoment, integral_map hm.aemeasurable hc.aestronglyMeasurable]

private theorem pairCov_translate (R : ℝ≥0∞) (x y u v a : TorusSite N) :
    pairCov (torusCutLawTop N ε g lam R 0) (x + a) (y + a) (u + a) (v + a) = pairCov (torusCutLawTop N ε g lam R 0) x y u v := by
  have h2 (z w : TorusSite N) := spinMoment_translate (ε := ε) (g := g) (lam := lam) R ![z, w] a
  have h4 := spinMoment_translate (ε := ε) (g := g) (lam := lam) R ![x, y, u, v] a
  have e2 (z w : TorusSite N) : (fun i => ![z, w] i + a) = ![z + a, w + a] := by
    funext i
    fin_cases i <;> rfl
  have e4 : (fun i => ![x, y, u, v] i + a) = ![x + a, y + a, u + a, v + a] := by
    funext i
    fin_cases i <;> rfl
  simp only [e2] at h2
  rw [e4] at h4
  rw [pairCov, pairCov, h4, h2, h2]

/-- The sum over the torus of the covariances with one pair at the origin. -/
private noncomputable def torusRow (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (w v : Site) : ℝ :=
  ∑ x, pairCov (torusCutLawTop N ε g lam ⊤ 0) 0 (torusProj N w) x (x + torusProj N v)

/-- The variance per site. -/
private theorem variance_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) :
    ((N : ℝ) ^ 3)⁻¹ * Var[energy N ε g lam; torusCutLawTop N ε g lam ⊤ 0] =
      slopeCoef g lam / 4 * ∑' w, slopeKernel ε g w * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v := by
  set μ := torusCutLawTop N ε g lam ⊤ 0 with hμd
  have hμ : HasExpMoments μ := ((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hg (ferro hε ENNReal.zero_lt_top)).1
  have hL (x y : TorusSite N) : MemLp (fun φ : TorusField N => φ x * φ y) 2 μ := by
    have h := FreeInequalities.memLp_prod hμ univ ![x, y]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hE : MemLp (energy N ε g lam) 2 μ := by
    have e : energy N ε g lam = fun φ => energyCoef g lam / 2 * ∑ u, ∑ x, energyKernel N ε g u * (φ x * φ (x + u)) := rfl
    rw [e]
    exact (memLp_finsetSum _ fun u _ => memLp_finsetSum _ fun x _ => (hL x (x + u)).const_mul _).const_mul _
  have hN : ((N : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hcard : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [TorusSite, ZMod.card]
  have h1 (w : Site) : ∑ x, cov[energy N ε g lam, fun φ => φ x * φ (x + torusProj N w); μ] =
      (N : ℝ) ^ 3 * (energyCoef g lam / 2 * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v) := by
    have h2 (x : TorusSite N) : cov[energy N ε g lam, fun φ => φ x * φ (x + torusProj N w); μ] = energyCoef g lam / 2 * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v := by
      rw [covariance_comm, ← (cov_energy hε g lam hμ (hL x (x + torusProj N w))).tsum_eq, tsum_mul_left]
      congr 1
      refine tsum_congr fun v => ?_
      congr 1
      rw [torusRow, ← Equiv.sum_comp (Equiv.addRight x)]
      refine sum_congr rfl fun y _ => ?_
      rw [covariance_mul_mul hμ, ← pairCov_translate ⊤ 0 (torusProj N w) y (y + torusProj N v) x, Equiv.coe_addRight, zero_add, add_comm x (torusProj N w), add_right_comm]
    rw [sum_congr rfl fun x _ => h2 x, sum_const, card_univ, nsmul_eq_mul, hcard]
  rw [← covariance_self hE.aemeasurable, ← (cov_energy hε g lam hμ hE).tsum_eq, tsum_mul_left]
  simp only [h1]
  have e (w : Site) : slopeKernel ε g w * ((N : ℝ) ^ 3 * (energyCoef g lam / 2 * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v)) =
      (N : ℝ) ^ 3 * (energyCoef g lam / 2) * (slopeKernel ε g w * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v) := by ring
  simp only [e]
  rw [tsum_mul_left, ← energyCoef_sq]
  generalize ∑' w, slopeKernel ε g w * ∑' v, slopeKernel ε g v * torusRow N ε g lam w v = S
  generalize (N : ℝ) ^ 3 = n at hN
  field_simp
  ring

/-- The bound of the covariances of two pairs. -/
private theorem pairCov_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (y x v : TorusSite N) :
    |pairCov (torusCutLawTop N ε g lam ⊤ 0) 0 y x v| ≤
      2 * twoPoint (torusCutLawTop N ε g lam ⊤ 0) 0 * (pairMoment (torusCutLawTop N ε g lam ⊤ 0) 0 x + pairMoment (torusCutLawTop N ε g lam ⊤ 0) y x) := by
  set μ := torusCutLawTop N ε g lam ⊤ 0 with hμd
  obtain ⟨hμ, hG⟩ : HasExpMoments μ ∧ GriffithsInequalities μ := (correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hg (ferro (N := N) (lam := lam) hε ENNReal.zero_lt_top)
  have hC : CovarianceBound μ := (correlationInequalitiesCovariance (TorusSite N) g (-lam) _ hg (ferro (N := N) (lam := lam) hε ENNReal.zero_lt_top)).2
  have h0 (z w : TorusSite N) : 0 ≤ pairMoment μ z w := by
    rw [FreeInequalities.pairMoment_eq]
    exact (hG 2 0 ![z, w] Fin.elim0).1
  have hd (z : TorusSite N) : pairMoment μ z z = twoPoint μ 0 := by
    have h := spinMoment_translate (ε := ε) (g := g) (lam := lam) (N := N) ⊤ ![0, 0] z
    have e : (fun i => ![(0 : TorusSite N), 0] i + z) = ![z, z] := by
      funext i
      fin_cases i <;> exact zero_add z
    rw [e, ← FreeInequalities.pairMoment_eq, ← FreeInequalities.pairMoment_eq] at h
    exact h
  have hi (z w : TorusSite N) : Integrable (fun φ : TorusField N => φ z * φ w) μ := by
    simpa [Fin.prod_univ_two] using FreeInequalities.integrable_prod hμ univ ![z, w]
  have hD (z w : TorusSite N) : pairMoment μ z w ≤ twoPoint μ 0 := by
    have h1 : pairMoment μ z w ≤ (pairMoment μ z z + pairMoment μ w w) / 2 := by
      simp only [pairMoment]
      rw [← integral_add (hi z z) (hi w w), ← integral_div]
      exact integral_mono (hi z w) (((hi z z).add (hi w w)).div_const 2) fun φ => by
        simp only
        nlinarith [sq_nonneg (φ z - φ w)]
    rw [hd, hd] at h1
    linarith
  have hle : pairCov μ 0 y x v ≤ 2 * (pairMoment μ 0 x * pairMoment μ y v + pairMoment μ 0 v * pairMoment μ y x) := by
    have h := hC 2 2 ![0, y] ![x, v]
    have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, e0, e1, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h' := covariance_mul_mul hμ 0 y x v
    refine (h'.symm.le.trans h).trans (le_of_eq ?_)
    simp only [pairMoment]
    ring
  have hge : 0 ≤ pairCov μ 0 y x v := by
    have h := (hG 2 2 ![0, y] ![x, v]).2
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h.trans_eq (covariance_mul_mul hμ 0 y x v)
  rw [abs_of_nonneg hge]
  refine hle.trans ?_
  have h1 := mul_le_mul_of_nonneg_left (hD y v) (h0 0 x)
  have h2 := mul_le_mul_of_nonneg_right (hD 0 v) (h0 y x)
  linarith

end Torus

section Limit

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hχ : chiTop ε g lam ⊤ < ⊤)
include hε hg

private theorem params :  ParamsConverge (atTop : Filter ℕ) (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ⊤) ε g lam ⊤ := by
  refine ⟨.of_forall fun _ => ⟨hε, hg, ENNReal.zero_lt_top⟩, ⟨hε, hg, ENNReal.zero_lt_top⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds, fun h => ?_⟩
  simp only [h, ite_true]
  exact tendsto_const_nhds

private theorem family : Limits.LimitFamily (atTop : Filter ℕ) (fun n => torusFieldLaw (n + 1) ε g lam ⊤ 0) (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ⊤) :=
  Limits.limitFamily_torus (Ns := fun n => n + 1) (params hε hg) (tendsto_add_atTop_nat 1)

omit hε hg in
private theorem pairMoment_field {n : ℕ} {x y : Site} (hx : InTorusCube (n + 1) x) (hy : InTorusCube (n + 1) y) :
    pairMoment (torusFieldLaw (n + 1) ε g lam ⊤ 0) x y = pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) (torusProj _ x) (torusProj _ y) := by
  rw [FreeInequalities.pairMoment_eq, FreeInequalities.pairMoment_eq, Limits.spinMoment_torusFieldLaw univ (x := ![x, y]) fun j _ => by fin_cases j <;> assumption]
  congr 1
  funext i
  fin_cases i <;> rfl

include hχ

/-- The sums over the tori converge. -/
private theorem tendsto_torusRow (w v : Site) :
    Tendsto (fun n : ℕ => torusRow (n + 1) ε g lam w v) atTop (𝓝 (∑' x, pairCov (cutLawTop ε g lam ⊤ 0) 0 w x (x + v))) := by
  have hF := family hε hg
  have hP := params hε hg
  have hcube (s : Finset Site) := Limits.eventually_cube (Ns := fun n : ℕ => n + 1) (tendsto_add_atTop_nat 1) s
  set D := twoPoint (cutLawTop ε g lam ⊤ 0) 0 + 1 with hD
  have hdiag := hF.eventually_diag_le hP hχ
  set M : Site → ℝ := fun x => 2 * D * (pairMoment (cutLawTop ε g lam ⊤ 0) 0 x + pairMoment (cutLawTop ε g lam ⊤ 0) w x) with hM
  have hpos (x y : Site) : 0 ≤ pairMoment (cutLawTop ε g lam ⊤ 0) x y := Sources.pairMoment_freeState_nonneg hg (Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top) x y
  have hsum (x : Site) : Summable fun u => pairMoment (cutLawTop ε g lam ⊤ 0) x u := by
    have h := Limits.tsum_pair_eq hε hg ENNReal.zero_lt_top x
    exact (ENNReal.summable_toReal (h ▸ hχ.ne)).congr fun u => ENNReal.toReal_ofReal (hpos x u)
  have hD0 : 0 ≤ 2 * D := by
    have := hpos 0 0
    simp only [hD, twoPoint]
    simp only [pairMoment] at this
    linarith
  have key := tendsto_tsum_of_l1 (l := (atTop : Filter ℕ))
    (f := fun n z => open Classical in if InTorusCube (n + 1) z then pairCov (torusCutLawTop (n + 1) ε g lam ⊤ 0) 0 (torusProj _ w) (torusProj _ z) (torusProj _ z + torusProj _ v) else 0)
    (m := fun n z => 2 * D * (pairMoment (torusFieldLaw (n + 1) ε g lam ⊤ 0) 0 z + pairMoment (torusFieldLaw (n + 1) ε g lam ⊤ 0) w z))
    (F := fun x => pairCov (cutLawTop ε g lam ⊤ 0) 0 w x (x + v)) (M := M) (((hsum 0).add (hsum w)).mul_left _) (fun z => ?_) ?_ ?_
  · refine key.2.congr fun n => ?_
    rw [torusRow, sum_eq_tsum_cube]
  · have h2 (x y : Site) := hF.tendsto_spinMoment hP hχ ![x, y]
    have h4 := hF.tendsto_spinMoment hP hχ ![0, w, z, z + v]
    refine (h4.sub ((h2 0 w).mul (h2 z (z + v)))).congr' ?_
    filter_upwards [hcube {0, w, z, z + v}] with n hn
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hn
    obtain ⟨c0, c1, c2, c3⟩ := hn
    rw [ite_eq_left c2, ← torusProj_add, pairCov, Limits.spinMoment_torusFieldLaw univ (x := ![0, w, z, z + v]) fun j _ => by fin_cases j <;> assumption,
      Limits.spinMoment_torusFieldLaw univ (x := ![0, w]) fun j _ => by fin_cases j <;> assumption, Limits.spinMoment_torusFieldLaw univ (x := ![z, z + v]) fun j _ => by fin_cases j <;> assumption]
    have p0 : torusProj (n + 1) 0 = 0 := by
      funext i
      simp [torusProj]
    have e2 (x y : Site) : (fun j => torusProj (n + 1) (![x, y] j)) = ![torusProj _ x, torusProj _ y] := by
      funext i
      fin_cases i <;> rfl
    have e4 : (fun j => torusProj (n + 1) (![0, w, z, z + v] j)) = ![0, torusProj _ w, torusProj _ z, torusProj _ (z + v)] := by
      funext i
      fin_cases i
      · exact p0
      all_goals rfl
    rw [e4, e2, e2, p0]
  · have h1 := (hF.tendsto_l1 hP hχ 0).add (hF.tendsto_l1 hP hχ w)
    rw [add_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * D)) h1 (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
    simp only
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul hD0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hM]
    rw [← mul_sub, abs_mul, abs_of_nonneg hD0, add_sub_add_comm]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hD0
  · filter_upwards [hdiag, hcube {0, w}, hF.nonneg] with n h1 h2 h3 z
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h2
    have h4 := h3 0 z
    have h5 := h3 w z
    split_ifs with hz
    · have p0 : torusProj (n + 1) 0 = 0 := by
        funext i
        simp [torusProj]
      refine (pairCov_bounds hε hg _ _ _).trans ?_
      have e0 := pairMoment_field (ε := ε) (g := g) (lam := lam) h2.1 h2.1
      have h6 := h1 0
      rw [e0, p0] at h6
      rw [pairMoment_field h2.1 hz, p0] at h4 ⊢
      rw [pairMoment_field h2.2 hz] at h5 ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 zero_le_two) (add_nonneg h4 h5)
    · rw [abs_zero]
      exact mul_nonneg hD0 (add_nonneg h4 h5)

/-- **The variance of the energy per site** tends to the value of the second derivative of the pressure. -/
theorem tendsto_variance_energy : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ * Var[energy (n + 1) ε g lam; torusCutLawTop (n + 1) ε g lam ⊤ 0]) atTop
    (𝓝 (slopeCoef g lam / 4 * siteSum (slopeKernel ε g) (cutLawTop ε g lam ⊤ 0))) := by
  have hK := (summable_slopeKernel (g := g) hε).abs
  have hF := family hε hg
  have hP := params hε hg
  -- the rows are bounded
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ w v, |torusRow (n + 1) ε g lam w v| ≤ B := by
    set D := twoPoint (cutLawTop ε g lam ⊤ 0) 0 + 1 with hD
    set X := (chiTop ε g lam ⊤ + ENNReal.ofReal 1).toReal with hX
    have hXt : chiTop ε g lam ⊤ + ENNReal.ofReal 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hχ.ne, ENNReal.ofReal_ne_top⟩
    refine ⟨2 * D * (X + X), ?_⟩
    filter_upwards [hF.eventually_susceptibility_le hP hχ one_pos, hF.eventually_diag_le hP hχ, Limits.eventually_cube (Ns := fun n : ℕ => n + 1) (tendsto_add_atTop_nat 1) {0}] with n h1 h2 h3 w v
    have c0 := h3 0 (mem_singleton_self _)
    have p0 : torusProj (n + 1) 0 = 0 := by
      funext i
      simp [torusProj]
    have hχn (y : TorusSite (n + 1)) : (∀ x, 0 ≤ pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) y x) ∧ ∑ x, pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) y x ≤ X := by
      have hn (z w : TorusSite (n + 1)) : 0 ≤ pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) z w := by
        rw [FreeInequalities.pairMoment_eq]
        exact (((correlationInequalitiesGriffiths (TorusSite (n + 1)) g).1 (-lam) _ hg (ferro hε ENNReal.zero_lt_top)).2 2 0 ![z, w] Fin.elim0).1
      refine ⟨hn y, ?_⟩
      have e : ∑ x, pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) y x = ∑ x, pairMoment (torusCutLawTop (n + 1) ε g lam ⊤ 0) 0 x := by
        rw [← Equiv.sum_comp (Equiv.addRight y)]
        refine sum_congr rfl fun x _ => ?_
        have h := spinMoment_translate (ε := ε) (g := g) (lam := lam) (N := n + 1) ⊤ ![0, x] y
        have e2 : (fun i => ![0, x] i + y) = ![y, x + y] := by
          funext i
          fin_cases i
          · exact zero_add y
          · rfl
        rw [e2, ← FreeInequalities.pairMoment_eq, ← FreeInequalities.pairMoment_eq] at h
        exact h
      rw [e]
      rw [Limits.lawSusceptibility_torusFieldLaw] at h1
      refine (ENNReal.ofReal_le_iff_le_toReal hXt).1 ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hn 0 x]
      exact h1
    have hd : twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) 0 ≤ D := by
      have h6 := h2 0
      rw [pairMoment_field c0 c0, p0] at h6
      exact h6
    have hd0 : 0 ≤ twoPoint (torusCutLawTop (n + 1) ε g lam ⊤ 0) 0 := (hχn 0).1 0
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => pairCov_bounds hε hg _ _ _).trans ?_)
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) (add_le_add (hχn 0).2 (hχn _).2) (add_nonneg (sum_nonneg fun x _ => (hχn 0).1 x) (sum_nonneg fun x _ => (hχn _).1 x)) ?_
    linarith [hd0.trans hd]
  -- the limit of the double sums
  have h1 (w : Site) : Tendsto (fun n : ℕ => ∑' v, slopeKernel ε g v * torusRow (n + 1) ε g lam w v) atTop
      (𝓝 (∑' v, slopeKernel ε g v * ∑' x, pairCov (cutLawTop ε g lam ⊤ 0) 0 w x (x + v))) := by
    refine tendsto_tsum_of_dominated_convergence (hK.mul_right B) (fun v => (tendsto_torusRow hε hg hχ w v).const_mul _) ?_
    filter_upwards [hB] with n hn v
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hn w v) (abs_nonneg _)
  have h2 : Tendsto (fun n : ℕ => ∑' w, slopeKernel ε g w * ∑' v, slopeKernel ε g v * torusRow (n + 1) ε g lam w v) atTop
      (𝓝 (∑' w, slopeKernel ε g w * ∑' v, slopeKernel ε g v * ∑' x, pairCov (cutLawTop ε g lam ⊤ 0) 0 w x (x + v))) := by
    refine tendsto_tsum_of_dominated_convergence (hK.mul_right ((∑' v, |slopeKernel ε g v|) * B)) (fun w => (h1 w).const_mul _) ?_
    filter_upwards [hB] with n hn w
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine tsum_of_norm_bounded (hK.hasSum.mul_right B) fun v => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hn w v) (abs_nonneg _)
  have h3 : ∑' w, slopeKernel ε g w * ∑' v, slopeKernel ε g v * ∑' x, pairCov (cutLawTop ε g lam ⊤ 0) 0 w x (x + v) = siteSum (slopeKernel ε g) (cutLawTop ε g lam ⊤ 0) := by
    have hs : Summable fun t : Site × Site × Site => slopeKernel ε g t.1 * slopeKernel ε g t.2.2 * pairCov (cutLawTop ε g lam ⊤ 0) 0 t.1 t.2.1 (t.2.1 + t.2.2) :=
      Summable.of_norm_bounded (summable_majorant hε hg hχ) fun t => abs_term_le hε hg hg le_rfl t
    have hs' : Summable fun t : Site × Site × Site => slopeKernel ε g t.1 * slopeKernel ε g t.2.1 * pairCov (cutLawTop ε g lam ⊤ 0) 0 t.1 t.2.2 (t.2.2 + t.2.1) :=
      (Equiv.prodCongr (Equiv.refl Site) (Equiv.prodComm Site Site)).summable_iff.2 hs
    rw [siteSum, ← (Equiv.prodCongr (Equiv.refl Site) (Equiv.prodComm Site Site)).tsum_eq]
    refine Eq.trans ?_ hs'.tsum_prod.symm
    refine tsum_congr fun w => ?_
    rw [(hs'.prod_factor w).tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [← mul_assoc, ← tsum_mul_left]
  rw [← h3]
  exact (h2.const_mul _).congr fun n => (variance_eq hε hg).symm

end Limit

end Phi44Eps.Proofs.SpecificHeat
