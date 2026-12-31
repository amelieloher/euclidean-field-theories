module

public import Phi44Eps.Statements.S18A.CostStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S18A.ToSpins.MeanGradient

/-!
# From the observation to the spins: covariances (Lemma 18.5(ii))

Paper `paper/phi44eps.tex`, `l.exist.transfer` (line 7912), proof lines 7934–7944. The target is `observationToSpinsCovariance`.

With `u(η) = 𝔼_{s₀,η}[F]` and `p = K_r^{1/2} p̂` one has `cov_{r,h}(⟨p,φ⟩,F) = ⟨p, ∂𝔼_{r,h}[u]⟩ = ⟨p̂, K_r^{1/2} ∂𝔼_{r,h}[u]⟩`. The inequality of Cauchy and Schwarz with the weights `ς_{r,x}(h)`, the dual form e.obs.dual of the cost, and the
bound of `𝒟_{r,h}(u)` give the claim with the constant `θ² χ e^{χ(1+|λ|)}`.

The paper bounds the susceptibility `χ = χ_{s₀}` of the torus by `2/θ`. Here (e.vol.zero) at the length `s₀` is used: `χ` is at most `∑ₓ |Ḡ_{s₀}(x)| + g_{s₀}² s₀^α`, a number that depends on `ε`, `g` and `s₀` only (`chi_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ToSpins

/-! ### The susceptibility at the length `s₀` -/

section Susceptibility

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

private theorem cube_zero : InTorusCube N 0 := FiniteSet.inTorusCube_of_lt fun k => by
  have := NeZero.pos N
  simp only [Pi.zero_apply, abs_zero, mul_zero]
  exact_mod_cast this

omit [NeZero N] in
private theorem proj_zero : torusProj N 0 = 0 := by
  funext k
  simp [torusProj]

private theorem twoPoint_rep (v : TorusSite N) : twoPoint (torusFieldLaw N ε g lam R 0) (torusRep v) = twoPoint (torusCutLawTop N ε g lam R 0) v := by
  have h := Limits.spinMoment_torusFieldLaw (ε := ε) (g := g) (lam := lam) (R := R) Finset.univ (x := ![0, torusRep v]) fun j _ => by
    fin_cases j
    · exact cube_zero (N := N)
    · change InTorusCube N (torusRep v)
      rw [InTorusCube, torusProj_torusRep]
  rw [spinMoment_pair, spinMoment_pair] at h
  refine h.trans ?_
  change pairMoment _ (torusProj N 0) (torusProj N (torusRep v)) = _
  rw [proj_zero, torusProj_torusRep, twoPoint_eq_pairMoment]

private theorem twoPoint_notMem {x : Site} (hx : ¬InTorusCube N x) : twoPoint (torusFieldLaw N ε g lam R 0) x = 0 := by
  have h := Limits.spinMoment_torusFieldLaw_of_notMem (ε := ε) (g := g) (lam := lam) (R := R) (x := ![0, x]) (Finset.mem_univ (1 : Fin 2)) hx
  rwa [spinMoment_pair] at h

/-- On a good torus the susceptibility at a length `s` is bounded by a number that does not depend on the torus and on the mass. -/
private theorem sum_twoPoint_le {K : GoodTorusConstants} {Rstar Rmax s : ℝ} (hG : IsGoodUpTo K Rstar ε g lam N Rmax) (hs : s ∈ Set.Icc Rstar Rmax) (hs₀ : 0 < s) :
    ∑ v, twoPoint (torusCutLaw N ε g lam s 0) v ≤ ∑' x, |twoPoint (criticalCutLaw ε g s 0) x| + runningCoupling ε g (criticalMass ε g) s ^ 2 * s ^ alphaExp ε := by
  classical
  obtain ⟨i1, h1⟩ := hG.covariance s hs
  set G := twoPoint (torusFieldLaw N ε g lam (ENNReal.ofReal s) 0) with hGdef
  set Gc := twoPoint (criticalCutLaw ε g s 0) with hGc
  have hw (x : Site) : |G x - Gc x| ≤ Real.exp (K.c * siteNorm x / s) * |G x - Gc x| := by
    refine le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ?_)
    exact div_nonneg (mul_nonneg K.c_pos.le (norm_nonneg _)) hs₀.le
  have i2 : Summable fun x => |G x - Gc x| := i1.of_nonneg_of_le (fun x => abs_nonneg _) hw
  have i3 : Summable fun x => |G x| := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image (torusRep : TorusSite N → Site)) fun x hx => ?_
    rw [hGdef, twoPoint_notMem, abs_zero]
    exact fun h => hx (Finset.mem_image.2 ⟨torusProj N x, Finset.mem_univ _, h⟩)
  have i4 : Summable fun x => |Gc x| := by
    refine (i3.add i2).of_nonneg_of_le (fun x => abs_nonneg _) fun x => ?_
    have h := abs_sub (G x) (G x - Gc x)
    rwa [sub_sub_cancel] at h
  have h2 : ∑ v : TorusSite N, |G (torusRep v)| ≤ ∑' x, |G x| := by
    have h := i3.sum_le_tsum (Finset.univ.image (torusRep : TorusSite N → Site)) fun x _ => abs_nonneg _
    rwa [Finset.sum_image fun a _ b _ h => FiniteSet.torusRep_injective h] at h
  calc ∑ v, twoPoint (torusCutLaw N ε g lam s 0) v ≤ ∑ v : TorusSite N, |G (torusRep v)| := Finset.sum_le_sum fun v _ => by
        rw [hGdef, twoPoint_rep, ObsLaws.cutLawTop_ofReal hs₀]
        exact le_abs_self _
    _ ≤ ∑' x, |G x| := h2
    _ ≤ ∑' x, (|Gc x| + |G x - Gc x|) := i3.tsum_le_tsum (fun x => by
        have h := abs_add_le (Gc x) (G x - Gc x)
        rwa [add_sub_cancel] at h) (i4.add i2)
    _ = ∑' x, |Gc x| + ∑' x, |G x - Gc x| := i4.tsum_add i2
    _ ≤ _ := add_le_add le_rfl ((i2.tsum_le_tsum hw i1).trans h1)

end Susceptibility

/-! ### The covariance -/

/-- `K_r^{1/2}` is symmetric. -/
private theorem smooth_symm (M : ObsModel) (r : ℝ) (v w : M.Fld) : (M.smooth r *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M.smooth r *ᵥ w) := by
  have e : (M.smooth r)ᵀ = M.smooth r := by
    ext x y
    rw [Matrix.transpose_apply, ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, Matrix.circulant_apply, ← neg_sub]
    exact (torusFourier M.N).2.2.2.2.2.1 (fun u => Real.exp (-(r ^ 2 / 2) * u)) _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e]

variable {M : ObsModel}

/-- `cov_{r,h}(⟨v,φ⟩, F) = ⟨v, ∂𝔼_{r,h}[u]⟩`. -/
private theorem cov_pairing (hM : M.IsAdmissible) {r : ℝ} (hr : M.s₀ < r) (F : SpinTestFunction (TorusSite M.N)) (h v : M.Fld) :
    cov[fieldPairing v, F.1; torusCutLaw M.N M.ε M.g M.lam r h] = v ⬝ᵥ M.meanGrad (.ofReal r) (condMean M F.1) h := by
  have hP : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam r h) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  have e : (fieldPairing v : M.Fld → ℝ) = fun φ => ∑ x, v x * φ x := funext fun φ => tsum_fintype _
  have h1 (x : TorusSite M.N) : MemLp (fun φ : M.Fld => v x * φ x) 2 (torusCutLaw M.N M.ε M.g M.lam r h) := (FieldCovariance.memLp_apply hM.param.1 (-M.lam) _ h x).const_mul _
  have h2 : MemLp F.1 2 (torusCutLaw M.N M.ε M.g M.lam r h) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  rw [e]
  refine (covariance_fun_sum_left h1 h2).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [covariance_const_mul_left, meanGrad_condMean hM hr]

/-- The bound with the constant `θ² χ e^{χ(1+|λ|)}`. -/
private theorem sq_cov_le (hM : M.IsAdmissible) (hε : 0 < M.ε) (hg : M.g < ⊤) {r : ℝ} (hr : 4 * M.s₀ ≤ r) (h p : M.Fld) (F : SpinTestFunction (TorusSite M.N)) :
    ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F.1; torusCutLaw M.N M.ε M.g M.lam r h] ^ 2) ≤
      .ofReal (M.θ ^ 2 * (chi M * Real.exp (chi M * (1 + |M.lam|)))) * M.cost r *
        .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r h) F.1) := by
  have h₀ := hM.s₀_pos
  have hs : M.s₀ < r := by linarith only [h₀, hr]
  have hr₀ : 0 < r := h₀.trans hs
  have hς (x : TorusSite M.N) : 0 < M.size r x h := zero_lt_one.trans_le (one_le_obsSize hr₀.le x h)
  have hC : 0 ≤ M.θ ^ 2 * (chi M * Real.exp (chi M * (1 + |M.lam|))) := mul_nonneg (sq_nonneg _) (mul_nonneg (chi_nonneg hM) (Real.exp_pos _).le)
  have hP : 0 ≤ M.sizeNormSq r h p := Finset.sum_nonneg fun x _ => mul_nonneg (hς x).le (sq_nonneg _)
  have hα : 0 ≤ r ^ (2 * M.α) := Real.rpow_nonneg hr₀.le _
  have h1 := costDual M hM r h hr _ _ (condMean_hasGradient hM hs F h)
  have h2 := energy_condMean_le hM hε hg hs F h
  set w : M.Fld := M.smooth r *ᵥ M.meanGrad (.ofReal r) (condMean M F.1) h
  set D := dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r h) F.1
  set C := M.θ ^ 2 * (chi M * Real.exp (chi M * (1 + |M.lam|)))
  have h3 : (∑ x, p x * w x) ^ 2 ≤ M.sizeNormSq r h p * ∑ x, w x ^ 2 / M.size r x h := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hς x).le (sq_nonneg _)) (fun x _ => div_nonneg (sq_nonneg _) (hς x).le) fun x _ => le_of_eq ?_
    have := (hς x).ne'
    field_simp
  rw [cov_pairing hM hs, smooth_symm]
  calc ENNReal.ofReal ((∑ x, p x * w x) ^ 2) ≤ .ofReal (M.sizeNormSq r h p) * .ofReal (∑ x, w x ^ 2 / M.size r x h) := by
        rw [← ENNReal.ofReal_mul hP]
        exact ENNReal.ofReal_le_ofReal h3
    _ ≤ .ofReal (M.sizeNormSq r h p) * (M.cost r * .ofReal (r ^ (2 * M.α) * (C * D))) :=
        mul_le_mul_right (h1.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hα)) _)) _
    _ = .ofReal C * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r h p * D) := by
        rw [mul_left_comm (r ^ (2 * M.α)) C D, ENNReal.ofReal_mul hC, mul_right_comm (r ^ (2 * M.α)), ENNReal.ofReal_mul' hP]
        ring

end Phi44Eps.Proofs.ToSpins

namespace Phi44Eps.Proofs

open ToSpins

/-- **Lemma 18.5(ii), From the observation to the spins** (`Phi44Eps.ObservationToSpins.partCovariance.Stmt`; paper, `l.exist.transfer`, line 7912). -/
theorem observationToSpinsCovariance : Phi44Eps.ObservationToSpins.partCovariance.Stmt := by
  intro K₀
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with Rstar hR
  refine ⟨1 / 5, by norm_num, fun ε g s₀ hg => ?_⟩
  set X : ℝ := ∑' x, |twoPoint (criticalCutLaw ε g s₀ 0) x| + runningCoupling ε g (criticalMass ε g) s₀ ^ 2 * s₀ ^ alphaExp ε
  set A : ℝ := cutMass ε s₀ ^ 2 * (|X| * Real.exp (|X| * (2 + |criticalMass ε g|)))
  have hA : 0 ≤ A := by positivity
  refine ⟨A + 1, by positivity, ?_⟩
  intro lam N _ gbar Rmax M _ hS hlam r hr _ h p F
  have hM : M.IsAdmissible := hS.isAdmissible le_rfl hR
  have hs₀ : 0 < s₀ := hM.s₀_pos
  have hmax : 4 * s₀ < Rmax := hS.lt_Rmax
  have hχ : chi M ≤ |X| := (sum_twoPoint_le hS.good ⟨hS.Rstar_le, by linarith only [hs₀, hmax]⟩ hs₀).trans (le_abs_self _)
  have hl : |lam| ≤ 1 + |criticalMass ε g| := by
    have h1 : criticalMass ε g < lam := hS.good.criticalMass_lt
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [h1, neg_abs_le (criticalMass ε g)]
    · linarith only [hlam, le_abs_self (criticalMass ε g)]
  have hle : M.θ ^ 2 * (chi M * Real.exp (chi M * (1 + |M.lam|))) ≤ A + 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (le_add_of_nonneg_right zero_le_one)
    refine mul_le_mul hχ (Real.exp_le_exp.2 (mul_le_mul hχ ?_ (by positivity) (abs_nonneg _))) (Real.exp_pos _).le (abs_nonneg _)
    change 1 + |lam| ≤ _
    linarith only [hl]
  exact (sq_cov_le hM hS.ε_pos hg hr h p F).trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) _)

end Phi44Eps.Proofs
