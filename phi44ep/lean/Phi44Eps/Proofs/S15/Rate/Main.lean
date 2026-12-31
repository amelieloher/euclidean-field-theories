module

public import Phi44Eps.Statements.S15.ResponseStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.Rate.Length
import Phi44Eps.Proofs.S15.Rate.Lower
import Phi44Eps.Proofs.S15.Rate.Quotient
import Phi44Eps.Proofs.S15.Rate.Torus
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S1112.Analytic.Critical

/-!
# Dependence on the rate for the critical dynamics

Paper `paper/phi44eps.tex`, `l.vol.rate` (line 5894) with its proof (5901–5932). The target is `responseRateDependenceCritical`.
* `form_facts`: `Γ_κ[v] = ∫ u/(u+κ) σ_v(du)` with `∫ u σ_v(du) = |v|² > 0`. So it is continuous and strictly decreasing, tends to zero at infinity, and is at most `𝔼[X_v²]`.
* `form_tendsto_zero`: by `critical_lower` and the upper bound it tends to `𝔼[X_v²]` as `κ ↓ 0`.
* `sum_tendsto_atTop`: for `v = 1_Q` with a cube `Q`, e.vol.schur bounds `L(κ)^α` from below by `𝔼[X_v²]/|Q|` in the limit. The susceptibility at `λ_c` is infinite, so `L(κ) → ∞`. The cube has twice the side of a cube that carries a large part of the
  susceptibility, and the loss of a factor eight at the boundary is harmless.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs

namespace RateDependence

variable {ε : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field}

omit [IsProbabilityMeasure P] in
/-- `𝔼[X_v(0)²]` is the variance for the critical field. -/
private theorem corr_zero (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hφ : IsCriticalDynamics ε g W φ P) {v : Field} (hv : Summable fun x => |v x|) :
    observableCorr φ P (fieldPairing v) (fieldPairing v) 0 = ∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g := by
  have hL := ((criticalLimitOfMoments ε hε g hg).2.2.2 v v hv hv).1
  have h1 := hφ.data.initial_law.integral_comp (f := fun ψ => fieldPairing v ψ ^ 2) (hL.aestronglyMeasurable.pow 2)
  rw [← h1]
  simp only [observableCorr, Real.toNNReal_zero, Function.comp_def, pow_two]

/-- The facts that follow from the spectral measure (paper, line 5908). -/
private theorem form_facts (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsCriticalDynamics ε g W φ P) {v : Field} (hv : Summable fun x => |v x|) (hv0 : v ≠ 0) :
    ContinuousOn (fun κ => responseForm φ P κ v) (Set.Ioi 0) ∧ StrictAntiOn (fun κ => responseForm φ P κ v) (Set.Ioi 0) ∧
      Tendsto (fun κ => responseForm φ P κ v) atTop (𝓝 0) ∧ ∀ κ, 0 < κ → responseForm φ P κ v ≤ ∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g := by
  obtain ⟨σ, hσ⟩ := (responseSpectrum ε hε g hg hg').2 Ω P W φ hφ v hv
  have := hσ.finite
  have h0 := hσ.nonneg
  have hpos : σ (Set.Ioi 0) ≠ 0 := fun h1 => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
    have h2 : 0 < ∑' x, v x ^ 2 := hσ.first_moment.2.1.tsum_pos (fun x => sq_nonneg _) x (sq_pos_of_ne_zero hx)
    have h3 : ∀ᵐ u ∂σ, u = 0 := by
      have a1 : ∀ᵐ u ∂σ, u ∉ Set.Iio 0 := measure_eq_zero_iff_ae_notMem.1 h0
      have a2 : ∀ᵐ u ∂σ, u ∉ Set.Ioi 0 := measure_eq_zero_iff_ae_notMem.1 h1
      filter_upwards [a1, a2] with u b1 b2
      exact le_antisymm (not_lt.1 b2) (not_lt.1 b1)
    rw [← hσ.first_moment.2.2, integral_congr_ae h3, integral_zero] at h2
    exact lt_irrefl _ h2
  refine ⟨(quotient_continuousOn h0).congr fun κ hκ => hσ.quadratic κ hκ, (quotient_strictAnti h0 hpos).congr fun κ hκ => (hσ.quadratic κ hκ).symm, ?_, fun κ hκ => ?_⟩
  · refine (quotient_tendsto_atTop h0).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with κ hκ using (hσ.quadratic κ hκ).symm
  · have h1 := hσ.corr 0
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h1
    rw [hσ.quadratic κ hκ, ← corr_zero hε hg hφ hv, h1]
    exact quotient_le h0 hκ

/-- Step 2: `Γ_κ[v] → 𝔼[X_v²]` as `κ ↓ 0`, from the lower bound at every large length `r`. -/
private theorem tendsto_of_bounds {f : ℝ → ℝ} {E C N R₀ γ : ℝ} (hγ : 0 < γ) (hup : ∀ κ, 0 < κ → f κ ≤ E)
    (hlow : ∀ r, R₀ ≤ r → ∃ D : ℝ, 0 ≤ D ∧ ∀ κ, 0 < κ → (E - C * r ^ (-γ) * N) / (1 + κ * D) ≤ f κ) : Tendsto f (𝓝[>] 0) (𝓝 E) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : Tendsto (fun r : ℝ => E - C * r ^ (-γ) * N) atTop (𝓝 E) := by
      have h2 := (((tendsto_rpow_neg_atTop hγ).const_mul C).mul_const N).const_sub E
      rwa [mul_zero, zero_mul, sub_zero] at h2
    obtain ⟨r, h2, h3⟩ := ((h1.eventually_const_lt ha).and (eventually_ge_atTop R₀)).exists
    obtain ⟨D, -, hD⟩ := hlow r h3
    have h4 : Tendsto (fun κ : ℝ => (E - C * r ^ (-γ) * N) / (1 + κ * D)) (𝓝[>] 0) (𝓝 (E - C * r ^ (-γ) * N)) := by
      have h5 : Tendsto (fun κ : ℝ => (E - C * r ^ (-γ) * N) / (1 + κ * D)) (𝓝 0) (𝓝 ((E - C * r ^ (-γ) * N) / (1 + 0 * D))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mul_const D)) (by norm_num)
      rw [zero_mul, add_zero, div_one] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    filter_upwards [h4.eventually_const_lt h2, self_mem_nhdsWithin] with κ h5 h6
    exact h5.trans_le (hD κ h6)
  · filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (hup κ hκ).trans_lt ha

/-! ### The susceptibility -/

/-- The partial sums of the critical two-point function are unbounded. -/
private theorem exists_box_sum_gt (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (M : ℝ) : ∃ m : ℕ, M < ∑ x ∈ box m, twoPoint (criticalLaw ε g) x := by
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hnn := LatticeAnalytic.twoPoint_critical_nonneg hε' hg
  have h1 : ¬ Summable (twoPoint (criticalLaw ε g)) := fun h => by
    have h2 := Threshold.susceptibility_criticalMass hε' hg
    have h3 : ∑' x : Site, ENNReal.ofReal (twoPoint (criticalLaw ε g) x) = ⊤ := h2
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn h] at h3
    exact ENNReal.ofReal_ne_top h3
  by_contra hn
  push Not at hn
  refine h1 (summable_of_sum_le hnn (c := M) fun s => ?_)
  obtain ⟨m, hm⟩ := FiniteSet.exists_subset_box s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hm fun x _ _ => hnn x).trans (hn m)

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The indicator function of a finite set. -/
private noncomputable def indic (Q : Finset Site) : Field := Set.indicator (Q : Set Site) 1

private theorem indic_apply (Q : Finset Site) (x : Site) : indic Q x = if x ∈ Q then 1 else 0 := by
  classical
  simp [indic, Set.indicator_apply]

private theorem summable_indic (Q : Finset Site) : Summable fun x => |indic Q x| :=
  summable_of_ne_finset_zero (s := Q) fun x hx => by rw [indic_apply, ite_eq_right hx, abs_zero]

private theorem tsum_sq_indic (Q : Finset Site) : ∑' x, indic Q x ^ 2 = Q.card := by
  rw [tsum_eq_sum (s := Q) fun x hx => by rw [indic_apply, ite_eq_right hx, zero_pow two_ne_zero], Finset.sum_congr rfl fun x hx => by rw [indic_apply, ite_eq_left hx, one_pow]]
  simp

private theorem pairing_indic (Q : Finset Site) (ψ : Field) : fieldPairing (indic Q) ψ = ∑ x ∈ Q, ψ x := by
  rw [fieldPairing, tsum_eq_sum (s := Q) fun x hx => by rw [indic_apply, ite_eq_right hx, zero_mul]]
  exact Finset.sum_congr rfl fun x hx => by rw [indic_apply, ite_eq_left hx, one_mul]

/-- `𝔼[(∑_{x ∈ Q} φ(x))²] ≥ |Q|/8 ∑_{x ∈ 𝒬_m} 𝔼[φ(0)φ(x)]` for the cube `Q = 𝒬_{2m}`. -/
private theorem variance_box_ge (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (m : ℕ) :
    ((box (2 * m)).card : ℝ) / 8 * ∑ x ∈ box m, twoPoint (criticalLaw ε g) x ≤ ∫ ψ, fieldPairing (indic (box (2 * m))) ψ ^ 2 ∂criticalLaw ε g := by
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hnn := LatticeAnalytic.twoPoint_critical_nonneg hε' hg
  have hL (x : Site) : MemLp (fun ψ : Field => ψ x) 2 (criticalLaw ε g) := by
    have h := ((criticalLimitOfMoments ε hε g hg).2.2.2 _ _ (summable_indic {x}) (summable_indic {x})).1
    have e : fieldPairing (indic {x}) = fun ψ => ψ x := funext fun ψ => by rw [pairing_indic, Finset.sum_singleton]
    rwa [e] at h
  have hi (x y : Site) : Integrable (fun ψ : Field => ψ x * ψ y) (criticalLaw ε g) := (hL x).integrable_mul (hL y)
  have e : ∫ ψ, fieldPairing (indic (box (2 * m))) ψ ^ 2 ∂criticalLaw ε g = ∑ x ∈ box (2 * m), ∑ y ∈ box (2 * m), twoPoint (criticalLaw ε g) (y - x) := by
    simp only [pairing_indic, pow_two, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    exact Finset.sum_congr rfl fun y _ => LatticeAnalytic.pairMoment_critical hε' hg x y
  have hsub : box m ⊆ box (2 * m) := fun x hx => mem_box.2 fun i => by
    have h := mem_box.1 hx i
    push_cast
    constructor <;> linarith only [h.1, h.2, Int.natCast_nonneg m]
  have hrow (x : Site) (hx : x ∈ box m) : ∑ z ∈ box m, twoPoint (criticalLaw ε g) z ≤ ∑ y ∈ box (2 * m), twoPoint (criticalLaw ε g) (y - x) := by
    calc ∑ z ∈ box m, twoPoint (criticalLaw ε g) z = ∑ y ∈ (box m).map (Equiv.addRight x).toEmbedding, twoPoint (criticalLaw ε g) (y - x) := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun z _ => by rw [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hnn _
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
          refine mem_box.2 fun i => ?_
          have h1 := mem_box.1 hz i
          have h2 := mem_box.1 hx i
          simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, Pi.add_apply]
          push_cast
          constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hcard : ((box (2 * m)).card : ℝ) / 8 ≤ (box m).card := by
    rw [Pressure.card_box, Pressure.card_box, div_le_iff₀ (by norm_num)]
    push_cast
    have h1 : (2 * (2 * (m : ℝ)) + 1) ^ 3 ≤ (2 * (2 * m + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  rw [e]
  calc _ ≤ ((box m).card : ℝ) * ∑ x ∈ box m, twoPoint (criticalLaw ε g) x := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun x _ => hnn x)
    _ = ∑ _x ∈ box m, ∑ z ∈ box m, twoPoint (criticalLaw ε g) z := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ box m, ∑ y ∈ box (2 * m), twoPoint (criticalLaw ε g) (y - x) := Finset.sum_le_sum hrow
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Finset.sum_nonneg fun y _ => hnn _

/-- `L(κ)^α → ∞` as `κ ↓ 0` (paper, lines 5929–5932). -/
private theorem sum_tendsto_atTop (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsCriticalDynamics ε g W φ P)
    (hlim : ∀ v : Field, Summable (fun x => |v x|) → Tendsto (fun κ => responseForm φ P κ v) (𝓝[>] 0) (𝓝 (∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g))) :
    Tendsto (fun κ => ∑' x, responseKernel φ P κ 0 x) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨m, hm⟩ := exists_box_sum_gt hε hg (8 * M)
  have hc : (0 : ℝ) < (box (2 * m)).card := by
    rw [Pressure.card_box]
    positivity
  have h1 : (box (2 * m)).card * M < ∫ ψ, fieldPairing (indic (box (2 * m))) ψ ^ 2 ∂criticalLaw ε g := by
    refine lt_of_lt_of_le ?_ (variance_box_ge hε hg m)
    have h2 := mul_lt_mul_of_pos_left hm (by positivity : (0 : ℝ) < (box (2 * m)).card / 8)
    linarith only [h2]
  have hs := summable_indic (box (2 * m))
  obtain ⟨σ, hσ⟩ := (responseSpectrum ε hε g hg hg').2 Ω P W φ hφ _ hs
  filter_upwards [(hlim _ hs).eventually_const_lt h1, self_mem_nhdsWithin] with κ h2 hκ
  have h3 := (hσ.schur κ hκ).2
  rw [tsum_sq_indic] at h3
  exact (lt_of_mul_lt_mul_left (h2.trans_le h3) hc.le).le

end RateDependence

open RateDependence

/-- **Lemma 15.10, Dependence on the rate**, the critical dynamics (`Phi44Eps.ResponseRateDependence.partCritical.Stmt`; paper, `l.vol.rate`, line 5894). -/
theorem responseRateDependenceCritical : Phi44Eps.ResponseRateDependence.partCritical.Stmt := by
  obtain ⟨C, R₀, εstar, hstar, hstar5, H⟩ := critical_lower
  refine ⟨εstar, hstar, fun ε h0 hε g hg hg' Ω _ P _ W φ hφ => ?_⟩
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, hε.le.trans hstar5⟩
  have hγ : 0 < 3 - alphaExp ε := by
    have := hε5.2
    unfold alphaExp
    linarith
  have hlim (v : Field) (hv : Summable fun x => |v x|) : Tendsto (fun κ => responseForm φ P κ v) (𝓝[>] 0) (𝓝 (∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g)) := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [responseForm, fieldPairing]
    refine tendsto_of_bounds (C := C) (R₀ := R₀) (N := (∑' x, |v x|) ^ 2) hγ (form_facts hε5 hg hg' hφ hv hv0).2.2.2 fun r hr => ?_
    obtain ⟨D, hD, h⟩ := H ε h0 hε g hg hg' r hr
    exact ⟨D, hD, h Ω P W φ hφ v hv⟩
  obtain ⟨l1, l2, l3⟩ := length_facts hε5 hg hg' hφ
  refine ⟨fun v hv hv0 => ?_, l1, l2, l3, ?_⟩
  · obtain ⟨f1, f2, f3, -⟩ := form_facts hε5 hg hg' hφ hv hv0
    exact ⟨f1, f2, ((criticalLimitOfMoments ε hε5 g hg).2.2.2 v v hv hv).1, hlim v hv, f3⟩
  · refine ((tendsto_rpow_atTop (one_div_pos.2 (alphaExp_pos hε5))).comp (sum_tendsto_atTop hε5 hg hg' hφ hlim)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (relaxLength_eq hε5 hg hg' hφ hκ).2.symm

end Phi44Eps.Proofs
