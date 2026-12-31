module

public import Phi44Eps.Proofs.S10.Stationary.Critical
public import Phi44Eps.Proofs.S10.Stationary.Operations
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.LocalLimit.HeatLimit
import Phi44Eps.Proofs.S10.Stationary.Heat
import Phi44Eps.Proofs.S10.Stationary.Product
import Phi44Eps.Proofs.S10.Stationary.Weights
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# The limits of the operations of the flow for the critical law

Paper `paper/phi44eps.tex`, line 3542: "The data on the right sides converge by Proposition 10.1, and `K_R` converges to `K` with its density." The sums over the lattice of the weights of the jumps, the joins and
the contacts, multiplied by a function of polynomial growth, converge as `R → ∞` to the integrals with the measures of the fixed point.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedStationary

open KernelNorm

/-! ### Convergent families of sums -/

section SumConv

variable {X : Type*} {a b : ℝ → X → ℝ} {L M : ℝ}

/-- The sums of `a R` converge absolutely for large `R`, and tend to `L`. -/
@[expose] def SumConv (a : ℝ → X → ℝ) (L : ℝ) : Prop := (∀ᶠ R : ℝ in atTop, Summable (a R)) ∧ Tendsto (fun R => ∑' x, a R x) atTop (𝓝 L)

theorem SumConv.of_hasSum {S : ℝ → ℝ} (h : ∀ᶠ R in atTop, HasSum (a R) (S R)) (hS : Tendsto S atTop (𝓝 L)) : SumConv a L :=
  ⟨h.mono fun _ h => h.summable, hS.congr' (h.mono fun _ h => h.tsum_eq.symm)⟩

theorem SumConv.congr (h : SumConv a L) (he : ∀ R x, b R x = a R x) : SumConv b L := by
  rwa [show b = a from funext fun R => funext (he R)]

theorem SumConv.add (h : SumConv a L) (h' : SumConv b M) : SumConv (fun R x => a R x + b R x) (L + M) :=
  .of_hasSum (by filter_upwards [h.1, h'.1] with R h h' using h.hasSum.add h'.hasSum) (h.2.add h'.2)

theorem SumConv.sub (h : SumConv a L) (h' : SumConv b M) : SumConv (fun R x => a R x - b R x) (L - M) :=
  .of_hasSum (by filter_upwards [h.1, h'.1] with R h h' using h.hasSum.sub h'.hasSum) (h.2.sub h'.2)

theorem SumConv.mul (h : SumConv a L) {c : ℝ → ℝ} {γ : ℝ} (hc : Tendsto c atTop (𝓝 γ)) : SumConv (fun R x => c R * a R x) (γ * L) :=
  .of_hasSum (h.1.mono fun R h => h.hasSum.mul_left (c R)) (hc.mul h.2)

theorem SumConv.sum {I : Type*} (s : Finset I) {a : I → ℝ → X → ℝ} {L : I → ℝ} (h : ∀ i ∈ s, SumConv (a i) (L i)) :
    SumConv (fun R x => ∑ i ∈ s, a i R x) (∑ i ∈ s, L i) :=
  .of_hasSum (((eventually_all_finset s).2 fun i hi => (h i hi).1).mono fun _ h => hasSum_sum fun i hi => (h i hi).hasSum)
    (tendsto_finsetSum s fun i hi => (h i hi).2)

theorem SumConv.comp_equiv {Y : Type*} (h : SumConv a L) (e : Y ≃ X) : SumConv (fun R y => a R (e y)) L :=
  .of_hasSum (h.1.mono fun _ h => e.hasSum_iff.2 h.hasSum) h.2

theorem SumConv.law {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] {w : ℝ → X → ℝ} {p : ℝ → X → E} {ν : Measure E}
    (h : PolyConv atTop (fun R => law (w R) (p R)) ν) (h0 : ∀ᶠ R in atTop, ∀ x, 0 ≤ w R x) {F : E → ℝ} (hF : Continuous F) (hg : PolyGrowth F) :
    SumConv (fun R x => w R x * F (p R x)) (∫ z, F z ∂ν) := by
  obtain ⟨-, h1, h2⟩ := h F hF hg
  exact .of_hasSum (by filter_upwards [h0, h1] with R h0 h1 using integral_law h0 h1) h2

end SumConv

/-! ### The operations on measures that converge -/

theorem PolyConv.conv {μ μ' : ℝ → Measure Space} {ν ν' : Measure Space} (h : PolyConv atTop μ ν) (h' : PolyConv atTop μ' ν') :
    PolyConv atTop (fun R => (μ R).conv (μ' R)) (ν.conv ν') := by
  refine (h.prod h').map (φ := fun p : Space × Space => p.1 + p.2) (by fun_prop) (B := 2) (q := 1) fun z => ?_
  have h1 := norm_add_le z.1 z.2
  have h2 := norm_fst_le z
  have h3 := norm_snd_le z
  rw [pow_one]
  linarith

private theorem norm_pointAt_le {m : ℕ} (z : Fin m → Space) (k : ℕ) : ‖pointAt z k‖ ≤ ‖z‖ := by
  unfold pointAt
  split_ifs with h
  · exact norm_le_pi_norm z _
  · simp

private theorem continuous_pointAt {m : ℕ} (k : ℕ) : Continuous fun z : Fin m → Space => pointAt z k := by
  unfold pointAt
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

private theorem continuous_joinPoints {m m' n : ℕ} (B : Finset (Fin n)) :
    Continuous fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => joinPoints B p.1.1 p.1.2 p.2 := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => p.1.1 := continuous_fst.comp continuous_fst
  have h2 : Continuous fun p : ((Fin m → Space) × (Fin m' → Space)) × Space => p.1.2 := continuous_snd.comp continuous_fst
  unfold joinPoints
  split_ifs with hi
  · exact ((continuous_pointAt _).comp h1).sub ((continuous_pointAt _).comp h1)
  · exact continuous_snd.add (((continuous_pointAt _).comp h2).sub ((continuous_pointAt _).comp h2))

private theorem norm_joinPoints_le {m m' n : ℕ} (B : Finset (Fin n)) (p : ((Fin m → Space) × (Fin m' → Space)) × Space) : ‖joinPoints B p.1.1 p.1.2 p.2‖ ≤ 3 * (1 + ‖p‖) ^ 1 := by
  have h1 : ‖p.1.1‖ ≤ ‖p‖ := (norm_fst_le p.1).trans (norm_fst_le p)
  have h2 : ‖p.1.2‖ ≤ ‖p‖ := (norm_snd_le p.1).trans (norm_fst_le p)
  have h3 := norm_snd_le p
  have h4 := norm_nonneg p
  rw [pow_one, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  unfold joinPoints
  split_ifs with hi
  · refine (norm_sub_le _ _).trans ?_
    linarith [norm_pointAt_le p.1.1 #{j ∈ B | j < i}, norm_pointAt_le p.1.1 (m - 1)]
  · refine (norm_add_le _ _).trans ?_
    have h5 := norm_sub_le (pointAt p.1.2 #{j ∈ Bᶜ | j < i}) (pointAt p.1.2 (m' - 1))
    linarith [norm_pointAt_le p.1.2 #{j ∈ Bᶜ | j < i}, norm_pointAt_le p.1.2 (m' - 1)]

theorem PolyConv.join {m m' n : ℕ} {μ : ℝ → Measure (Fin m → Space)} {ν : Measure (Fin m → Space)} {μ' : ℝ → Measure (Fin m' → Space)} {ν' : Measure (Fin m' → Space)}
    (h : PolyConv atTop μ ν) (h' : PolyConv atTop μ' ν') (B : Finset (Fin n)) :
    PolyConv atTop (fun R => measureJoin (latticeHeatLaw R) B (μ R) (μ' R)) (measureJoin heatLaw B ν ν') :=
  ((h.prod h').prod heat_polyConv).map (continuous_joinPoints B) (norm_joinPoints_le B)

/-- The integral against a contact. -/
theorem integral_configTrace {m : ℕ} (μ : Measure (Fin (m + 2) → Space)) {F : (Fin m → Space) → ℝ} (hF : Continuous F) :
    ∫ z, F z ∂configTrace (spaceHeatKernel 1) μ = ∫ z, spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) * F (fun i => z (Fin.castAdd 2 i)) ∂μ := by
  have hk : Measurable fun z : Fin (m + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1)) := continuous_heatKernel.measurable.comp (by fun_prop)
  have hp : Measurable fun (z : Fin (m + 2) → Space) (i : Fin m) => z (Fin.castAdd 2 i) := by fun_prop
  unfold configTrace
  rw [integral_map hp.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (spaceHeatKernel_nonneg _ _), smul_eq_mul]

/-! ### The operations for the critical law -/

variable {ε lam : ℝ} {n : ℕ}

/-- The lengths at which all series converge. -/
theorem Converges.good (h : Converges ε lam) : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ 0 < R ∧ ShapeSeriesConverge ε 1 lam R := by
  filter_upwards [h.finite, eventually_ge_atTop 1] with R hχ hR
  exact ⟨hR, one_pos.trans_le hR, (runningEquations ε 1 lam R h.param (one_pos.trans_le hR) hχ).1⟩

private theorem exists_heat_error : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x : Site, |R ^ 3 * smoothingKernel R x - spaceHeatKernel 1 (scaledSite R x)| ≤ C * R ^ (-2 : ℝ) := by
  obtain ⟨c, hc, C, h⟩ := latticeHeatKernelLimit
  refine ⟨|C|, fun R hR x => ((h R hR).1 x).trans ?_⟩
  have h1 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hR) _
  have h2 : Real.exp (-(c * ‖scaledSite R x‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc _ ≤ |C| * R ^ (-2 : ℝ) * Real.exp (-(c * ‖scaledSite R x‖)) := by gcongr; exact le_abs_self C
    _ ≤ |C| * R ^ (-2 : ℝ) * 1 := by gcongr
    _ = _ := mul_one _

/-- The contact of `μ_{n+1,R}`. -/
theorem contact_sumConv (h : Converges ε lam) (hn : 1 ≤ n) {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F) (hg : PolyGrowth F) :
    SumConv (fun R (x : PinnedFamily Site (2 * n)) => contactShape R (shapeWeight ε 1 lam R) x.1 * F (unitPoints R x.1))
      (∫ z, F z ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1))) := by
  rw [integral_configTrace _ hF]
  have hΦ : Continuous fun z : Fin (2 * n + 2) → Space => F fun i => z (Fin.castAdd 2 i) := hF.comp (by fun_prop)
  have hΦg : PolyGrowth fun z : Fin (2 * n + 2) → Space => F fun i => z (Fin.castAdd 2 i) := hg.comp (B := 1) (q := 1) fun z => by
    have h1 : ‖fun i : Fin (2 * n) => z (Fin.castAdd 2 i)‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z _
    linarith
  have hk : Continuous fun z : Fin (2 * n + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd (2 * n) 0) - z (Fin.natAdd (2 * n) 1)) := continuous_heatKernel.comp (by fun_prop)
  have hkg : PolyGrowth fun z : Fin (2 * n + 2) → Space => spaceHeatKernel 1 (z (Fin.natAdd (2 * n) 0) - z (Fin.natAdd (2 * n) 1)) :=
    .of_bounded (B := 1) fun z => (abs_of_nonneg (spaceHeatKernel_nonneg _ _)).trans_le (heatKernel_le_one _)
  have hμ := h.shape (n + 1) (by omega)
  obtain ⟨-, p1, -⟩ := hμ _ hΦ hΦg
  obtain ⟨-, q1, q2⟩ := hμ _ (hk.mul hΦ) (hkg.mul hΦg)
  obtain ⟨-, -, r2⟩ := hμ _ hΦ.abs (hΦg.imp fun A h => h.imp fun p h z => (abs_abs _).trans_le (h z))
  obtain ⟨C, hC⟩ := exists_heat_error
  have hT : ∀ᶠ R : ℝ in atTop, Summable (fun x : PinnedFamily Site (2 * n) => contactShape R (shapeWeight ε 1 lam R) x.1 * F (unitPoints R x.1)) ∧
      |(∑' x : PinnedFamily Site (2 * n), contactShape R (shapeWeight ε 1 lam R) x.1 * F (unitPoints R x.1)) -
          ∫ z : Fin (2 * n + 2) → Space, spaceHeatKernel 1 (z (Fin.natAdd (2 * n) 0) - z (Fin.natAdd (2 * n) 1)) * F (fun i => z (Fin.castAdd 2 i)) ∂runningShape ε 1 lam R (n + 1)| ≤
        C * R ^ (-2 : ℝ) * ∫ z : Fin (2 * n + 2) → Space, |F fun i => z (Fin.castAdd 2 i)| ∂runningShape ε 1 lam R (n + 1) := by
    filter_upwards [h.good, p1, q1] with R hR p1 q1
    obtain ⟨T, hT, hb⟩ := running_contact h.param hR.2.1 hR.2.2.chi_lt_top hn (hC R hR.1) hF p1 q1
    exact ⟨hT.summable, by rwa [hT.tsum_eq]⟩
  refine ⟨hT.mono fun R h => h.1, ?_⟩
  have h0 := ((tendsto_rpow_neg_atTop (y := 2) two_pos).const_mul C).mul r2
  rw [mul_zero, zero_mul] at h0
  have h1 := (squeeze_zero_norm' (hT.mono fun R h => h.2) h0).add q2
  rw [zero_add] at h1
  exact h1.congr fun R => sub_add_cancel _ _

/-- The join of `μ_{r,R}` and `μ_{r',R}`. -/
theorem join_sumConv (h : Converges ε lam) {B : Finset (Fin (2 * n))} {r r' : ℕ} (hr : #B + 1 = 2 * r) (hr' : #Bᶜ + 1 = 2 * r') {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F)
    (hg : PolyGrowth F) (hinv : ∀ (z : Fin (2 * n) → Space) (c : Space), F (fun i => z i + c) = F z) :
    SumConv (fun R (x : PinnedFamily Site (2 * n)) => joinShape R B (shapeWeight ε 1 lam R) (shapeWeight ε 1 lam R) x.1 * F (unitPoints R x.1))
      (∫ z, F z ∂measureJoin heatLaw B (fixedShape ε r) (fixedShape ε r')) := by
  obtain ⟨-, h1, h2⟩ := ((h.shape r (by omega)).join (h.shape r' (by omega)) B) F hF hg
  exact .of_hasSum (by filter_upwards [h.good, h1] with R hR h1 using running_join h.param hR.2.1 hR.2.2.chi_lt_top hr hr' hF hinv h1) h2

/-- The jump of the point `i` of `μ_{n,R}` with the law `P_R * K_R`. -/
theorem jump_sumConv (h : Converges ε lam) (hn : 1 ≤ n) (i : Fin (2 * n)) {F : (Fin (2 * n) → Space) → ℝ} (hF : Continuous F) (hg : PolyGrowth F)
    (hinv : ∀ (z : Fin (2 * n) → Space) (c : Space), F (fun i => z i + c) = F z) :
    SumConv (fun R (x : PinnedFamily Site (2 * n)) => jumpShape (jumpWeight ε 1 lam R) i (shapeWeight ε 1 lam R) x.1 * F (unitPoints R x.1))
      (∫ z, ∫ v, F (z + Pi.single i v) ∂(fixedProfile ε).conv heatLaw ∂fixedShape ε n) := by
  have hc := h.profile.conv heat_polyConv
  have hμ := h.shape n hn
  have hφ : Continuous fun p : (Fin (2 * n) → Space) × Space => p.1 + Pi.single i p.2 := continuous_fst.add ((continuous_single i).comp continuous_snd)
  obtain ⟨h0, h1, h2⟩ := (hμ.prod hc) (fun p => F (p.1 + Pi.single i p.2)) (hF.comp hφ) (hg.comp (B := 2) (q := 1) fun p => by
    refine (norm_add_le _ _).trans ?_
    rw [Pi.norm_single, pow_one]
    linarith [norm_fst_le p, norm_snd_le p])
  have := hc.finite_limit
  have := hμ.finite_limit
  rw [integral_prod _ h0] at h2
  exact .of_hasSum (by filter_upwards [h.good, h1] with R hR h1 using running_jump h.param hR.2.1 hR.2.2 hn i hF hinv h1) h2

end Phi44Eps.Proofs.FixedStationary
