module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Local
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# YMFlow.Lib.Misc.Misc01

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Analytic.Holo`
- `YMFlow.M1.Proofs.Backstep.Decay`
- `YMFlow.M1.Proofs.Bmoments.Event`
- `YMFlow.M1.Proofs.Bmoments.Meas`
- `YMFlow.M1.Proofs.Byparts.Geom`
- `YMFlow.M1.Proofs.Byparts.Grad`
- `YMFlow.M1.Proofs.Chessboard.Maximum`
- `YMFlow.M1.Proofs.Chessboard.Pairing`
- `YMFlow.M1.Proofs.Chessboard.PullComp`
- `YMFlow.M1.Proofs.CondExp.Field`
- `YMFlow.M1.Proofs.CondLaw.Basic`
- `YMFlow.M1.Proofs.Covariance.Decay`
- `YMFlow.M1.Proofs.CubeGauge.Geo`
- `YMFlow.M1.Proofs.Cubes.Coord`
- `YMFlow.M1.Proofs.Cycles`
- `YMFlow.M1.Proofs.Data.Count`
- `YMFlow.M1.Proofs.F2_1`
- `YMFlow.M1.Proofs.F2_2.Fubini`
- `YMFlow.M1.Proofs.F2_2.Limit`
- `YMFlow.M1.Proofs.F2_2.Taylor`
- `YMFlow.M1.Proofs.F2_3.Gauss`
- `YMFlow.M1.Proofs.F2_3.L2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem diffAt_prod {ι : Type} (u : Finset ι) {g : ι → (Dir → ℂ) → ℂ} {x : Dir → ℂ}
    (hg : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) : DifferentiableAt ℂ (fun k => ∏ i ∈ u, g i k) x := by
  classical
  exact (HasFDerivAt.finsetProd fun i hi => (hg i hi).hasFDerivAt).differentiableAt

theorem differentiable_coord (α : Dir) : Differentiable ℂ (fun k : Dir → ℂ => k α) :=
  differentiable_apply α

theorem differentiable_Dz (b m : ℕ) (z : Pt ℤ) : Differentiable ℂ (Dz b m z) := by
  unfold Dz
  refine Differentiable.fun_sum fun i _ => ?_
  have := differentiable_coord i
  fun_prop

theorem differentiable_Pm (b m : ℕ) : Differentiable ℂ (Pm b m) := by
  unfold Pm
  exact (differentiable_const _).mul (differentiable_Dz b m 0)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- `S(c) = Σ_v e^{-c|v|}` over `v ∈ ℤ⁴`. -/
def Sp (c : ℝ) : ℝ := ∑' v : Pt ℤ, Real.exp (-(c * (pdist v 0 : ℝ)))

theorem Sp_nonneg (c : ℝ) : 0 ≤ Sp c := tsum_nonneg fun _ => (Real.exp_pos _).le

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal

theorem supNormE_le {N : ℕ} {B : Field ℤ (Lie N)} {a : ℝ} (h : ∀ e, ‖B e‖ ≤ a) :
    supNormE B ≤ ENNReal.ofReal a :=
  iSup_le fun e => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h e)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {R : Type} [CommRing R] {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G]

theorem absSU_nonneg' {N : ℕ} (V : SU N) : 0 ≤ absSU V := Real.sqrt_nonneg _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem continuous_absSU : Continuous (absSU : SU N → ℝ) := by
  unfold absSU rho
  have h1 : Continuous fun V : SU N => ((V : Matrix (Fin N) (Fin N) ℂ).trace) :=
    continuous_subtype_val.matrix_trace
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp h1).div_const _)))

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

theorem normalized_nonpos {S : Type} [Fintype S] [Nonempty S] {m : ℕ}
    (b : S → ℕ → ℝ)
    (hzero : ∀ s, b s 0 = 0)
    (hfull : ∀ s, b s (2 * m) = 0)
    (hsplit : ∀ s j k, j ≤ m → k ≤ m →
      ∃ u v, 2 * b s (j + k) ≤ b u (2 * j) + b v (2 * k))
    (s : S) (n : ℕ) (hn : n ≤ 2 * m) : b s n ≤ 0 := by
  classical
  let f : S × Fin (2 * m + 1) → ℝ := fun p => b p.1 p.2
  obtain ⟨⟨t, r⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have bound (u : S) (k : ℕ) (hk : k ≤ 2 * m) : b u k ≤ b t r :=
    hmax (u, ⟨k, by omega⟩) (Finset.mem_univ _)
  apply (bound s n hn).trans
  by_cases hr : (r : ℕ) ≤ m
  · obtain ⟨u, v, h⟩ := hsplit t r 0 hr (Nat.zero_le _)
    have hu := bound u (2 * (r : ℕ)) (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, hzero] at h
    linarith
  · have hr' := r.isLt
    obtain ⟨u, v, h⟩ := hsplit t m ((r : ℕ) - m) (le_refl _) (by omega)
    have he : m + ((r : ℕ) - m) = (r : ℕ) := by omega
    rw [he, hfull, zero_add] at h
    have hv := bound v (2 * ((r : ℕ) - m)) (by omega)
    linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- The pairing `E[f(U) g(U^R)]` of two observables. -/
noncomputable def pair (R : Ω → Ω) (f g : Ω → ℝ) : ℝ := ∫ ω, f ω * g (R ω) ∂ν

theorem integrable_pair {R : Ω → Ω} (hR : Measurable R) {f g : Ω → ℝ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    Integrable (fun ω => f ω * g (R ω)) ν := by
  obtain ⟨hfm, Mf, hMf⟩ := hf
  obtain ⟨hgm, Mg, hMg⟩ := hg
  refine Integrable.of_bound (hfm.mul (hgm.comp hR)).aestronglyMeasurable (Mf * Mg)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hMf ω) (hMg (R ω)) (abs_nonneg _) ((abs_nonneg _).trans (hMf ω))

omit [IsProbabilityMeasure ν] in
theorem pair_comm {R : Ω → Ω} (hR : Measurable R) (hmap : ν.map R = ν)
    (hRR : ∀ ω, R (R ω) = ω) {f g : Ω → ℝ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    pair ν R f g = pair ν R g f := by
  unfold pair
  have hm : Measurable (fun ω => g ω * f (R ω)) := hg.1.mul (hf.1.comp hR)
  have h := integral_map (μ := ν) (φ := R) hR.aemeasurable (f := fun ω => g ω * f (R ω))
    (by rw [hmap]; exact hm.aestronglyMeasurable)
  rw [hmap] at h
  rw [h]
  simp only [hRR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [mul_comm]

/-- Cauchy–Schwarz for the pairing, from positivity on a linear class `Adm`. -/
theorem pair_cs {R : Ω → Ω} (hR : Measurable R) (hmap : ν.map R = ν)
    (hRR : ∀ ω, R (R ω) = ω) (Adm : (Ω → ℝ) → Prop)
    (hlin : ∀ f g (c : ℝ), Adm f → Adm g → Adm (fun ω => f ω + c * g ω))
    (hbdd : ∀ f, Adm f → IsBoundedBorel f) (hpos : ∀ f, Adm f → 0 ≤ pair ν R f f)
    {f g : Ω → ℝ} (hf : Adm f) (hg : Adm g) :
    pair ν R f g ^ 2 ≤ pair ν R f f * pair ν R g g := by
  have hcomm := pair_comm ν hR hmap hRR (hbdd f hf) (hbdd g hg)
  have key : ∀ t : ℝ, 0 ≤ pair ν R g g * (t * t) + (2 * pair ν R f g) * t + pair ν R f f := by
    intro t
    have h0 := hpos _ (hlin f g t hf hg)
    have e : pair ν R (fun ω => f ω + t * g ω) (fun ω => f ω + t * g ω) =
        pair ν R f f + t * pair ν R f g + t * pair ν R g f + t * t * pair ν R g g := by
      unfold pair
      have i1 := integrable_pair ν hR (hbdd f hf) (hbdd f hf)
      have i2 := integrable_pair ν hR (hbdd f hf) (hbdd g hg)
      have i3 := integrable_pair ν hR (hbdd g hg) (hbdd f hf)
      have i4 := integrable_pair ν hR (hbdd g hg) (hbdd g hg)
      have : ∀ ω, (f ω + t * g ω) * (f (R ω) + t * g (R ω)) =
          f ω * f (R ω) + t * (f ω * g (R ω)) + t * (g ω * f (R ω)) +
            t * t * (g ω * g (R ω)) := fun ω => by ring
      simp_rw [this]
      have j1 : Integrable (fun ω => f ω * f (R ω) + t * (f ω * g (R ω))) ν :=
        i1.add (i2.const_mul t)
      have j2 : Integrable (fun ω => f ω * f (R ω) + t * (f ω * g (R ω)) +
          t * (g ω * f (R ω))) ν := j1.add (i3.const_mul t)
      rw [integral_add j2 (i4.const_mul (t * t)), integral_add j1 (i3.const_mul t),
        integral_add i1 (i2.const_mul t), integral_const_mul, integral_const_mul,
        integral_const_mul]
    rw [e, ← hcomm] at h0
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {R : Type} [CommRing R]

/-- The composite of two coordinatewise symmetries: first `Θ`, then `Φ`. -/
def comp1 (Θ Φ : Sym R) : Sym R :=
  ⟨1, fun j => xor (Θ.flip j) (Φ.flip j), fun j => Φ.sgn j * Θ.shift j + Φ.shift j⟩

theorem applyLink_mk {Θ : Sym R} (hΘ : Θ.perm = 1) (z : Pt R) (j : Dir) :
    Θ.applyLink (z, j) =
      if Θ.flip j then ((Θ.apply z - YMFlow.unit j, j), false) else ((Θ.apply z, j), true) := by
  simp [Sym.applyLink, hΘ]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
variable {N : ℕ}

/-- The holonomy of a gauge transform is conjugated by the gauge transformation at the base point. -/
theorem hol_gaugeAct {R : Type} [CommRing R] (g : Gauge R N) (U : Field R (SU N)) (p : Plaq R) :
    YMFlow.hol (gaugeAct g U) p = g p.1 * YMFlow.hol U p * (g p.1)⁻¹ := by
  simp only [YMFlow.hol, gaugeAct, Link.tgt]
  have e1 : p.1 + YMFlow.unit p.2.1.1 + YMFlow.unit p.2.1.2 = p.1 + YMFlow.unit p.2.1.2 + YMFlow.unit p.2.1.1 := by
    rw [add_assoc, add_assoc, add_comm (YMFlow.unit p.2.1.1)]
  rw [e1]
  group

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem measurable_rho : Measurable (rho : SU N → ℝ) := (continuous_rho N).measurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- `S a = Σ_e e^{-a|e|}`. -/
noncomputable def S (a : ℝ) : ℝ := ∑' e : Link ℤ, Real.exp (-(a * (pdist e.1 0 : ℝ)))

theorem S_nonneg (a : ℝ) : 0 ≤ S a := tsum_nonneg fun _ => (Real.exp_pos _).le

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Kern

open YMFlow

theorem transpose_transpose (A : Kern) : A.transpose.transpose = A := rfl

theorem idK_transpose : Kern.idK.transpose = Kern.idK := by
  funext e f
  simp only [Kern.transpose, Kern.idK]
  by_cases h : e = f
  · simp [h]
  · simp [h, Ne.symm h]

end YMFlow.Lib.Misc.Kern

namespace YMFlow.Lib.Misc

open YMFlow
open YMFlow.CubeGauge (InCornerCube)
variable {L : ℕ+}

theorem cabs_def (a : Torus L) : CoordAbs.cabs a = (ZMod.valMinAbs a).natAbs := rfl

theorem cabs_one_le : CoordAbs.cabs (1 : Torus L) ≤ 1 := by
  rw [cabs_def, ZMod.valMinAbs_natAbs_eq_min]
  exact (min_le_left _ _).trans (by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {L : ℕ+}

/-- A point lies in at most one cube. -/
theorem cube_unique {R : ℕ} {k k' : CubeIdx (L : ℕ) R} {x : Pt (Torus L)}
    (h : InCubeK R k x) (h' : InCubeK R k' x) : k = k' := by
  funext γ
  apply Fin.ext
  have e1 : (x γ).val / R = (k γ : ℕ) :=
    Nat.div_eq_of_lt_le (h γ).1 (by rw [Nat.succ_mul]; exact (h γ).2)
  have e2 : (x γ).val / R = (k' γ : ℕ) :=
    Nat.div_eq_of_lt_le (h' γ).1 (by rw [Nat.succ_mul]; exact (h' γ).2)
  rw [← e1, ← e2]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {M : Type} [AddCommGroup M]

theorem unit_ne_zero (i : Dir) : (YMFlow.unit i : Pt ℤ) ≠ 0 := fun h => by
  have := congrFun h i; simp [YMFlow.unit] at this

theorem unit_apply (k m : Dir) : (YMFlow.unit k : Pt ℤ) m = if m = k then 1 else 0 := by
  simp [YMFlow.unit, Pi.single_apply]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem cabs_torus_le (L : ℕ+) (n : ℤ) : CoordAbs.cabs (n : Torus L) ≤ n.natAbs := by
  show (ZMod.valMinAbs (n : ZMod (L : ℕ))).natAbs ≤ n.natAbs
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  exact ZMod.natAbs_min_of_le_div_two (L : ℕ) _ n (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex

theorem continuous_wave (x : Pt ℤ) : Continuous (fun k => ewave k x) := continuous_ewave x

theorem norm_wave (k : Dir → ℝ) (x : Pt ℤ) : ‖ewave k x‖ = 1 := norm_ewave k x

theorem kbox_eq : kbox = Set.pi Set.univ (fun _ : Dir => Set.Icc (-Real.pi) Real.pi) := by
  ext k
  simp [kbox, Set.mem_Icc, Pi.le_def]

theorem integral_fm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Dir → ℝ) → E) :
    ∫ k, f k ∂fourierMeasure = ((2 * Real.pi) ^ 4)⁻¹ • ∫ k in kbox, f k := by
  unfold fourierMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

theorem fm_univ : fourierMeasure Set.univ = 1 := by
  unfold fourierMeasure
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, kbox,
    Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring, inv_mul_cancel₀ (by positivity)]
  simp

local instance  instIsProbabilityMeasureForallDirRealFourierMeasure : IsProbabilityMeasure fourierMeasure := ⟨fm_univ⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Complex
attribute [local instance] YMFlow.Lib.Misc.instIsProbabilityMeasureForallDirRealFourierMeasure

theorem memLp_chi (x : Pt ℤ) : MemLp (fun k => star (ewave k x)) 2 fourierMeasure :=
  MemLp.of_bound (C := 1) ((continuous_wave x).star.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k => by simp [norm_wave])

/-- The plane wave `k ↦ e^{-ik·x}` as an element of `L²`. -/
def chi (x : Pt ℤ) : FourierL2 := (memLp_chi x).toLp _

theorem coeFn_chi (x : Pt ℤ) : (chi x : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure] fun k => star (ewave k x) :=
  MemLp.coeFn_toLp _

theorem inner_chi (x : Pt ℤ) (p : FourierL2) :
    inner ℂ (chi x) p = ∫ k, ewave k x * p k ∂fourierMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_chi x] with k hk
  rw [hk]
  simp [mul_comm]

theorem integrable_mul_L2 {F : (Dir → ℝ) → ℂ} (hF : AEStronglyMeasurable F fourierMeasure) {c : ℝ}
    (hc : ∀ k, ‖F k‖ ≤ c) (g : FourierL2) : Integrable (fun k => F k * g k) fourierMeasure :=
  (((Lp.memLp g).integrable (by norm_num))).bdd_mul hF (Filter.Eventually.of_forall hc)

theorem ae_kbox : ∀ᵐ k ∂fourierMeasure, k ∈ kbox :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem fm_frontier : fourierMeasure (frontier kbox) = 0 := by
  unfold fourierMeasure
  rw [Measure.smul_apply]
  have : volume (frontier kbox) = 0 := Convex.addHaar_frontier volume (convex_Icc _ _)
  have h2 : (volume.restrict kbox) (frontier kbox) = 0 :=
    nonpos_iff_eq_zero.1 (le_trans (Measure.restrict_le_self _) this.le)
  rw [h2]; simp

theorem ae_interior_kbox : ∀ᵐ k ∂fourierMeasure, k ∈ interior kbox := by
  have h0 : ∀ᵐ k ∂fourierMeasure, k ∉ frontier kbox := by
    rw [ae_iff]; simpa using fm_frontier
  filter_upwards [ae_kbox, h0] with k h1 h2
  have : k ∈ kbox \ frontier kbox := ⟨h1, h2⟩
  rwa [self_sdiff_frontier] at this

theorem coeFn_sum_chi (c : Pt ℤ → ℂ) (s : Finset (Pt ℤ)) :
    ((∑ x ∈ s, c x • chi x : FourierL2) : (Dir → ℝ) → ℂ) =ᵐ[fourierMeasure]
      fun k => ∑ x ∈ s, c x * star (ewave k x) := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have : ∀ᵐ k ∂fourierMeasure, ∀ x ∈ s, (c x • chi x : FourierL2) k = c x * star (ewave k x) := by
    rw [Filter.eventually_all_finset]
    intro x _
    filter_upwards [Lp.coeFn_smul (c x) (chi x), coeFn_chi x] with k h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [this] with k hk
  exact Finset.sum_congr rfl hk

theorem single_sum (a : FourierSeq) (s : Finset (Pt ℤ)) (ha : ∀ x ∉ s, a x = 0) :
    ∑ x ∈ s, lp.single 2 x (a x) = a := by
  classical
  ext y
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hy : y ∈ s
  · simp [hy]
  · simp [hy, ha y hy]

theorem integral_wave_symbol (p : FourierL2) (c : Pt ℤ → ℂ) (hc : Summable fun z => ‖c z‖)
    (x : Pt ℤ) : ∫ k, ewave k x * ((∑' z, c z * ewave k z) * p k) ∂fourierMeasure =
      ∑' z, c z * ∫ k, ewave k (x + z) * p k ∂fourierMeasure := by
  have hint : ∀ z, Integrable (fun k => c z * (ewave k (x + z) * p k)) fourierMeasure := fun z =>
    (integrable_mul_L2 (continuous_wave (x + z)).aestronglyMeasurable
      (fun k => (norm_wave k _).le) p).const_mul (c z)
  have hp : Integrable (fun k => ‖p k‖) fourierMeasure :=
    ((Lp.memLp p).integrable (by norm_num)).norm
  have hnorm : ∀ z, ∫ k, ‖c z * (ewave k (x + z) * p k)‖ ∂fourierMeasure =
      ‖c z‖ * ∫ k, ‖p k‖ ∂fourierMeasure := by
    intro z
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp [norm_wave]
  have hsum := integral_tsum_of_summable_integral_norm hint (by
    simp_rw [hnorm]; exact hc.mul_right _)
  simp_rw [integral_const_mul] at hsum
  rw [hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  show ewave k x * ((∑' z, c z * ewave k z) * p k) = ∑' z, c z * (ewave k (x + z) * p k)
  rw [← tsum_mul_right, ← tsum_mul_left]
  exact tsum_congr fun z => by rw [ewave_add]; ring

theorem norm_sq_L2 (f : FourierL2) : ‖f‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 ∂fourierMeasure := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h2 : (∫ a, ((‖f a‖ ^ 2 : ℝ) : ℂ) ∂fourierMeasure) =
      ((∫ a, ‖f a‖ ^ 2 ∂fourierMeasure : ℝ) : ℂ) := integral_ofReal
  push_cast at h2
  have h3 := h.trans h2
  exact Complex.ofReal_injective (by simpa using h3)

theorem hvec_eq (k : Dir → ℝ) (i : Dir) : hvec k i = ewave k (YMFlow.unit i) - 1 := by
  unfold hvec ewave kdot
  simp [YMFlow.unit, Pi.single_apply, mul_comm]

theorem normSq_hvec_F2_1 (k : Dir → ℝ) (i : Dir) :
    Complex.normSq (hvec k i) = 4 * Real.sin (k i / 2) ^ 2 := by
  have h : Complex.exp (Complex.I * (k i : ℂ)) =
      (Real.cos (k i) : ℂ) + (Real.sin (k i) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Real.sin (k i / 2) ^ 2 = 1 / 2 - Real.cos (k i) / 2 := by
    rw [Real.sin_sq, Real.cos_sq (k i / 2)]; ring_nf
  simp only [hvec, h, Complex.normSq_apply]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq (k i)]

theorem hsq_eq (k : Dir → ℝ) : hsq k = ∑ i, 4 * Real.sin (k i / 2) ^ 2 :=
  Finset.sum_congr rfl fun i _ => YMFlow.Lib.Misc.normSq_hvec_F2_1 k i

theorem sin_sq_lower {t : ℝ} (ht : |t| ≤ Real.pi) : t ^ 2 / Real.pi ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
  have h := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith [Real.pi_pos])
  have hs : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
    have e : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
      obtain ⟨hl, hu⟩ := _root_.abs_le.1 ht
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))]
      · rw [abs_of_nonpos h0, show -t / 2 = -(t / 2) by ring, Real.sin_neg, abs_of_nonpos
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))]
    rw [← e]
    calc |t| / Real.pi = 2 / Real.pi * (|t| / 2) := by field_simp
      _ ≤ _ := h
  calc t ^ 2 / Real.pi ^ 2 = (|t| / Real.pi) ^ 2 := by rw [div_pow, sq_abs]
    _ ≤ |Real.sin (t / 2)| ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    _ = _ := sq_abs _

theorem hsq_pos {k : Dir → ℝ} (hk : k ∈ kbox) (h0 : k ≠ 0) : 0 < hsq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  rw [kbox_eq] at hk
  have := sin_sq_lower (_root_.abs_le.2 ⟨(hk i trivial).1, (hk i trivial).2⟩)
  rw [hsq_eq]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => 4 * Real.sin (k i / 2) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  have : 0 < k i ^ 2 / Real.pi ^ 2 := by
    have : k i ≠ 0 := hi
    positivity
  linarith

theorem hsq_lower {k : Dir → ℝ} (hk : k ∈ kbox) : 4 / Real.pi ^ 2 * ‖k‖ ^ 2 ≤ hsq k := by
  rw [kbox_eq] at hk
  have h1 : ‖k‖ ≤ Real.sqrt (∑ i, k i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => k i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  have h2 : ‖k‖ ^ 2 ≤ ∑ i, k i ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (by positivity))
  rw [hsq_eq]
  calc 4 / Real.pi ^ 2 * ‖k‖ ^ 2 ≤ 4 / Real.pi ^ 2 * ∑ i, k i ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ∑ i, 4 * (k i ^ 2 / Real.pi ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := sin_sq_lower (_root_.abs_le.2 ⟨(hk i trivial).1, (hk i trivial).2⟩)
        linarith

theorem continuous_hsq : Continuous hsq := by
  unfold hsq hvec; fun_prop

theorem integrableOn_hsq_inv : IntegrableOn (fun k => (hsq k)⁻¹) kbox := by
  have hfin : Module.finrank ℝ (Dir → ℝ) = 4 := by simp
  have hmeas : AEStronglyMeasurable (kbox.indicator fun k => (hsq k)⁻¹) volume :=
    (continuous_hsq.measurable.inv.indicator measurableSet_Icc).aestronglyMeasurable
  have hdecay : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Dir → ℝ) (Real.pi + 1)),
      ‖kbox.indicator (fun k => (hsq k)⁻¹) x‖ ≤ (Real.pi ^ 2 / 4) * ‖x‖ ^ (-(2 : ℝ)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ kbox
    · have hnn : 0 ≤ hsq x := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      rw [Set.indicator_of_mem hx, Real.rpow_neg (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hnn)]
      rcases (norm_nonneg x).eq_or_lt with h0 | h0
      · rw [← h0]
        have : x = 0 := norm_eq_zero.1 h0.symm
        simp [this, hsq_eq]
      · have h1 := hsq_lower hx
        calc (hsq x)⁻¹ ≤ (4 / Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
          _ = _ := by field_simp
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  have h := integrableOn_ball_of_norm_le_rpow (μ := volume) (E := Dir → ℝ) (by simp [hfin]) (α := 2)
    (by simp [hfin]; norm_num) hdecay hmeas
  have hsub : kbox ⊆ Metric.ball (0 : Dir → ℝ) (Real.pi + 1) := fun k hk => by
    rw [kbox_eq] at hk
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun i => ?_) (by linarith)
    exact _root_.abs_le.2 (hk i trivial)
  exact (h.mono_set hsub).congr_fun (fun k hk => Set.indicator_of_mem hk _) measurableSet_Icc

theorem hs_single (b : Link ℤ) (F : Link ℤ → ℝ) :
    HasSum (fun g => (if b = g then (1 : ℝ) else 0) * F g) (F b) := by
  simpa using hasSum_single b (f := fun g => (if b = g then (1 : ℝ) else 0) * F g)
    (fun g hg => by simp [Ne.symm hg])

theorem comp_left (G : Kern) (e f : Link ℤ) : laplacianKern.comp G e f =
    8 * G e f - ∑ i : Dir, (G (e.1 + YMFlow.unit i, e.2) f + G (e.1 - YMFlow.unit i, e.2) f) := by
  have h := ((hs_single e (G · f)).mul_left 8).sub (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    (hs_single (e.1 + YMFlow.unit i, e.2) (G · f)).add (hs_single (e.1 - YMFlow.unit i, e.2) (G · f)))
  show ∑' g, laplacianKern e g * G g f = _
  refine HasSum.tsum_eq (h.congr_fun fun g => ?_)
  simp only [laplacianKern, sub_mul, Finset.sum_mul, add_mul]
  congr 1
  split_ifs <;> simp

theorem lap_right (g f : Link ℤ) : laplacianKern g f = (if g = f then 8 else 0) -
    ∑ i : Dir, ((if g = (f.1 - YMFlow.unit i, f.2) then 1 else 0) + (if g = (f.1 + YMFlow.unit i, f.2) then 1 else 0)) := by
  simp only [laplacianKern, Prod.ext_iff, eq_sub_iff_add_eq, sub_eq_iff_eq_add]

theorem comp_right (G : Kern) (e f : Link ℤ) : G.comp laplacianKern e f =
    8 * G e f - ∑ i : Dir, (G e (f.1 - YMFlow.unit i, f.2) + G e (f.1 + YMFlow.unit i, f.2)) := by
  have h := ((hs_single f (G e)).mul_left 8).sub (hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    (hs_single (f.1 - YMFlow.unit i, f.2) (G e)).add (hs_single (f.1 + YMFlow.unit i, f.2) (G e)))
  show ∑' g, G e g * laplacianKern g f = _
  refine HasSum.tsum_eq (h.congr_fun fun g => ?_)
  simp only [lap_right, mul_sub, Finset.mul_sum, mul_add]
  congr 1
  · rcases eq_or_ne f g with rfl | hne
    · simp [mul_comm]
    · simp [hne, Ne.symm hne]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq_comm (a := g)]; ring

def Gw (x y : Pt ℤ) : ℝ :=
  ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k x * star (ewave k y) * ((hsq k : ℂ)⁻¹)).re

theorem G0_apply (e f : Link ℤ) : G0kern e f = if e.2 = f.2 then Gw e.1 f.1 else 0 := by
  unfold G0kern covKernel Gw
  by_cases h : e.2 = f.2 <;> simp [h]

theorem Gw_symm (x y : Pt ℤ) : Gw y x = Gw x y := by
  unfold Gw; congr 1
  have : (∫ k in kbox, ewave k x * star (ewave k y) * ((hsq k : ℂ)⁻¹)) =
      star (∫ k in kbox, ewave k y * star (ewave k x) * ((hsq k : ℂ)⁻¹)) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]; ring
  rw [this]; exact Complex.conj_re _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Set

theorem integral_cube_split {n : ℕ} (j : Fin (n + 1)) (G : (Fin (n + 1) → ℝ) → ℂ)
    (hG : IntegrableOn G (Set.Icc (fun _ : Fin (n + 1) => -Real.pi) fun _ => Real.pi)) :
    ∫ k in Set.Icc (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi), G k =
      ∫ k' in Set.Icc (fun _ : Fin n => -Real.pi) (fun _ => Real.pi),
        ∫ x in Set.Icc (-Real.pi) Real.pi, G (Fin.insertNth j x k') := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j with he
  have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) j
  set I : Set ℝ := Set.Icc (-Real.pi) Real.pi with hI
  set Bx : Set (Fin n → ℝ) := Set.Icc (fun _ : Fin n => -Real.pi) (fun _ => Real.pi) with hBx
  have hpre : Set.Icc (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi) = e ⁻¹' (I ×ˢ Bx) := by
    ext k
    simp only [mem_Icc, mem_preimage, mem_prod, he, MeasurableEquiv.piFinSuccAbove_apply, hI, hBx,
      Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1 j, h2 j⟩, fun m => h1 _, fun m => h2 _⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
        · exact h1
        · exact h3 m
      · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
        · exact h2
        · exact h4 m
  set F : ℝ × (Fin n → ℝ) → ℂ := fun p => G (Fin.insertNth j p.1 p.2) with hF
  have hFe : ∀ k, F (e k) = G k := by
    intro k
    simp [hF, he]
  have hFG : F ∘ e = G := funext hFe
  have hint : IntegrableOn F (I ×ˢ Bx)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding, ← hpre, hFG]; exact hG
  have hint' : Integrable F ((volume.restrict I).prod (volume.restrict Bx)) := by
    rw [Measure.prod_restrict]; exact hint
  calc ∫ k in Set.Icc (fun _ : Fin (n + 1) => -Real.pi) (fun _ => Real.pi), G k
      = ∫ k in e ⁻¹' (I ×ˢ Bx), F (e k) := by rw [hpre]; simp_rw [hFe]
    _ = ∫ p in I ×ˢ Bx, F p ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding F _
    _ = ∫ k' in Bx, ∫ x in I, G (Fin.insertNth j x k') := by
        rw [← Measure.prod_restrict, integral_prod_symm F hint']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

theorem limitProof : Facts.Holo.LimitStmt := by
  intro d U fs g hU hfs hlim
  refine ⟨hlim.continuousOn (Filter.Eventually.of_forall fun n => (hfs n).1).frequently, ?_⟩
  intro z hz i
  let e : ℂ → Fin d → ℂ := fun t => Function.update z i t
  have he : Continuous e := continuous_const.update i continuous_id
  let V := e ⁻¹' U
  have hV : IsOpen V := hU.preimage he
  have hzV : z i ∈ V := by simpa [V, e] using hz
  have hlimV := hlim.comp e (fun _ h => h : Set.MapsTo e V U) he.continuousOn
  have hd : ∀ n, DifferentiableOn ℂ (fs n ∘ e) V := by
    intro n t ht
    have hh := (hfs n).2 (e t) ht i
    have hh' : DifferentiableAt ℂ (fs n ∘ e) t := by
      simpa [e, Function.comp_def, Function.update_idem] using hh
    exact hh'.differentiableWithinAt
  exact (hlimV.differentiableOn (Filter.Eventually.of_forall hd) hV).differentiableAt
    (hV.mem_nhds hzV)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Metric

/-- Second derivative bound from Cauchy's estimate on a smaller disc. -/
theorem deriv2_bound {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : ∀ t, ‖t - c‖ ≤ r → DifferentiableAt ℂ g t) (hB : ∀ t, ‖t - c‖ ≤ r → ‖g t‖ ≤ B)
    {ζ : ℂ} (hζ : ‖ζ - c‖ ≤ r / 2) :
    ‖deriv (deriv g) ζ‖ ≤ 2 * B / (r / 2) ^ 2 := by
  have hR : 0 < r / 2 := by positivity
  have hsub : closedBall ζ (r / 2) ⊆ closedBall c r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht ⊢
    calc ‖t - c‖ = ‖(t - ζ) + (ζ - c)‖ := by ring_nf
      _ ≤ ‖t - ζ‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ r := by linarith
  have hdon : DifferentiableOn ℂ g (closedBall ζ (r / 2)) := fun t ht =>
    (hd t (by simpa [dist_eq_norm] using hsub ht)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ g (ball ζ (r / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact hdon
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hcl
    (C := B) (fun t ht => hB t (by simpa [dist_eq_norm] using hsub (sphere_subset_closedBall ht)))
  rw [iteratedDeriv_succ, iteratedDeriv_one] at this
  simpa [Nat.factorial] using this

/-- Taylor bound of order two for a function holomorphic on the closed disc `|t - c| ≤ r`. -/
theorem taylor2_bound {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : ∀ t, ‖t - c‖ ≤ r → DifferentiableAt ℂ g t) (hB : ∀ t, ‖t - c‖ ≤ r → ‖g t‖ ≤ B)
    {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖g (c + h) - g c - deriv g c * h‖ ≤ (2 * B / (r / 2) ^ 2) * ‖h‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (by simp [hr.le]))
  set C : ℝ := 2 * B / (r / 2) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hopen : IsOpen (ball c r) := isOpen_ball
  have han : AnalyticOnNhd ℂ g (ball c r) := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro t ht
    exact (hd t (by simpa [dist_eq_norm] using le_of_lt (mem_ball.1 ht))).differentiableWithinAt
  have han' : AnalyticOnNhd ℂ (deriv g) (ball c r) := han.deriv
  have hr2 : ∀ ζ, ‖ζ - c‖ ≤ r / 2 → DifferentiableAt ℂ (deriv g) ζ := by
    intro ζ hζ
    have : ζ ∈ ball c r := by
      rw [mem_ball, dist_eq_norm]; linarith
    exact (han' ζ this).differentiableAt
  have hlip : ∀ ζ, ‖ζ - c‖ ≤ r / 2 → ‖deriv g ζ - deriv g c‖ ≤ C * ‖ζ - c‖ := by
    intro ζ hζ
    have := (convex_closedBall c (r / 2)).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (C := C) (fun x hx => hr2 x (by simpa [dist_eq_norm] using hx))
      (fun x hx => deriv2_bound hr hd hB (by simpa [dist_eq_norm] using hx))
      (x := c) (y := ζ) (by simp; positivity) (by simpa [dist_eq_norm] using hζ)
    exact this
  -- the remainder `φ s = g (c + s) - deriv g c * s`
  set S : Set ℂ := closedBall 0 ‖h‖ with hS
  have hSsub : ∀ s ∈ S, ‖s‖ ≤ ‖h‖ := fun s hs => mem_closedBall_zero_iff.1 hs
  have hφ : ∀ s ∈ S, HasDerivWithinAt (fun s => g (c + s) - deriv g c * s)
      (deriv g (c + s) - deriv g c) S s := by
    intro s hs
    have hs' : ‖s‖ ≤ r / 2 := (hSsub s hs).trans hh
    have h1 : DifferentiableAt ℂ g (c + s) := hd _ (by
      have : ‖c + s - c‖ = ‖s‖ := by simp
      rw [this]; linarith)
    have h2 : HasDerivAt (fun s => g (c + s)) (deriv g (c + s)) s :=
      HasDerivAt.comp_const_add c s h1.hasDerivAt
    have h3 : HasDerivAt (fun s => g (c + s) - deriv g c * s) (deriv g (c + s) - deriv g c) s :=
      (h2.sub ((hasDerivAt_id' s).const_mul (deriv g c))).congr_deriv (by ring)
    exact h3.hasDerivWithinAt
  have hbound : ∀ s ∈ S, ‖deriv g (c + s) - deriv g c‖ ≤ C * ‖h‖ := by
    intro s hs
    have hs' : ‖s‖ ≤ r / 2 := (hSsub s hs).trans hh
    have e : c + s - c = s := by ring
    have := hlip (c + s) (by rw [e]; exact hs')
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hSsub s hs) hC0)
  have hmvt := (convex_closedBall (0 : ℂ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound
    (x := 0) (y := h) (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  simp only [add_zero, mul_zero, sub_zero] at hmvt
  calc ‖g (c + h) - g c - deriv g c * h‖ = ‖g (c + h) - deriv g c * h - g c‖ := by ring_nf
    _ ≤ C * ‖h‖ * ‖h‖ := hmvt
    _ = C * ‖h‖ ^ 2 := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_eq_F2_3 (Γ : Matrix ι ι ℝ) (t : EuclideanSpace ℝ ι) :
    t ⬝ᵥ Γ *ᵥ t = ∑ i, ∑ j, t i * Γ i j * t j := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem map_inner (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (t : EuclideanSpace ℝ ι) :
    (multivariateGaussian m Γ).map (fun x => inner ℝ t x) =
      gaussianReal (inner ℝ t m) (∑ i, ∑ j, t i * Γ i j * t j).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian m Γ) (innerSL ℝ t)
  have e1 : (multivariateGaussian m Γ)[innerSL ℝ t] = inner ℝ t m := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian]; rfl
  have e2 : Var[innerSL ℝ t; multivariateGaussian m Γ] = ∑ i, ∑ j, t i * Γ i j * t j := by
    have := covarianceBilin_self (IsGaussian.memLp_two_id (μ := multivariateGaussian m Γ)) t
    rw [covarianceBilin_multivariateGaussian hΓ, YMFlow.Lib.Misc.quad_eq_F2_3 Γ t] at this
    exact this.symm
  rw [e1, e2] at h
  exact h

omit [DecidableEq ι] in
theorem quad_nonneg {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, t i * Γ i j * t j := by
  rw [← YMFlow.Lib.Misc.quad_eq_F2_3 Γ t]
  simpa using hΓ.dotProduct_mulVec_nonneg t.ofLp

theorem mgf_eq (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (t : EuclideanSpace ℝ ι) :
    ∫ x, Real.exp (inner ℝ t x) ∂(multivariateGaussian m Γ) =
      Real.exp (inner ℝ t m + (∑ i, ∑ j, t i * Γ i j * t j) / 2) := by
  have hm := map_inner m hΓ t
  have e : ∫ x, Real.exp (inner ℝ t x) ∂(multivariateGaussian m Γ) =
      ∫ y, Real.exp y ∂((multivariateGaussian m Γ).map (fun x => inner ℝ t x)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [e, hm]
  have := congr_fun (mgf_fun_id_gaussianReal (μ := inner ℝ t m)
    (v := (∑ i, ∑ j, t i * Γ i j * t j).toNNReal)) 1
  simp only [mgf, one_mul, mul_one, one_pow, Real.coe_toNNReal _ (quad_nonneg hΓ t)] at this
  exact this

theorem integrable_exp (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (t : EuclideanSpace ℝ ι) :
    Integrable (fun x => Real.exp (inner ℝ t x)) (multivariateGaussian m Γ) := by
  have hm := map_inner m hΓ t
  have h1 : Integrable (fun y : ℝ => Real.exp y) (gaussianReal (inner ℝ t m)
      (∑ i, ∑ j, t i * Γ i j * t j).toNNReal) := by
    simpa using integrable_exp_mul_gaussianReal (μ := inner ℝ t m)
      (v := (∑ i, ∑ j, t i * Γ i j * t j).toNNReal) 1
  rw [← hm] at h1
  exact (integrable_map_measure (f := fun x => inner ℝ t x) (g := fun y : ℝ => Real.exp y)
    (by fun_prop) (by fun_prop)).1 h1

theorem integral_centered (m : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, g (x - m) ∂(multivariateGaussian m Γ) = ∫ y, g y ∂(multivariateGaussian 0 Γ) := by
  rw [YMFlow.Lib.Gaussian.mvG_translate, (measurableEmbedding_addLeft m).integral_map]
  simp

theorem integrable_centered (m : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → ℝ) (hg : Integrable g (multivariateGaussian 0 Γ)) :
    Integrable (fun x => g (x - m)) (multivariateGaussian m Γ) := by
  rw [YMFlow.Lib.Gaussian.mvG_translate, (measurableEmbedding_addLeft m).integrable_map_iff]
  simpa [Function.comp_def] using hg

theorem map_neg_mvG {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) Γ).map (fun x => -x) =
      multivariateGaussian 0 Γ := by
  have h := map_matCLM_multivariateGaussian hΓ (-1 : Matrix ι ι ℝ)
  simp only [Matrix.neg_mul, Matrix.one_mul, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.mul_neg, Matrix.mul_one, neg_neg] at h
  rw [← h]
  congr 1
  ext x i
  simp [matCLM_apply, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem integral_odd {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (g : EuclideanSpace ℝ ι → ℝ)
    (hg : ∀ x, g (-x) = -g x) : ∫ y, g y ∂(multivariateGaussian 0 Γ) = 0 := by
  have h : ∫ y, g y ∂(multivariateGaussian 0 Γ) =
      ∫ y, g (-y) ∂(multivariateGaussian 0 Γ) := by
    conv_lhs => rw [← map_neg_mvG hΓ]
    exact (Homeomorph.neg (EuclideanSpace ℝ ι)).measurableEmbedding.integral_map g
  simp only [hg, integral_neg] at h
  linarith

theorem third_moment (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (i j k : ι) :
    ∫ x, (x i - m i) * (x j - m j) * (x k - m k) ∂(multivariateGaussian m Γ) = 0 := by
  have := integral_centered m Γ (fun y => y i * y j * y k)
  simp only [PiLp.sub_apply] at this
  rw [this]
  exact integral_odd hΓ _ fun x => by simp

theorem law_eval {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (i : ι) :
    (multivariateGaussian 0 Γ).map (fun x => x i) = gaussianReal 0 (Γ i i).toNNReal := by
  simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hΓ
    (i := i)).map_eq

theorem law_scale {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 1).map (fun y => Real.sqrt v * y) = gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Real.sq_sqrt hv, hv]

theorem cont_abs_rpow {p : ℝ} (hp : 0 < p) : Continuous fun y : ℝ => |y| ^ p :=
  continuous_abs.rpow_const fun _ => Or.inr hp.le

theorem abs_moment (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (i : ι)
    (p : ℝ) (hp : 0 < p) :
    ∫ x, |x i - m i| ^ p ∂(multivariateGaussian m Γ) =
      Γ i i ^ (p / 2) * ∫ y, |y| ^ p ∂(gaussianReal 0 1) := by
  have hd : 0 ≤ Γ i i := hΓ.diag_nonneg
  have e1 := integral_centered m Γ (fun y => |y i| ^ p)
  simp only [PiLp.sub_apply] at e1
  have e2 : ∫ y, |y i| ^ p ∂(multivariateGaussian 0 Γ) =
      ∫ z, |z| ^ p ∂((multivariateGaussian 0 Γ).map (fun x => x i)) :=
    (integral_map (by fun_prop) (cont_abs_rpow hp).aestronglyMeasurable).symm
  rw [e1, e2, law_eval hΓ i, ← law_scale hd,
    integral_map (by fun_prop) (cont_abs_rpow hp).aestronglyMeasurable, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd]
  congr 2; ring

theorem integrable_abs_std (p : ℝ) (hp : 0 < p) :
    Integrable (fun y : ℝ => |y| ^ p) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) p.toNNReal).integrable_norm_rpow'
  simpa [Real.coe_toNNReal _ hp.le] using h

theorem integrable_abs (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (i : ι)
    (p : ℝ) (hp : 0 < p) : Integrable (fun x => |x i - m i| ^ p) (multivariateGaussian m Γ) := by
  have hd : 0 ≤ Γ i i := hΓ.diag_nonneg
  have h := integrable_centered m Γ (fun y => |y i| ^ p) ?_
  · simpa only [PiLp.sub_apply] using h
  have h2 : Integrable (fun y : ℝ => |y| ^ p) (gaussianReal 0 (Γ i i).toNNReal) := by
    rw [← law_scale hd]
    refine (integrable_map_measure (cont_abs_rpow hp).aestronglyMeasurable (by fun_prop)).2 ?_
    refine ((integrable_abs_std p hp).const_mul (Real.sqrt (Γ i i) ^ p)).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
  rw [← law_eval hΓ i] at h2
  exact (integrable_map_measure (cont_abs_rpow hp).aestronglyMeasurable (by fun_prop)).1 h2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem tendsto_toLp {f : ℕ → Ω → ℝ} {f' : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P) (hf' : MemLp f' 2 P)
    (h1 : Tendsto (fun n => eLpNorm (fun ω => f n ω - f' ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf'.toLp f')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ n, ‖(hf n).toLp (f n) - hf'.toLp f'‖ = (eLpNorm (fun ω => f n ω - f' ω) 2 P).toReal := by
    intro n
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  simp_rw [e]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simpa [Function.comp_def] using this

end YMFlow.Lib.Misc
