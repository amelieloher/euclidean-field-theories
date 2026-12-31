module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
public import SigmaModel.Proofs.Stiff.RatioEstimate.Jets
public import SigmaModel.Proofs.Stiff.RatioEstimate.Tensors
import SigmaModel.Proofs.Stiff.RatioEstimate.Contradiction
import SigmaModel.Proofs.Stiff.RatioEstimate.Steps
import SigmaModel.Proofs.Stiff.RatioEstimate.Grid
import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
import SigmaModel.Proofs.Stiff.RatioEstimate.Pole
import SigmaModel.Proofs.Stiff.RatioEstimate.Lift
import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel

/-!
# `ReferenceRatioEstimate` at one grid, with the constants fixed

P2:L2995--L3019. The estimates that the choice of constants has to supply are bundled in
`RatioConstants`; `ratio_instance` proves the bound for every trajectory, level and data on a
grid with these constants.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction

/-- A predicted kernel is summable in the lattice weight. -/
theorem weighted_of_eucl {κ : Lattice → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : Summable fun x => |κ x| * Real.exp (2 * c * euclNorm x)) :
    Summable fun x => |κ x| * Real.exp (c * latticeSize x) := by
  refine h.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  rw [latticeSize_eq_stepNorm]
  refine (mul_le_mul_of_nonneg_left (stepNorm_le_two_eucl x) hc).trans_eq ?_
  ring

/-- The Hessian kernels of two consecutive levels of a bounded trajectory, at the coupling and
at the rescaled coupling. -/
theorem trajectory_kernels {d L : ℕ} [NeZero L] {φ : ℝ → ℝ} {F : FormClass} {H B t u : ℝ}
    (hH : 0 < H) (hB : 0 ≤ B) {κ₀ : ℕ → Lattice → ℝ} {polys : ℕ → PolyCoef}
    {T : ℕ → DriftSeries d Lattice} {Mp : ℕ → ℝ → DriftTensors d Lattice} {α ζ : ℕ → ℝ}
    (htraj : IsDriftMapTrajectory φ L κ₀ polys T Mp α ζ)
    (hbounds : ∀ i, IsForm F (κ₀ i) ∧ IsDriftJetLocal H (T i) ∧
      driftSeriesNorm H (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    (i : ℕ) (ht : |t| ≤ 1) (hu : |u| ≤ 1) :
    ((T i).eval t).K = convKer (((T i).eval t).K 0) ∧
    SeriesKernel F H B t (κ₀ i) (((T i).eval t).K 0) ∧
    ((T (i + 1)).eval u).K = convKer (((T (i + 1)).eval u).K 0) ∧
    SeriesKernel F H B u (κ₀ (i + 1)) (((T (i + 1)).eval u).K 0) ∧
    Summable (fun x => |κ₀ (i + 1) x| * Real.exp (H * latticeSize x)) := by
  obtain ⟨hform, hloc, hnorm⟩ := hbounds i
  obtain ⟨hform', hloc', hnorm'⟩ := hbounds (i + 1)
  obtain ⟨_, hTK0, hA0, hA1, hA2, _⟩ := htraj i
  obtain ⟨_, hTK0', hA0', hA1', hA2', _⟩ := htraj (i + 1)
  obtain ⟨hK, k⟩ := series_kernel hH hB hform hTK0 hloc hnorm hA0 hA1 hA2 ht
  obtain ⟨hK', k'⟩ := series_kernel hH hB hform' hTK0' hloc' hnorm' hA0' hA1' hA2' hu
  refine ⟨hK, k, hK', k', ?_⟩
  obtain ⟨k₀, hk₀, hq₀, _⟩ := hloc'.1 0
  have : k₀ = κ₀ (i + 1) := by
    funext x
    have hx := congrFun (congrFun (hk₀.symm.trans hTK0') 0) x
    simpa [convKer] using hx
  exact this ▸ hq₀

/-- On an empty chart the Schur form of the folded incoming kernel is bounded by the error of
the regular jets. -/
theorem schur_kernel_small {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag) (hd : 0 < d) {θ Creg a : ℝ}
    (D : ConditionalData ⟨L, L * s, s, inferInstance, inferInstance⟩ d) (hDφ : D.φ = φ)
    (hτ : ¬ 0 < D.tests.τ) {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|)
    (hDK : D.incoming.K = planeFold (L * s) (convKer κ))
    {C : Lattice → Lattice → ℝ} (hC : (ordinaryGrid φ L).IsCovariance κ C)
    {K' : Matrix (Site s s) (Site s s) ℝ} (hhess : IsScalarHessian (D.output θ) K')
    (hjet : RegularJetErrors D θ Creg a K') :
    |planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) 0 0| ≤ Creg * D.b⁻¹ := by
  have hQ : (⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ =
      driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s))
        (Periods.square s s) := by
    rw [hDφ]
    exact grid_Q_eq _ (NeZero.pos L) rfl hg
  have hsch : GridSchur ⟨L, L * s, s, inferInstance, inferInstance⟩ D.φ D.incoming.K =
      planeFold s (convKer ((ordinaryGrid φ L).nextForm C)) := by
    change 1 - (⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ *
      ((D.incoming.K +
        ((⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ).transpose *
        (⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ)⁻¹ *
      ((⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ).transpose) = _
    rw [hQ, hDK, ← Matrix.mul_assoc]
    exact schur_fold hg hκ hC
  have h := schur_small_of_radius _ D hd hτ hhess hjet (0 : Site s s)
  rwa [hsch, div_eq_mul_inv] at h

/-- The constants of the estimate at block side `L`, with the estimates they satisfy. -/
structure RatioConstants (φ : ℝ → ℝ) (F : FormClass) (d L : ℕ) [NeZero L]
    (a h h₁ B Creg : ℝ) where
  (H σ εm cS AS cR CR cP CP tP CV Ca t₀ K : ℝ)
  (Ag : ℕ → ℝ)
  ha : 0 < a
  hh : 0 < h
  hh₁ : 0 < h₁
  hB : 0 < B
  hCreg : 0 < Creg
  hHdef : H = max h h₁
  hσ0 : 0 < σ
  hσa : σ ≤ a
  hσR : σ ≤ cR / 2
  hσP : σ ≤ cP / 2
  h4σ : 4 * h ≤ σ
  hcS : 0 < cS
  hAS : 0 < AS
  hcR : 0 < cR
  hCR : 0 < CR
  hcP : 0 < cP
  hCP : 0 < CP
  hCV : 0 < CV
  hCa : 0 < Ca
  ht₀h : t₀ ≤ 1 / 2
  ht₀B : t₀ ≤ εm / (2 * B)
  ht₀C : t₀ ≤ εm / Creg
  ht₀P : t₀ ≤ tP
  ht₀F : t₀ ≤ F.lower / (K + 1)
  hKdef : K = 4 * B * latticeExpSum (h / 2 / 2) +
    (Creg + AS * (Creg + 2 * B) * latticeExpSum (cS / 2 / 2) + 2 * CR + 2 * CP)
  hK : 0 < K
  regular : (ordinaryGrid φ L).IsRegular Ag
  predicted : ∀ κ, IsDriftScalar F h εm κ → ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
    driftAffine ((ordinaryGrid φ L).nextForm C) = driftAffine κ ∧
    Summable (fun x => |(ordinaryGrid φ L).nextForm C x| *
      Real.exp (2 * cS * euclNorm x)) ∧
    ∀ x, (ordinaryGrid φ L).nextForm C (quarterTurn x) = (ordinaryGrid φ L).nextForm C x
  predicted_sub : ∀ κ κ' C C', IsDriftScalar F h εm κ → IsDriftScalar F h εm κ' →
    (ordinaryGrid φ L).IsCovariance κ C → (ordinaryGrid φ L).IsCovariance κ' C' →
    driftStripNorm ((ordinaryGrid φ L).nextForm C - (ordinaryGrid φ L).nextForm C') cS ≤
      ENNReal.ofReal AS * driftStripNorm (κ - κ') h
  finite_maps : ∀ κ κ', IsDriftScalar F h εm κ → IsDriftScalar F h εm κ' →
    ∀ s : ℕ, ∀ [NeZero s], 3 ≤ s → ∀ A₁ A₂ : DriftTensors d (Site (L * s) (L * s)),
    A₁.K = planeFold (L * s) (convKer κ) → A₂.K = planeFold (L * s) (convKer κ') →
    (∀ U ∈ ({A₁, A₂} : Set (DriftTensors d (Site (L * s) (L * s)))),
      TensorInput (h₁ / 2) (CV + 1) U) →
    DriftCorrectionLineBound (Periods.square s s).dist cR CR
      (∑ j ∈ ({2, 4, 6} : Finset ℕ), driftTensorNorm (Periods.square (L * s) (L * s)).dist
        (min (h / 2) (h₁ / 2) / 2) (A₁.entry j - A₂.entry j))
      (fun u p => if p = 0 then (driftFiniteCorrections (driftAverageMatrix (ordinaryGrid φ L)
          (Periods.square (L * s) (L * s)) (Periods.square s s)) (A₁.mix A₂ u) 2).1
        else (driftFiniteCorrections (driftAverageMatrix (ordinaryGrid φ L)
          (Periods.square (L * s) (L * s)) (Periods.square s s)) (A₁.mix A₂ u) 2).2)
  period : ∀ (κ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
    (∀ i, IsForm F (κ i) ∧ driftSeriesNorm H (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
      |α i| + |ζ i| ≤ B ∧ IsDriftJetLocal H (T i)) →
    IsDriftMapTrajectory φ L κ polys T M α ζ →
    ∀ i (s : ℕ) [NeZero s] (t : ℝ), 0 < t → t ≤ tP →
      1 / 2 ≤ driftCoupling (α i) (ζ i) t ∧
      driftTensorNorm (Periods.square s s).dist cP (fun I w =>
        driftSquareMap φ L s ((T i).eval t) t 2 I w -
          driftCoupling (α i) (ζ i) t * (((T (i + 1)).eval
            (t / driftCoupling (α i) (ζ i) t)).fold (Periods.square s s)).entry 2 I w) ≤
        ENNReal.ofReal (CP * (t ^ 3 + t * Real.exp (-cP * s)))
  folded : ∀ T : DriftSeries d Lattice, IsDriftJetLocal H T →
    driftSeriesNorm H T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B → ∀ (R : ℕ) [NeZero R] (u : ℝ),
    |u| ≤ 1 → ∀ ρ ≤ H / 2, TensorInput ρ CV ((T.eval u).fold (Periods.square R R))
  affine : ∀ {B' : ℝ} {k : Lattice → ℝ}, 0 ≤ B' →
    Summable (fun x => |k x| * Real.exp (h * latticeSize x)) → (∀ x, k (-x) = k x) →
    driftStripNorm k h ≤ ENNReal.ofReal B' → |driftAffine k| ≤ Ca * B'

/-- The multiplier of the error in the conclusion. -/
@[expose] noncomputable def RatioConstants.bound {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L]
    {a h h₁ B Creg : ℝ} (k : RatioConstants φ F d L a h h₁ B Creg) : ℝ :=
  (Creg + k.CR * (2 * latticeExpSum (3 * h / 8) + 2) + 2 * k.CP) *
    (latticeExpSum (k.σ - 2 * h) + 4 / k.σ ^ 2 * latticeExpSum (k.σ / 2)) + k.Ca * B

theorem ratio_instance {φ : ℝ → ℝ} {F : FormClass} {d L : ℕ} [NeZero L] (hd : 2 ≤ d)
    {a h h₁ B Creg : ℝ} (k : RatioConstants φ F d L a h h₁ B Creg)
    (κ₀ : ℕ → Lattice → ℝ) (polys : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
    (Mp : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ)
    (htraj : IsDriftMapTrajectory φ L κ₀ polys T Mp α ζ)
    (hbounds : ∀ i, IsForm F (κ₀ i) ∧ IsDriftJetLocal (max h h₁) (T i) ∧
      driftSeriesNorm (max h h₁) (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧ |α i| + |ζ i| ≤ B)
    (i s : ℕ) [NeZero s] (hs3 : 3 ≤ s)
    (D : ConditionalData ⟨L, L * s, s, inferInstance, inferInstance⟩ d) (hDφ : D.φ = φ)
    (hb : 0 < D.b) (htb : D.b⁻¹ ≤ k.t₀) (κ : Lattice → ℝ)
    (href : ReferenceBound F h Creg D.b κ (κ₀ i))
    (hDK : D.incoming.K = planeFold (L * s) (convKer κ))
    (hsym : ReferenceSymmetry D.tests.τ D.incoming.U) (e₂ e₄ e₆ : ℝ) (he₂ : 0 ≤ e₂)
    (he₄ : 0 ≤ e₄) (he₆ : 0 ≤ e₆) (he₄1 : e₄ ≤ 1) (he₆1 : e₆ ≤ 1)
    (hstrip : driftStripNorm (fun y => κ y - ((T i).eval D.b⁻¹).K 0 y) h ≤ ENNReal.ofReal e₂)
    (haffine : driftAffine κ = 1 ∨ e₂ ≤ B * D.b⁻¹ ^ (5 / 2 : ℝ))
    (htens : ∀ m : ℕ, m = 4 ∨ m = 6 →
      driftTensorNorm (fun x y => siteDist x y) h₁
        (D.tensors.entry m - (((T i).eval D.b⁻¹).fold
          (Periods.square (L * s) (L * s))).entry m) ≤
          ENNReal.ofReal (if m = 4 then e₄ else e₆))
    (hexp : Real.exp (-k.cP * s) ≤ D.b⁻¹ ^ 2)
    (C Cstar : Lattice → Lattice → ℝ) (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hCstar : (ordinaryGrid φ L).IsCovariance (((T i).eval D.b⁻¹).K 0) Cstar)
    (W : Lattice → ℝ)
    (hWdef : W = fun y => driftCoupling (α i) (ζ i) D.b⁻¹ *
      ((T (i + 1)).eval (D.b⁻¹ / driftCoupling (α i) (ζ i) D.b⁻¹)).K 0 y +
      (ordinaryGrid φ L).nextForm C y - (ordinaryGrid φ L).nextForm Cstar y)
    (θ : ℝ) (hθ1 : 1 / 2 ≤ θ) (K' : Matrix (Site s s) (Site s s) ℝ)
    (hhessout : IsScalarHessian (D.output θ) K') (hjet : RegularJetErrors D θ Creg a K') :
    driftStripNorm (referenceLift s W (θ • K') - W) h +
        ENNReal.ofReal |driftAffine (referenceLift s W (θ • K')) -
          driftCoupling (α i) (ζ i) D.b⁻¹| ≤
      ENNReal.ofReal (k.bound * (D.b⁻¹ * e₂ + D.b⁻¹ * e₄ + D.b⁻¹ ^ 2 * e₆ +
        D.b⁻¹ ^ (5 / 2 : ℝ))) := by
  obtain ⟨t, htdef⟩ : ∃ t, t = D.b⁻¹ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = driftCoupling (α i) (ζ i) t := ⟨_, rfl⟩
  rw [← htdef] at htb hstrip haffine htens hexp hCstar hWdef ⊢
  rw [← hrdef] at hWdef ⊢
  have ha := k.ha
  have hh := k.hh
  have hh₁ := k.hh₁
  have hB := k.hB
  have hCreg := k.hCreg
  have hcS := k.hcS
  have hcR := k.hcR
  have hcP := k.hcP
  have hCR := k.hCR
  have hCP := k.hCP
  have hCV := k.hCV
  have hCa := k.hCa
  have hAS := k.hAS
  have ht : 0 < t := htdef ▸ inv_pos.2 hb
  have hthalf : t ≤ 1 / 2 := htb.trans k.ht₀h
  have ht1 : t ≤ 1 := by linarith only [hthalf]
  have htB : 2 * B * t ≤ k.εm := by
    have := (le_div_iff₀ (mul_pos two_pos hB)).1 (htb.trans k.ht₀B)
    rwa [mul_comm] at this
  have htC : Creg * t ≤ k.εm := by
    have := (le_div_iff₀ hCreg).1 (htb.trans k.ht₀C)
    rwa [mul_comm] at this
  have hhH : h ≤ k.H := k.hHdef ▸ le_max_left _ _
  have hh₁H : h₁ ≤ k.H := k.hHdef ▸ le_max_right _ _
  have hH0 : 0 < k.H := hh.trans_le hhH
  have hper := k.period κ₀ polys T Mp α ζ
    (fun j => ⟨(hbounds j).1, k.hHdef ▸ (hbounds j).2.2.1, (hbounds j).2.2.2,
      k.hHdef ▸ (hbounds j).2.1⟩) htraj i s t ht (htb.trans k.ht₀P)
  rw [← hrdef] at hper
  obtain ⟨hr, hper⟩ := hper
  have hr0 : 0 < r := by linarith only [hr]
  have hu : t / r ≤ 2 * t := by
    rw [div_le_iff₀ hr0]
    nlinarith only [mul_le_mul_of_nonneg_left hr ht.le]
  have hu0 : 0 ≤ t / r := div_nonneg ht.le hr0.le
  -- the two trajectory kernels
  have hform := (hbounds i).1
  have hform' := (hbounds (i + 1)).1
  have hloc := (hbounds i).2.1
  have hnorm := (hbounds i).2.2.1
  rw [← k.hHdef] at hloc hnorm
  have htabs : |t| ≤ 1 := by rw [abs_of_pos ht]; exact ht1
  have huabs : |t / r| ≤ 1 := by
    rw [abs_of_nonneg hu0]
    linarith only [hu, hthalf]
  obtain ⟨hKs, ks, hKs', ks', hwκ₀'⟩ := trajectory_kernels hH0 hB.le htraj
    (fun j => ⟨(hbounds j).1, k.hHdef ▸ (hbounds j).2.1, k.hHdef ▸ (hbounds j).2.2.1⟩)
    i htabs huabs
  obtain ⟨κs, hκs⟩ : ∃ q, q = ((T i).eval t).K 0 := ⟨_, rfl⟩
  obtain ⟨κs', hκs'⟩ : ∃ q, q = ((T (i + 1)).eval (t / r)).K 0 := ⟨_, rfl⟩
  rw [← hκs] at hKs ks hCstar hstrip
  rw [← hκs'] at hKs' ks' hWdef
  have hadmκs : IsDriftScalar F h k.εm κs :=
    scalar_mono hhH (by rwa [abs_of_pos ht]) ks.admissible
  have hwκs : Summable fun x => |κs x| * Real.exp (h * latticeSize x) := hadmκs.1
  -- the incoming kernel
  obtain ⟨_, hsum0, hsumκ, hzκ, hturnκ, hnearκ⟩ := href
  have hwκ : Summable fun x => |κ x| * Real.exp (h * latticeSize x) := by
    simpa only [latticeSize_eq_stepNorm] using hsumκ
  have hwκ₀ : Summable fun x => |κ₀ i x| * Real.exp (h * latticeSize x) := by
    simpa only [latticeSize_eq_stepNorm] using hsum0
  have heκ : ∀ x, κ (-x) = κ x := even_of_turn fun x => (hturnκ x).1
  have hnear : driftStripNorm (κ - κ₀ i) h ≤ ENNReal.ofReal (Creg * t) :=
    hnearκ.trans_eq (by rw [htdef, div_eq_mul_inv])
  have hadmκ : IsDriftScalar F h k.εm κ :=
    ⟨hwκ, hzκ, hturnκ, κ₀ i, hform, hwκ₀, hnear.trans (ENNReal.ofReal_le_ofReal htC)⟩
  have habsκ := summable_abs_of_weighted hh.le hwκ
  have habsκs := summable_abs_of_weighted hh.le hwκs
  -- the predicted kernels
  have hgr := k.regular
  obtain ⟨C₁, hC₁, haffN, hsumN, hturnN⟩ := k.predicted κ hadmκ
  obtain rfl : C = C₁ := covariance_unique hgr habsκ hC hC₁
  obtain ⟨C₂, hC₂, haffNs, hsumNs, hturnNs⟩ := k.predicted κs hadmκs
  obtain rfl : Cstar = C₂ := covariance_unique hgr habsκs hCstar hC₂
  have hstripN := k.predicted_sub κ κs C Cstar hadmκ hadmκs hC hCstar
  obtain ⟨N, hN⟩ : ∃ q, q = (ordinaryGrid φ L).nextForm C := ⟨_, rfl⟩
  obtain ⟨Ns, hNs⟩ : ∃ q, q = (ordinaryGrid φ L).nextForm Cstar := ⟨_, rfl⟩
  rw [← hN] at haffN hsumN hturnN hstripN hWdef
  rw [← hNs] at haffNs hsumNs hturnNs hstripN hWdef
  have heN : ∀ x, N (-x) = N x := even_of_turn hturnN
  have heNs : ∀ x, Ns (-x) = Ns x := even_of_turn hturnNs
  have hwN := weighted_of_eucl hcS.le hsumN
  have hwNs := weighted_of_eucl hcS.le hsumNs
  -- the finite inputs
  obtain ⟨V, hVdef⟩ : ∃ V, V = ((T i).eval t).fold (Periods.square (L * s) (L * s)) :=
    ⟨_, rfl⟩
  have hVK : V.K = planeFold (L * s) (convKer κs) := by
    rw [hVdef]
    change foldKernel _ _ ((T i).eval t).K = _
    rw [hKs]
    rfl
  have hρH : h₁ / 2 ≤ k.H / 2 := by linarith only [hh₁H]
  have hVin₀ : TensorInput (h₁ / 2) k.CV V :=
    hVdef ▸ k.folded (T i) hloc hnorm (L * s) t htabs (h₁ / 2) hρH
  have hVin : TensorInput (h₁ / 2) (k.CV + 1) V := fun m hm =>
    ⟨(hVin₀ m hm).1.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)),
      (hVin₀ m hm).2⟩
  obtain ⟨A, hAdef⟩ : ∃ A : DriftTensors d (Site (L * s) (L * s)), A = D.tensors :=
    ⟨_, rfl⟩
  have hAK : A.K = planeFold (L * s) (convKer κ) := by
    rw [hAdef]
    exact hDK
  rw [← hVdef, ← hAdef] at htens
  have h4 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 4 - V.entry 4) ≤
      ENNReal.ofReal e₄ := by simpa using htens 4 (Or.inl rfl)
  have h6 : driftTensorNorm (fun x y => (siteDist x y : ℝ)) h₁ (A.entry 6 - V.entry 6) ≤
      ENNReal.ofReal e₆ := by simpa using htens 6 (Or.inr rfl)
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = driftAverageMatrix (ordinaryGrid φ L)
      (Periods.square (L * s) (L * s)) (Periods.square s s) := ⟨_, rfl⟩
  have hDQ : (⟨L, L * s, s, inferInstance, inferInstance⟩ : Grid).Q D.φ = Q := by
    rw [hDφ, hQdef]
    exact grid_Q_eq _ (NeZero.pos L) rfl hgr
  have hd0 : 0 < d := by omega
  obtain ⟨e, he, hn⟩ : ∃ e : Amb d, inner ℝ e e = (1 : ℝ) ∧ ‖e‖ ≤ 1 :=
    ⟨EuclideanSpace.single ⟨0, hd0⟩ 1, by simp, by simp⟩
  have hPs (z : Site s s) := period_entry ht hcP.le hCP.le (T i) (T (i + 1)) hKs' hexp hper V
    hVdef e he hn z
  rw [← hQdef] at hPs
  have p₂ : 0 ≤ t * e₂ := mul_nonneg ht.le he₂
  have p₄ : 0 ≤ t * e₄ := mul_nonneg ht.le he₄
  have p₆ : 0 ≤ t ^ 2 * e₆ := mul_nonneg (sq_nonneg t) he₆
  have p₅ : 0 < t ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hE0 : 0 ≤ t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ) := by
    linarith only [p₂, p₄, p₆, p₅]
  by_cases hτ : 0 < D.tests.τ
  swap
  · exfalso
    have hN0 := schur_kernel_small hgr hd0 D hDφ hτ habsκ hDK hC hhessout hjet
    rw [← hN, ← htdef] at hN0
    have hK1 : 0 < k.K + 1 := add_pos k.hK one_pos
    have htF : t * (k.K + 1) ≤ F.lower := (le_div_iff₀ hK1).1 (htb.trans k.ht₀F)
    refine degenerate_case hgr hs3 (B := B) (H := k.H) (t := t) (r := r) (cR := k.cR)
      (cP := k.cP) (CR := k.CR) (CP := k.CP) (Creg := Creg) (B₀ := k.CV + 1) (h₁ := h₁) hh hhH
      hB.le ht ht1 hr hcS hAS hcR.le hcP.le hCR.le hCP.le hCreg.le hwκ hwκs hwκ₀ hwκ₀' heκ
      hform hform' ks ks' hnear hCstar hNs hwN hwNs heN heNs hstripN hN0 V hVK hVin Q hQdef
      ?_ e he hn (hPs 0) ?_
    · intro A₁ A₂ h₁K h₂K hU
      rw [hQdef]
      exact k.finite_maps κs κs hadmκs hadmκs s hs3 A₁ A₂ h₁K h₂K hU
    · rw [← k.hKdef]
      have e1 : t * (k.K + 1) = k.K * t + t := by ring
      linarith only [e1, htF, ht]
  -- the main case
  have hpole : ∀ m, m = 4 ∨ m = 6 →
      (∀ I, ∃ T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
        ∀ w, A.entry m I w = T w) ∧
      ∀ x I w, A.entry m (fun j => x + I j) w = A.entry m I w := by
    rw [hAdef]
    exact pole_tensor_properties hτ hsym.1 D.incoming.K
  have hAin : TensorInput (h₁ / 2) (k.CV + 1) A :=
    near_input (half_pos hh₁).le (half_le_self hh₁.le) hCV.le hVin₀ hpole he₄1 he₆1 htens
  have hθ : θ ≠ 0 := by
    have : (0 : ℝ) < θ := by linarith only [hθ1]
    exact this.ne'
  have hregz (z : Site s s) : |θ * K' 0 z - driftFiniteMap Q A t 2 ![0, z] ![e, e]| ≤
      Creg * t ^ (11 / 4 : ℝ) * Real.exp (-a * siteDist 0 z) := by
    have h' := regular_entry _ D (t := t) hθ hCreg.le ha.le hb htdef.symm hhessout hjet e he
      hn (0 : Site s s) z
    rwa [hDQ, ← hAdef] at h'
  have hD (z : Site s s) : |(θ • K' - planeFold s (convKer W)) 0 z| ≤
      (Creg + k.CR * (2 * latticeExpSum (3 * h / 8) + 2) + 2 * k.CP) *
        (t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) *
        Real.exp (-k.σ * siteDist 0 z) := by
    have hsmul : Summable fun x => |r * κs' x| := by
      simpa only [abs_mul] using
        (summable_abs_of_weighted hH0.le ks'.weighted).mul_left |r|
    have habsN := summable_abs_of_weighted hcS.le hwN
    have habsNs := summable_abs_of_weighted hcS.le hwNs
    have hsum2 : Summable fun x => |r * κs' x + N x| :=
      (hsmul.add habsN).of_nonneg_of_le (fun _ => abs_nonneg _) fun _ => abs_add_le _ _
    have hPW : planeFold s (convKer W) 0 z = r * planeFold s (convKer κs') 0 z +
        planeFold s (convKer N) 0 z - planeFold s (convKer Ns) 0 z := by
      rw [hWdef, ← planeFold_const_mul, ← planeFold_add hsmul habsN,
        ← planeFold_sub hsum2 habsNs]
    change |θ * K' 0 z - planeFold s (convKer W) 0 z| ≤ _
    rw [hPW, hN, hNs]
    refine discrepancy_bound hgr (h := h) (h₁ := h₁) (B₀ := k.CV + 1) hh hh₁ ht ht1 k.hσa
      k.hσR k.hσP hcR hcP hCreg.le hCR.le hCP.le he₂ he₄ he₆ hwκ hwκs heκ ks.even hstrip hC
      hCstar (hN ▸ heN) (hNs ▸ heNs) A V hAK hVK hAin hVin h4 h6 Q hQdef ?_ e he hn
      (fun z => θ * K' 0 z) hregz hPs z
    intro A₁ A₂ h₁K h₂K hU
    rw [hQdef]
    exact k.finite_maps κ κs hadmκ hadmκs s hs3 A₁ A₂ h₁K h₂K hU
  have htE : t ^ (5 / 2 : ℝ) ≤ t * e₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ) := by
    linarith only [p₂, p₄, p₆]
  obtain ⟨hmW, haff⟩ := affine_bound (r := r) hh hcS hH0 hB.le he₂ hCa.le hE0 htE k.affine
    hwκ hwκs ks'.weighted hwN hwNs heκ ks.even haffN haffNs ks.affine ks'.affine hstrip
    haffine W hWdef
  have hS : 0 < latticeExpSum (3 * h / 8) :=
    latticeExpSum_pos (div_pos (mul_pos three_pos hh) (by norm_num))
  have hM : 0 ≤ Creg + k.CR * (2 * latticeExpSum (3 * h / 8) + 2) + 2 * k.CP :=
    add_nonneg (add_nonneg hCreg.le (mul_nonneg hCR.le (by linarith only [hS])))
      (mul_nonneg zero_le_two hCP.le)
  exact lift_conclusion (W := W) (Kp := θ • K') (r := r) (h := h) hM hE0
    (mul_nonneg hCa.le hB.le) hh k.h4σ hD hmW haff

end SigmaModel.ReferenceRatioEstimate
