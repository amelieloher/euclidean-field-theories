module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
import SigmaModel.Proofs.Drift.OneStep.ScalarPath
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# The scalar kernels of a trajectory and the degree-two map, for `ReferenceRatioEstimate`

P2:L2995--L3011. The Hessian of the evaluated series is a quadratic family of strip-norm
kernels around the free kernel, with affine coefficient one. The degree-two finite map is the
finite Schur form plus `t D₂ + t² D₄`.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep

/-- A smaller rate and a larger radius keep a scalar kernel admissible. -/
theorem scalar_mono {F : FormClass} {h h' ε ε' : ℝ} {κ : Lattice → ℝ} (hh : h' ≤ h)
    (hε : ε ≤ ε') (hk : IsDriftScalar F h ε κ) : IsDriftScalar F h' ε' κ := by
  have weighted (k : Lattice → ℝ)
      (hs : Summable (fun x => |k x| * Real.exp (h * (∑ i, |(x i : ℝ)|)))) :
      Summable (fun x => |k x| * Real.exp (h' * (∑ i, |(x i : ℝ)|))) :=
    hs.of_nonneg_of_le (fun _ => by positivity) fun x =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (abs_nonneg _)
  obtain ⟨hs, hz, ht, κ₀, h₀, hs₀, hc⟩ := hk
  refine ⟨weighted _ hs, hz, ht, κ₀, h₀, weighted _ hs₀, ?_⟩
  refine le_trans ?_ (hc.trans (ENNReal.ofReal_le_ofReal hε))
  exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun a => (hp a).trans_le hh) le_rfl

/-- The facts on the Hessian kernel of an evaluated series. -/
structure SeriesKernel (F : FormClass) (h B u : ℝ) (κ₀ κu : Lattice → ℝ) : Prop where
  admissible : IsDriftScalar F h (2 * B * |u|) κu
  weighted : Summable (fun x => |κu x| * Real.exp (h * latticeSize x))
  even : ∀ x, κu (-x) = κu x
  near : driftStripNorm (κu - κ₀) h ≤ ENNReal.ofReal (2 * B * |u|)
  affine : driftAffine κu = 1

theorem series_kernel {d : ℕ} {T : DriftSeries d Lattice} {F : FormClass} {h B u : ℝ}
    {κ₀ : Lattice → ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hκ₀ : IsForm F κ₀)
    (hK : T.K 0 = convKer κ₀) (hT : IsDriftJetLocal h T)
    (hN : driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    (ha₀ : driftAffine (T.K 0 0) = 1) (ha₁ : driftAffine (T.K 1 0) = 0)
    (ha₂ : driftAffine (T.K 2 0) = 0) (hu : |u| ≤ 1) :
    (T.eval u).K = convKer ((T.eval u).K 0) ∧ SeriesKernel F h B u κ₀ ((T.eval u).K 0) := by
  have hes (k : Lattice → ℝ) : convKer k 0 = k := funext fun x => by simp [convKer]
  obtain ⟨k₀, hk₀, hq₀, hz₀, hs₀⟩ := hT.1 0
  obtain ⟨k₁, hk₁, hq₁, hz₁, hs₁⟩ := hT.1 1
  obtain ⟨k₂, hk₂, hq₂, hz₂, hs₂⟩ := hT.1 2
  have he : k₀ = κ₀ := by
    rw [← hes k₀, ← hes κ₀, ← hk₀, hK]
  subst k₀
  have hb (j : Fin 3) : driftStripNorm (T.K j 0) h ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hN
    unfold driftSeriesNorm
    simp only [Pi.zero_apply, sub_zero]
    have hk : driftStripNorm (T.K j 0) h ≤ ∑ i : Fin 3, driftStripNorm (T.K i 0) h :=
      Finset.single_le_sum (f := fun i : Fin 3 => driftStripNorm (T.K i 0) h)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    exact hk.trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
  have hb₁ : driftStripNorm k₁ h ≤ ENNReal.ofReal B := by simpa [hk₁, hes] using hb 1
  have hb₂ : driftStripNorm k₂ h ≤ ENNReal.ofReal B := by simpa [hk₂, hes] using hb 2
  let κu : Lattice → ℝ := fun x => κ₀ x + u * k₁ x + u ^ 2 * k₂ x
  have hKu : (T.eval u).K = convKer κu := by
    funext x y
    simp only [DriftSeries.eval, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      pow_zero, one_mul, pow_one, hK, hk₁, hk₂, convKer, κu]
    rfl
  have h0 : (T.eval u).K 0 = κu := by rw [hKu, hes]
  have hadm : IsDriftScalar F h (2 * B * |u|) κu := by
    obtain ⟨k, hk, hka⟩ := DriftMapFold.eval_scalar_neighbourhood_signed T (ε := 2 * B * |u|)
      hh.le hB hκ₀ hK hT hN hu le_rfl
    have : k = κu := by rw [← hes k, ← hes κu, ← hk, hKu]
    rwa [this] at hka
  have hev (k : Lattice → ℝ) (hk : ∀ x, k (quarterTurn x) = k x ∧ k (swapAxes x) = k x) :
      ∀ x, k (-x) = k x := even_of_turn fun x => (hk x).1
  have hw (k : Lattice → ℝ)
      (hk : Summable (fun x => |k x| * Real.exp (h * ∑ i, |(x i : ℝ)|))) (c : ℝ) :
      Summable (fun x => |(c • k) x| * Real.exp (h * latticeSize x)) := by
    have h' := Summable.mul_left |c| hk
    refine h'.congr fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    rfl
  have hsmul (k : Lattice → ℝ) (hk : driftStripNorm k h ≤ ENNReal.ofReal B) (c : ℝ) :
      driftStripNorm (c • k) h ≤ ENNReal.ofReal (|c| * B) := by
    rw [ENNReal.ofReal_mul (abs_nonneg c)]
    exact (DriftMapOneStepBounds.stripNorm_smul_le k c).trans (mul_le_mul_right hk _)
  have hsum : κu - κ₀ = u • k₁ + u ^ 2 • k₂ := by
    funext x
    simp only [κu, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnear : driftStripNorm (κu - κ₀) h ≤ ENNReal.ofReal (2 * B * |u|) := by
    rw [hsum]
    have hadd := DriftMapOneStepBounds.stripNorm_add_le (k := u • k₁) (k' := u ^ 2 • k₂) hh
      (hw _ hq₁ u) (hw _ hq₂ (u ^ 2))
      (fun x => by simp only [Pi.smul_apply, hev k₁ hs₁ x])
      (fun x => by simp only [Pi.smul_apply, hev k₂ hs₂ x])
    refine hadd.trans ((add_le_add (hsmul _ hb₁ u) (hsmul _ hb₂ (u ^ 2))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : |u ^ 2| ≤ |u| := by
      rw [abs_pow]
      exact pow_le_of_le_one (abs_nonneg _) hu two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_right h2 hB]
  have hmom (k : Lattice → ℝ)
      (hk : Summable (fun x => |k x| * Real.exp (h * ∑ i, |(x i : ℝ)|))) :
      Summable (fun x => (x 0 : ℝ) ^ 2 * k x) := by
    refine Summable.of_norm_bounded (Summable.mul_left (2 / h ^ 2) hk) fun x => ?_
    have h0 : |(x 0 : ℝ)| ≤ ∑ i, |(x i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ 0)
    have hn : 0 ≤ ∑ i, |(x i : ℝ)| := (abs_nonneg _).trans h0
    have hex := Real.quadratic_le_exp_of_nonneg (mul_nonneg hh.le hn)
    have h1 : (x 0 : ℝ) ^ 2 ≤ 2 / h ^ 2 * Real.exp (h * ∑ i, |(x i : ℝ)|) := by
      have h2 : (x 0 : ℝ) ^ 2 ≤ (∑ i, |(x i : ℝ)|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh 2)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg h), mul_nonneg hh.le hn]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)
  have haff : driftAffine κu = 1 := by
    have h₀ := hmom _ hq₀
    have h₁ := (hmom _ hq₁).mul_left u
    have h₂ := (hmom _ hq₂).mul_left (u ^ 2)
    have e₀ : driftAffine κ₀ = 1 := by rwa [hK, hes] at ha₀
    have e₁ : driftAffine k₁ = 0 := by rwa [hk₁, hes] at ha₁
    have e₂ : driftAffine k₂ = 0 := by rwa [hk₂, hes] at ha₂
    unfold driftAffine at e₀ e₁ e₂ ⊢
    have hfun : (fun x : Lattice => (x 0 : ℝ) ^ 2 * κu x) = fun x =>
        (x 0 : ℝ) ^ 2 * κ₀ x + u * ((x 0 : ℝ) ^ 2 * k₁ x) +
          u ^ 2 * ((x 0 : ℝ) ^ 2 * k₂ x) := by
      funext x
      simp only [κu]
      ring
    rw [hfun, (h₀.add h₁).tsum_add h₂, h₀.tsum_add h₁, tsum_mul_left, tsum_mul_left]
    linear_combination e₀ + u * e₁ + u ^ 2 * e₂
  rw [h0]
  exact ⟨hKu, hadm, hadm.1, hev κu hadm.2.2.1, hnear, haff⟩

/-- The degree-two finite map is the finite Schur form plus the two corrections. -/
theorem finite_map_two {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ) (S : Matrix Y Y ℝ)
    (hS : (1 - Q * (Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) = S)
    (hsym : ∀ x y, S x y = S y x) (hQ : ∀ y, ∑ x, Q y x ≠ 0)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, T.G I w = A w)
    (I : Fin 2 → Y) (w : Fin 2 → Amb d) :
    driftFiniteMap Q T t 2 I w = S (I 0) (I 1) * inner ℝ (w 0) (w 1) +
      t * (driftFiniteCorrections Q T 2).1 I w +
      t ^ 2 * (driftFiniteCorrections Q T 2).2 I w := by
  have he := DriftMapFold.finite_map_eq_corrections Q T t 2
    (DriftPlaneMap.gaussian_terms_smooth (n := (2 : ℕ)) Q T _ hQ hF hG).1.contDiffAt
    (DriftPlaneMap.gaussian_terms_smooth (n := (2 : ℕ)) Q T _ hQ hF hG).2.contDiffAt
    I w
  change driftFiniteMap Q T t 2 I w =
    driftDerivative (fun v => (∑ x, ∑ y,
      (1 - Q * (Matrix.of T.K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix Y Y ℝ) x y *
        inner ℝ (v x) (v y)) / 2) I w +
    t * (driftFiniteCorrections Q T 2).1 I w +
    t ^ 2 * (driftFiniteCorrections Q T 2).2 I w at he
  rw [hS, DriftMapFold.quadratic_entry S hsym] at he
  exact he

end SigmaModel.ReferenceRatioEstimate
