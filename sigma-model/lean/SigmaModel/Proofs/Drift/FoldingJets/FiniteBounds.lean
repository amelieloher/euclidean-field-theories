module

public import SigmaModel.Proofs.Drift.MapFolding.TimeScalarUniform
public import SigmaModel.Proofs.Drift.MapFolding.TimeCorrectionEstimate
public import SigmaModel.Proofs.Drift.MapFolding.TimeMapAlgebra
public import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
public import SigmaModel.Proofs.Drift.MapRegularity.FoldLineEnvironment
public import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
import SigmaModel.Proofs.Drift.PlaneMap.Grid
import SigmaModel.Proofs.Drift.OneStep.FoldTimePath

/-!
# Bounds on finite time jets for DriftMapFoldingJets

Paper L2341–L2348 and L2430. The folded quadratic path controls
the inverse and the folded affine higher tensors control the vertices.
-/

public section

open Filter Set
open scoped ENNReal Matrix Topology

namespace SigmaModel.DriftFoldingJets

open DriftMapFold DriftMapRegularity

private theorem folded_higher_path {d : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hN : driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B)
    {X : Type} [AddCommGroup X] (P : Periods X) :
    let V (t : ℝ) := (T.eval t).fold P
    let U := V 0
    let U' := V 1
    let D := 1 + 4 * B * foldLineFactor h
    (∀ t, (V t).F = (U.mix U' t).F) ∧
    (∀ t, (V t).G = (U.mix U' t).G) ∧
    (∀ t I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (V t).F I w = A w) ∧
    (∀ t I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (V t).G I w = A w) ∧
    driftTensorNorm P.dist (h/4) U.F ≤ ENNReal.ofReal D ∧
    driftTensorNorm P.dist (h/4) U'.F ≤ ENNReal.ofReal D ∧
    driftTensorNorm P.dist (h/4) U.G ≤ ENNReal.ofReal D ∧
    driftTensorNorm P.dist (h/4) U'.G ≤ ENNReal.ofReal D ∧
    driftTensorNorm P.dist (h/4) (U'.F - U.F) ≤ ENNReal.ofReal D ∧
    driftTensorNorm P.dist (h/4) (U'.G - U.G) ≤ ENNReal.ofReal D := by
  intro V U U' D
  have hFold (t : ℝ) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
      (V t).F I w = driftFoldTensor P (T.F 0) I w + t * driftFoldTensor P (T.F 1) I w := by
    simpa only [V, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
      using DriftMapOneStepBounds.fold_eval_F hh hT P t I w
  have hF (t : ℝ) : (V t).F = (U.mix U' t).F := by
    funext I w
    change (V t).F I w = (1-t) * (V 0).F I w + t * (V 1).F I w
    rw [hFold, hFold, hFold]
    ring
  have hG (t : ℝ) : (V t).G = (U.mix U' t).G := by
    funext I w
    change driftFoldTensor P T.G I w = (1-t) * driftFoldTensor P T.G I w +
      t * driftFoldTensor P T.G I w
    ring
  have hFm (t : ℝ) (I : Fin 4 → X) :
      ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (V t).F I w = A w := by
    obtain ⟨A, hA⟩ := fold_tensor_multilinear P hh (hT.2.1 0) I
    obtain ⟨A', hA'⟩ := fold_tensor_multilinear P hh (hT.2.1 1) I
    exact ⟨A + t • A', fun w => by rw [hFold, hA, hA']; rfl⟩
  have hGm (t : ℝ) (I : Fin 6 → X) :
      ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (V t).G I w = A w :=
    fold_tensor_multilinear P hh hT.2.2 I
  have hB' : 0 ≤ 2*B := by positivity
  have hEnd (t : ℝ) (ht : |t| ≤ 1) :=
    eval_local_tensor_bounds_signed T hB ht hT hN
  have hNorm (t : ℝ) (ht : |t| ≤ 1) :=
    folded_higher_bounds P hh hB' (T.eval t) (hEnd t ht).2.2.1
      ((hEnd t ht).2.2.2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have h₀ := hNorm 0 (by norm_num)
  have h₁ := hNorm 1 (by norm_num)
  let R := 2*B*foldLineFactor h
  have hR : 0 ≤ R := mul_nonneg hB' (zero_le_one.trans (foldLineFactor_ge_one h))
  have hRD : R + R ≤ D := by dsimp only [R, D]; ring_nf; linarith
  have hRD' : ENNReal.ofReal R ≤ ENNReal.ofReal D :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hF, hG, hFm, hGm, h₀.1.trans hRD', h₁.1.trans hRD',
    h₀.2.trans hRD', h₁.2.trans hRD', ?_, ?_⟩
  · exact (tensor_norm_sub_le P.dist (h/4) U'.F U.F hR hR h₁.1 h₀.1).trans
      (ENNReal.ofReal_le_ofReal hRD)
  · exact (tensor_norm_sub_le P.dist (h/4) U'.G U.G hR hR h₁.2 h₀.2).trans
      (ENNReal.ofReal_le_ofReal hRD)

private theorem schur_entry_bound {d m : ℕ} {Y : Type} (dist : Y → Y → ℝ)
    (hn : ∀ x y, 0 ≤ dist x y) (hsym : ∀ x y, dist x y = dist y x)
    (hself : ∀ x, dist x x = 0) {a c M : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hM : 0 ≤ M)
    (S : ℝ → Y → Y → ℝ) (u : ℝ) (I : Fin m → Y) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hs : ∀ x y, ContDiffAt ℝ 4 (fun t => S t x y) u)
    (hb : ∀ j ≤ 4, ∀ x y,
      |iteratedDeriv j (fun t => S t x y) u| ≤ M * Real.exp (-a * dist x y)) :
    let f (t : ℝ) := if h : m = 2 then
      S t (I ⟨0, by omega⟩) (I ⟨1, by omega⟩) *
        inner ℝ (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) else 0
    ContDiffAt ℝ 4 f u ∧ ∀ j ≤ 4,
      Real.exp (c * ⨆ i, ⨆ l, dist (I i) (I l)) * |iteratedDeriv j f u| ≤ M := by
  intro f
  by_cases hm : m = 2
  · subst m
    have he : f = fun t => S t (I 0) (I 1) * inner ℝ (w 0) (w 1) := rfl
    rw [he]
    refine ⟨(hs _ _).mul contDiffAt_const, fun j hj => ?_⟩
    rw [iteratedDeriv_mul_const_field, abs_mul]
    have hinner : |inner ℝ (w 0) (w 1)| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans
        (by simpa only [one_mul] using
          mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one)
    have hD : (⨆ i, ⨆ l, dist (I i) (I l)) ≤ dist (I 0) (I 1) := by
      apply ciSup_le
      intro i
      apply ciSup_le
      intro l
      fin_cases i <;> fin_cases l <;> simp [hself, hn, hsym (I 1) (I 0)]
    calc
      _ ≤ Real.exp (a * dist (I 0) (I 1)) *
          (M * Real.exp (-a * dist (I 0) (I 1)) * 1) := by
        apply mul_le_mul
        · apply Real.exp_le_exp.mpr
          exact (mul_le_mul_of_nonneg_left hD hc).trans
            (mul_le_mul_of_nonneg_right hca (hn _ _))
        · exact mul_le_mul (hb j hj _ _) hinner (abs_nonneg _) (by positivity)
        · positivity
        · positivity
      _ = M := by rw [mul_one, ← mul_left_comm, ← Real.exp_add]; simp
  · have he : f = 0 := by funext t; simp [f, hm]
    rw [he]
    refine ⟨contDiffAt_const, fun j hj => ?_⟩
    simp [hM]

private theorem assemble_time_entry {d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Qm : Matrix Y X ℝ) (V : ℝ → DriftTensors d X)
    (dist : Y → Y → ℝ) (hn : ∀ x y, 0 ≤ dist x y)
    (hsym : ∀ x y, dist x y = dist y x) (hself : ∀ x, dist x x = 0)
    {u a c M J : ℝ} (hu : |u| ≤ 1) (hc : 0 ≤ c) (hca : c ≤ a)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (hMJ : M ≤ J)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Y) (w : Fin m → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hrow : ∀ y, (∑ x, Qm y x) ≠ 0)
    (hlocal : ∀ᶠ t in 𝓝 u,
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (V t).F I w = A w) ∧
      (∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (V t).G I w = A w) ∧
      ((Matrix.of (V t).K + Qmᵀ * Qm)⁻¹ : Matrix X X ℝ).PosSemidef) :
    let S (t : ℝ) : Matrix Y Y ℝ :=
      1 - Qm * (Matrix.of (V t).K + Qmᵀ * Qm)⁻¹ * Qmᵀ
    let D₁ (t : ℝ) := (driftFiniteCorrections Qm (V t) m).1 I w
    let D₂ (t : ℝ) := (driftFiniteCorrections Qm (V t) m).2 I w
    let W := Real.exp (c * ⨆ i, ⨆ l, dist (I i) (I l))
    (∀ x y, ContDiffAt ℝ 4 (fun t => S t x y) u) →
    (∀ j ≤ 4, ∀ x y,
      |iteratedDeriv j (fun t => S t x y) u| ≤ M * Real.exp (-a * dist x y)) →
    (ContDiffAt ℝ 4 D₁ u ∧ ∀ j ≤ 4, W * |iteratedDeriv j D₁ u| ≤ J) →
    (ContDiffAt ℝ 4 D₂ u ∧ ∀ j ≤ 4, W * |iteratedDeriv j D₂ u| ≤ J) →
    let f (t : ℝ) := driftFiniteMap Qm (V t) t m I w
    ContDiffAt ℝ 4 f u ∧ ∀ j ≤ 4, W * |iteratedDeriv j f u| ≤ (1 + 4 * 2^4) * J := by
  intro S D₁ D₂ W hs hb h₁ h₂ f
  let S' (t : ℝ) := if h : m = 2 then
    S t (I ⟨0, by omega⟩) (I ⟨1, by omega⟩) *
      inner ℝ (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) else 0
  have hS' := schur_entry_bound dist hn hsym hself hc hca hM S u I w hw hs hb
  have he := finite_time_map_entry Qm V u I w hrow hlocal
  have hs' : ContDiffAt ℝ (4 : ℕ) S' u := by exact_mod_cast hS'.1
  have hd₁ : ContDiffAt ℝ (4 : ℕ) D₁ u := by exact_mod_cast h₁.1
  have hd₂ : ContDiffAt ℝ (4 : ℕ) D₂ u := by exact_mod_cast h₂.1
  have H := weighted_time_map_entry dist I w (f := f) (S := S') (A := D₁) (H := D₂)
    (n := 4) (a := c) (B := J) hJ hu hm he hs' hd₁ hd₂
    (fun j hj => (hS'.2 j hj).trans hMJ) h₁.2 h₂.2
  exact_mod_cast H

theorem finite_time_map_bounds {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε cs A B : ℝ} (hh : 0 < h) (hcs : 0 < cs)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hscale : cs / (4 * L) < h / 4)
    (hscale' : cs / 4 * 6 ≤ h / 4 * L)
    (hscalar : ∀ κ, IsDriftScalar F h ε κ →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol κ p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance κ C ∧
      ∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-(cs / L) * euclNorm (y - x))) :
    ∃ J : ℝ, 0 < J ∧
      ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      driftSeriesNorm h T ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B →
      ∀ (u : ℝ), |u| ≤ 1 →
      (∀ᶠ t in 𝓝 u, ∃ κ, (T.eval t).K = convKer κ ∧ IsDriftScalar F h ε κ) →
      ∀ (s : ℕ) [NeZero s], ∀ q, q = 1 ∨ q = 3 ∨ q = 5 →
      ∀ (I : Fin (q+1) → Site s s) (w : Fin (q+1) → Amb d),
      let f (t : ℝ) := driftSquareMap φ L s (T.eval t) t (q+1) I w
      let P := Periods.square s s
      ContDiffAt ℝ 4 f u ∧
      (∀ j ≤ 4, (∀ i, ‖w i‖ ≤ 1) →
        Real.exp (cs/4/18/2 * ⨆ i, ⨆ l, P.dist (I i) (I l)) * |iteratedDeriv j f u| ≤ J) ∧
      ∀ j ≤ 4, Real.exp (cs/4/18/2 * ⨆ i, ⨆ l, P.dist (I i) (I l)) *
        |iteratedDeriv j f u| ≤ directionFactor w * J := by
  classical
  obtain ⟨M, hM, hscalarJet⟩ :=
    finite_time_scalar_bounds (d := d) hg hh hcs hA hB hscale hscalar 4
  let g := ordinaryGrid φ L
  let a := cs/4
  let c := a/18/2
  let D := 1 + 4 * B * foldLineFactor h
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hca : c ≤ a := by dsimp [c]; linarith
  have hfactor : 0 ≤ foldLineFactor h := zero_le_one.trans (foldLineFactor_ge_one h)
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith [mul_nonneg (show 0 ≤ 4*B by positivity) hfactor]
  let H (m : ℕ) := correctionBudget g d m 4 a D M
  have hH (m : ℕ) : 0 < H m :=
    correction_budget_pos _ _ _ _ _ _ _ (zero_le_one.trans hM)
  let J₀ := 1 + M + (H 2 + H 4 + H 6) * D^4
  have hJ₀ : 1+M ≤ J₀ := by
    exact le_add_of_nonneg_right (mul_nonneg
      (add_nonneg (add_nonneg (hH 2).le (hH 4).le) (hH 6).le)
      (pow_nonneg (zero_le_one.trans hD) 4))
  have hJ : 0 < J₀ := (show 0 < 1+M by linarith).trans_le hJ₀
  refine ⟨(1 + 4 * 2^4) * J₀, by positivity, ?_⟩
  intro T hT hN u hu hlocal s _ q hq I w
  let P := Periods.square (L*s) (L*s)
  let Q := Periods.square s s
  let Qm := driftAverageMatrix g P Q
  let V (t : ℝ) := (T.eval t).fold P
  let C (t : ℝ) := (Matrix.of (V t).K + Qmᵀ * Qm)⁻¹
  let R (t : ℝ) := C t * Qmᵀ
  let S (t : ℝ) := (1 - Qm * R t : Matrix _ _ ℝ)
  have hco := ObsFold.square_coarse φ L s
  obtain ⟨hPSD, hsC, hsR, hsS, hbC, hbR, hbS⟩ := hscalarJet T hT hN u hu hlocal s
  obtain ⟨hF, hG, hFm, hGm, hbF, hbF', hbG, hbG', hFd, hGd⟩ :=
    folded_higher_path hh hB T hT hN P
  have hum : u ∈ Icc (-1 : ℝ) 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    exact ⟨h₁, by linarith⟩
  have hscale'' : a*6 ≤ h/4*g.side := hscale'
  have hm : q+1 = 2 ∨ q+1 = 4 ∨ q+1 = 6 := by omega
  have hq' : q+1 ≤ 6 := by omega
  have hbudget : H (q+1) * D^4 ≤ J₀ := by
    have hh' : H (q+1) ≤ H 2 + H 4 + H 6 := by
      rcases hm with h | h | h <;> rw [h] <;> linarith [hH 2, hH 4, hH 6]
    dsimp only [J₀]
    linarith [mul_le_mul_of_nonneg_right hh' (pow_nonneg (zero_le_one.trans hD) 4)]
  have hrow (y : Site s s) : (∑ x, Qm y x) ≠ 0 := by
    rw [DriftPlaneMap.average_matrix_row_sum hg]
    exact one_ne_zero
  have hunit (v : Fin (q+1) → Amb d) (hv : ∀ i, ‖v i‖ ≤ 1) :
      let f (t : ℝ) := driftSquareMap φ L s (T.eval t) t (q+1) I v
      ContDiffAt ℝ 4 f u ∧ ∀ j ≤ 4,
        Real.exp (c * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
          |iteratedDeriv j f u| ≤ (1 + 4 * 2^4) * J₀ := by
    intro f
    let D₁ (t : ℝ) := (driftFiniteCorrections Qm (V t) (q+1)).1 I v
    let D₂ (t : ℝ) := (driftFiniteCorrections Qm (V t) (q+1)).2 I v
    have hcorr (p : Fin 2) :=
      time_correction_entry_estimate hg P Q hco hq' (V 0) (V 1) V hF hG
        ha (show 0 ≤ h/4 by positivity) (zero_le_one.trans hD) hM
        (zero_le_one.trans hD) hscale'' hbF hbF' hbG hbG' hFd hGd u hum
        (fun t I => hF t ▸ hFm t I) (fun t I => hG t ▸ hGm t I) I v hv p
        hPSD hsC hsR
        (fun j hj x y k l => (hbC j hj x y k l).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)))
        (fun j hj x y k => (hbR j hj x y k).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)))
    have hD₁ : ContDiffAt ℝ 4 D₁ u ∧ ∀ j ≤ 4,
        Real.exp (c * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
          |iteratedDeriv j D₁ u| ≤ H (q+1)*D^j := by
      simpa only [ite_true, eq_self, D₁, Qm, g, c, H, Nat.cast_ofNat] using hcorr 0
    have hD₂ : ContDiffAt ℝ 4 D₂ u ∧ ∀ j ≤ 4,
        Real.exp (c * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
          |iteratedDeriv j D₂ u| ≤ H (q+1)*D^j := by
      simpa only [ite_false, show (1 : Fin 2) ≠ 0 by decide,
        D₂, Qm, g, c, H, Nat.cast_ofNat] using hcorr 1
    obtain ⟨_,_,hmetric⟩ := TorusSiteDist.proof
    have hbound (j : ℕ) (hj : j ≤ 4) : H (q+1)*D^j ≤ J₀ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hj) (hH _).le).trans hbudget
    refine assemble_time_entry Qm V Q.dist (hmetric _ Q).nonneg (hmetric _ Q).symm
      (hmetric _ Q).self hu hc.le hca (show 0 ≤ 1+M by linarith) hJ.le hJ₀ hm I v hv hrow
      (hPSD.mono fun t ht => ⟨hFm t, hGm t, ht⟩) ?_ ?_
      ⟨hD₁.1, fun j hj => (hD₁.2 j hj).trans (hbound j hj)⟩
      ⟨hD₂.1, fun j hj => (hD₂.2 j hj).trans (hbound j hj)⟩
    · intro x y
      simpa only [Qm, V, g, P, Q, Matrix.mul_assoc, Nat.cast_ofNat] using hsS x y
    · intro j hj x y
      simpa only [Qm, V, g, P, Q, a, Matrix.mul_assoc] using hbS j hj x y
  have he : (fun t => driftSquareMap φ L s (T.eval t) t (q+1) I w) =
      fun t => directionFactor w *
        driftSquareMap φ L s (T.eval t) t (q+1) I (normalizedDirections w) := by
    funext t
    exact derivative_normalization _ I w
  have hnorm := hunit (normalizedDirections w) (normalizedDirections_norm w)
  refine ⟨by rw [he]; exact contDiffAt_const.mul hnorm.1,
    fun j hj hw => (hunit w hw).2 j hj, fun j hj => ?_⟩
  rw [he, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (directionFactor_pos w)]
  rw [← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hnorm.2 j hj) (directionFactor_pos w).le

end SigmaModel.DriftFoldingJets
