module

public import Phi44.Proofs.S8b.Exports.PredictionCrossWave
public import Phi44.Proofs.S8b.Exports.WaveBounds
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.PredictionAlias
import Phi44.Proofs.S8b.Exports.PredictionCoefficientScale
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S1011.Cov.AliasGrid

/-! Bounds on the prediction coefficient at low and high spin momenta
in Proposition 8.22, paper line 2682. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace Classical

private theorem exports_coefficient_cast_invariants {N L P : ℕ} [NeZero N] [NeZero L]
    (e : N = L) (p : TorusSite N) (mass g : ℝ) :
    let q := castSite e p
    (foldMomentum q : TorusSite P) = foldMomentum p ∧ momNorm q = momNorm p ∧
      (sqNorm (torusGibbs L mass g) (wave q)).toReal =
        (sqNorm (torusGibbs N mass g) (wave p)).toReal ∧
      (q ≠ 0 ↔ p ≠ 0) := by
  subst L
  exact ⟨rfl, rfl, rfl, Iff.rfl⟩

/-- The orthogonal projection coefficient has the two bounds needed in
the wavelength recurrence. -/
public theorem exports_prediction_coefficient_bounds (hD : FlowDomain.Stmt)
    (hObs : ObservationPosterior.Stmt) (hChain : LevelLawChain.Stmt)
    (hpw : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g C A : ℝ} (hg : 0 < g) (ho : Odd b)
    (hb : 3 ≤ b) (hEven : Even (levelSide Q b M 0)) {m n : ℕ} (hm : m ≤ n) (hM : m ≤ M)
    (hMom : SubGaussianMoments b Q M C mass g n) (hA : 0 ≤ A)
    (p : TorusSite (levelSide Q b M 0)) :
    let j : TorusSite (levelSide Q b M m) := foldMomentum p
    let μ := levelLaw b Q M mass g m
    let X := (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
    let Y := (sqNorm μ (wave j)).toReal
    let F := predict b Q M mass g (wave p) m
    let c := l2Inner μ (wave j) F / (Y : ℂ)
    MemLp (wave j) 2 μ → MemLp F 2 μ → 0 < Y → Y⁻¹ ≤ A →
      (((b : ℝ) ^ m * momNorm p ≤ 2) → ‖c‖ ≤ 32 * (b : ℝ) ^ m) ∧
      (p ≠ 0 → ‖c‖ ≤ (4 * Real.pi * A) * Real.sqrt X * (((b : ℝ) ^ m * momNorm p)⁻¹) ^ 2) := by
  classical
  intro j μ X Y F c hY hF hY₀ hInv
  let N := levelSide Q b M m
  let s := b ^ m
  let e : levelSide Q b M 0 = s * N := exports_spinSide_eq (depthChain b Q M mass g) m hM
  let q : TorusSite (s * N) := castSite e p
  obtain ⟨he, hnorm, hX, hneq⟩ := exports_coefficient_cast_invariants (P := N) e p mass g
  have hfold : (foldMomentum q : TorusSite N) = j := he
  have hnorm' : momNorm q = momNorm p := hnorm
  have hX' : (sqNorm (torusGibbs (s * N) mass g) (wave q)).toReal = X := hX
  have hneq' : q ≠ 0 ↔ p ≠ 0 := hneq
  obtain ⟨k, hk⟩ := exports_aliasIndex_exists q
  rw [hfold] at hk
  let f := aliasF s (torusMomentum j) k
  let B := 1 - omegaSymbol (torusMomentum p) / 64
  have hw (l : Fin 4 → Fin s) : exportsAliasIndex j l = covariance_aliasIndex j l := by
    funext i
    apply (ZMod.val_injective (s * N))
    rw [covariance_aliasIndex_val]
    have hlt := (covariance_aliasIndex j l i).val_lt
    rw [covariance_aliasIndex_val] at hlt
    exact ZMod.val_natCast_of_lt hlt
  have hsingle (l : Fin 4 → Fin s) (hl : l ≠ k) : exportsAliasIndex j l ≠ q := by
    intro hh
    apply hl
    have H := (hw l).symm.trans (hh.trans hk.symm)
    rw [← covariance_aliasIndexEquiv_apply, ← covariance_aliasIndexEquiv_apply] at H
    exact congrArg Prod.snd ((covariance_aliasIndexEquiv s N).injective H)
  have hsite {V : Type} {μ' : Measure (V → ℝ)} (x : V)
      (hx : (∫⁻ φ, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ') ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (C * Real.sqrt 2)) :
      MemLp (fun φ => φ x) 2 μ' := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact hx.trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply x).aestronglyMeasurable
  have hl (x : TorusSite (levelSide Q b M m)) : MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m) :=
    hsite x ((hMom 2 le_rfl).1 m hm x)
  have hs₀ (x : TorusSite (levelSide Q b M 0)) : MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g) :=
    hsite x ((hMom 2 le_rfl).2 x)
  have hc := exports_predict_wave_pairing hD hObs hg ho m hM hs₀ hl j p
  dsimp only at hc
  rw [Finset.sum_eq_single k (fun l _ hl => ite_eq_right (hsingle l hl)) (fun h => (h (Finset.mem_univ _)).elim),
    ite_eq_left ((hw k).trans hk)] at hc
  have hconj := inner_conj_symm (𝕜 := ℂ) (hF.toLp F) (hY.toLp (wave j))
  rw [exports_l2Inner_toLp hY hF, exports_l2Inner_toLp hF hY] at hconj
  have hc' : ‖c‖ = |f| * B * X / (((s : ℝ)) * Y) := by
    have hB : 0 ≤ B := by dsimp only [B]; linarith only [(exports_omega_bounds p).2.2]
    have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
    change ‖l2Inner μ (wave j) F / (Y : ℂ)‖ = _
    have hn := congrArg (fun z : ℂ => ‖z‖) hconj
    simp only [Complex.norm_conj] at hn
    rw [norm_div, hn]
    change ‖l2Inner μ F (wave j)‖ / _ = _
    rw [hc]
    change ‖((b : ℂ) ^ m)⁻¹ * ((f * B * X : ℝ) : ℂ)‖ / ‖(Y : ℂ)‖ = _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg (show 0 ≤ X from ENNReal.toReal_nonneg),
      abs_of_pos hY₀]
    dsimp only [s]
    simp only [div_eq_mul_inv, mul_inv, Nat.cast_pow]
    ring
  have hω := exports_omega_bounds p
  have hω₀ : 0 ≤ omegaSymbol (torusMomentum p) := (by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm p ^ 2).trans hω.1
  have hB : B ∈ Set.Icc (3 / 4 : ℝ) 1 :=
    ⟨by dsimp only [B]; linarith only [hω.2.2], by dsimp only [B]; linarith only [hω₀]⟩
  have hv := (exports_alias_variance_bounds hChain hpw hg ho hb hm hM hMom j).1
  let T (l : Fin 4 → Fin s) :=
    let u := covariance_aliasIndex j l
    aliasF s (torusMomentum j) l ^ 2 * (1 - omegaSymbol (torusMomentum u) / 64) ^ 2 *
      (sqNorm (torusGibbs (s * N) mass g) (wave u)).toReal
  have hv' : (s : ℝ)⁻¹ ^ 2 * T k ≤ Y :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := T) (fun l _ => by dsimp only [T]; positivity)
      (Finset.mem_univ k)) (sq_nonneg _)).trans hv
  have hωcast : omegaSymbol (torusMomentum q) = omegaSymbol (torusMomentum p) := by
    have eq {P P' : ℕ} [NeZero P] [NeZero P'] (h : P = P') (u : TorusSite P) :
        omegaSymbol (torusMomentum (castSite h u)) = omegaSymbol (torusMomentum u) := by
      subst P'
      rfl
    exact eq e p
  have hvar : ((s : ℝ)⁻¹ * f * B) ^ 2 * X ≤ Y := by
    change (s : ℝ)⁻¹ ^ 2 * (f ^ 2 * (1 - omegaSymbol (torusMomentum (covariance_aliasIndex j k)) / 64) ^ 2 *
      (sqNorm (torusGibbs (s * N) mass g) (wave (covariance_aliasIndex j k))).toReal) ≤ Y at hv'
    rw [hk, hωcast, hX'] at hv'
    simpa only [mul_pow, mul_assoc] using hv'
  have hs : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have h := exports_prediction_coefficient_scale (p := momNorm p) hs ENNReal.toReal_nonneg hY₀ hB hA hvar hInv
  have hf := exports_selected_alias_bounds j k
  dsimp only at hf
  rw [(hw k).trans hk, hnorm'] at hf
  have hcast : (s : ℝ) = (b : ℝ) ^ m := Nat.cast_pow _ _
  rw [hc', ← hcast]
  constructor
  · intro hsmall
    exact h.1 (hf.1 hsmall)
  · intro hp
    have hp₀ := momNorm_pos hp
    have hω' : 0 < omegaSymbol (torusMomentum p) := (by positivity : 0 < 4 / Real.pi ^ 2 * momNorm p ^ 2).trans_le hω.1
    have hir := ENNReal.toReal_mono ENNReal.ofReal_ne_top (exports_wave_infrared hIR (mass := mass) hg hEven hp hω')
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hω'.le)] at hir
    have hinv := inv_anti₀ (by positivity : 0 < 4 / Real.pi ^ 2 * momNorm p ^ 2) hω.1
    have heq : (4 / Real.pi ^ 2 * momNorm p ^ 2)⁻¹ = (Real.pi / (2 * momNorm p)) ^ 2 := by
      field_simp [Real.pi_pos.ne', hp₀.ne']
      norm_num
    rw [heq] at hinv
    have hsqrt := (Real.sqrt_le_sqrt (hir.trans hinv)).trans_eq (Real.sqrt_sq (by positivity))
    exact h.2 hp₀ (hf.2 (hneq'.mpr hp)) hsqrt

end Phi44.Proofs
