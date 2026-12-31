module

public import SigmaModel.Proofs.Compact.Minimum.Implicit
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Vanishing linear forcing at alignment (P2:L1039, L1051).

The area term has zero gradient at the pole, for every b. Consequently the
cubic force estimate can be used on arbitrarily small charts with b increased,
even while differentiating the minimum for the original b.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid}

theorem log_area_zero (T : Config g.X n) :
    HasFDerivAt (fun z : TangentCoords T => ∑ x, Real.log (1 - ‖z x‖ ^ 2))
      (0 : TangentCoords T →L[ℝ] ℝ) 0 := by
  have h (x : g.X) :
      HasFDerivAt (fun z : TangentCoords T => Real.log (1 - ‖z x‖ ^ 2))
        (0 : TangentCoords T →L[ℝ] ℝ) 0 := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun x => Bg.SpinTangent (T x)) x
    have hs : HasFDerivAt (fun z : TangentCoords T => ‖z x‖ ^ 2)
        (0 : TangentCoords T →L[ℝ] ℝ) 0 := by
      simpa [L] using (L.hasFDerivAt (x := (0 : TangentCoords T))).norm_sq
    have h₁ := hs.const_sub 1
    simpa using h₁.log (by simp : (1 : ℝ) - ‖(0 : TangentCoords T) x‖ ^ 2 ≠ 0)
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun x _ => h x)

theorem tangentForce_b_independent (φ : ℝ → ℝ) (b b' : ℝ) (U : Config g.X n → ℝ)
    (V : Config g.Y n) (T : Config g.X n)
    (hs : DifferentiableAt ℝ (g.W φ b' U V (T := T)) 0) :
    fderiv ℝ (g.W φ b U V (T := T)) 0 = fderiv ℝ (g.W φ b' U V (T := T)) 0 := by
  have he : g.W φ b U V (T := T) = fun z =>
      g.W φ b' U V z +
      (1 / (2 * b) - 1 / (2 * b')) * (∑ x, Real.log (1 - ‖z x‖ ^ 2)) := by
    funext z
    unfold Grid.W
    ring
  rw [he]
  have h := (log_area_zero T).const_mul (1 / (2 * b) - 1 / (2 * b'))
  have h' : HasFDerivAt (fun z : TangentCoords T =>
      (1 / (2 * b) - 1 / (2 * b')) * ∑ x, Real.log (1 - ‖z x‖ ^ 2))
      (0 : TangentCoords T →L[ℝ] ℝ) 0 := by
    simpa only [smul_zero] using h
  change fderiv ℝ (g.W φ b' U V + fun z =>
    (1 / (2 * b) - 1 / (2 * b')) * ∑ x, Real.log (1 - ‖z x‖ ^ 2)) 0 = _
  simpa only [add_zero] using (hs.hasFDerivAt.add h').fderiv

theorem normalization_near_pole (e : Sph n) {v : Amb n} (hv : v ≠ 0) :
    ‖hat v - (e : Amb n)‖ ≤ 2 * ‖v - (e : Amb n)‖ := by
  have he : ‖hat v - v‖ = |1 - ‖v‖| := by
    rw [show hat v - v = (‖v‖⁻¹ - 1) • v by rw [hat, sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  calc
    _ = ‖(hat v - v) + (v - (e : Amb n))‖ := by congr 1; abel
    _ ≤ ‖hat v - v‖ + ‖v - (e : Amb n)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [he]
      have h := abs_norm_sub_norm_le (e : Amb n) v
      rw [norm_unitSpin e, norm_sub_rev] at h
      linarith

theorem parameterSpin_near_constant (τ : ℝ) (e : Sph n)
    (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) (Y : g.Y) :
    ‖(parameterSpin g τ p hp Y : Amb n) - (e : Amb n)‖ ≤
      2 * n * ‖p - flattenArray (fun _ : g.Y => (e : Amb n))‖ := by
  have h := normalization_near_pole e (parameter_nonzero g τ p hp Y)
  change ‖(parameterSpin g τ p hp Y : Amb n) - (e : Amb n)‖ ≤ _ at h
  apply h.trans
  have he : ambientArray p Y - (e : Amb n) =
      ambientArray (p - flattenArray (fun _ : g.Y => (e : Amb n))) Y := by
    rw [map_sub, Pi.sub_apply, ambient_flatten]
  rw [he]
  have := ambientArray_norm_le (p - flattenArray (fun _ : g.Y => (e : Amb n))) Y
  linarith

theorem parameterSpin_chord_bound (τ : ℝ) (e : Sph n)
    (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) (f : Bond g.coarse) :
    chord (parameterSpin g τ p hp) f ≤
      4 * n * ‖p - flattenArray (fun _ : g.Y => (e : Amb n))‖ := by
  unfold chord
  have h₁ := parameterSpin_near_constant τ e p hp f.1
  have h₂ := parameterSpin_near_constant τ e p hp f.tip
  calc
    _ = ‖((parameterSpin g τ p hp f.1 : Amb n) - (e : Amb n)) -
        ((parameterSpin g τ p hp f.tip : Amb n) - (e : Amb n))‖ := by abel_nf
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

variable {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

/-- The cubic force at the pole does not require the original b to satisfy
the temperature bound for the smaller chart. -/
theorem force_zero_bound (F : FamilyData g φ b τ I r E) (P : ParameterSetup g φ τ r I)
    (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) (b' D : ℝ) (hD : 0 ≤ D)
    (hsmall : ∀ T : Config g.X n, (∀ x, (T x : Amb n) =
      g.T φ I.K (parameterSpin g τ p hp) x) →
      ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
        |fderiv ℝ (g.W φ b' I.U (parameterSpin g τ p hp)) 0 (Pi.single x v)| ≤ D) :
    ‖jointForce g φ I.K I.U b (0, p)‖ ≤ D := by
  let V := parameterSpin g τ p hp
  let C := F.core V (parameterSpin_mem g τ p hp)
  have hz : (0 : FineArray g n) ∈ Metric.closedBall 0 (2 * r) := by
    simp [Metric.mem_closedBall, P.r_pos.le]
  obtain ⟨J, hV, hT⟩ := family_jointPoint F P 0 p hp hz
  have ht : ∀ x, pole g φ I.K p x = (C.T x : Amb n) := by
    intro x
    rw [← hT, ← J.pole_eq x]
  have hsmall' (x : g.X) (v : Bg.SpinTangent (C.T x)) (hv : ‖v‖ ≤ 1) :
      |fderiv ℝ (g.W φ b' I.U V) 0 (Pi.single x v)| ≤ D :=
    hsmall C.T C.pole_eq x v hv
  have hs (bb : ℝ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g.W φ bb I.U V (T := C.T)) 0 := by
    obtain ⟨q, hq, hc, hm⟩ := (P.domain V (parameterSpin_mem g τ p hp)).2
      C.T C.pole_eq 0 (fun _ => by simp; linarith [P.τ_pos])
    apply tangentEnergy_smooth g φ bb τ I.U V C.T P.energy_smooth 0
      (fun _ => by simp) q hq
    · intro e
      exact (hc e).trans (by linarith [P.τ_pos])
    · intro Y he
      have h := hm Y
      norm_num [he] at h
  rw [jointForce_eq_fixed g φ I b p V C.T (parameterSpin_eq g τ p hp) ht 0
    (fun _ => by simp) ((J.smooth g τ b P.τ_small P.energy_smooth).differentiableAt (by simp))]
  apply fixedForce_bound C.T _ hD ((hs b).of_le (by simp))
  intro x v hv
  rw [tangentForce_b_independent φ b b' I.U V C.T ((hs b').differentiableAt (by simp))]
  exact hsmall' x v hv

end

end SigmaModel.CompactMinimumTools

