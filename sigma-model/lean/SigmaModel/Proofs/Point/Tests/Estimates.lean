module

public import SigmaModel.Proofs.Point.Tests.Local
public import SigmaModel.Proofs.Point.Tests.Geometry
public import SigmaModel.Proofs.Model.Closable.Core

/-! L7363–L7367 and L7383: normalise centred angle tests and transfer
their estimates to the local-cylinder representation. -/

public section

open MeasureTheory

namespace SigmaModel.RangeTests

open FormCalc

noncomputable section

variable {n R ℓ : ℕ}

/-- The uncentred chord commutes with period reduction because all reads use lifted offsets. -/
theorem raw_project (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ) (o v : Site 0 0)
    (q : Config (Site R R) n) :
    massAngleRaw y α o v (ambient (q ∘ toTorus R)) =
      massAngleRaw y α (toTorus R o) (toTorus R v) (ambient q) := by
  unfold massAngleRaw
  congr 2
  · funext d
    change (q (toTorus R (mobSite o d)) : Amb n) = _
    rw [project_mobSite]
    rfl
  · funext d
    change (q (toTorus R (mobSite (o + v) d)) : Amb n) = _
    rw [project_mobSite, InitialSquare.toTorus_add]
    rfl

theorem project_long (ℓ m : ℕ) :
    toTorus R (massAngleLong (R := 0) ℓ m) = massAngleLong ℓ m := by
  have hc (i : ℕ) : coordInt (i : ZMod 0) = (i : ℤ) := rfl
  have h0 : coordInt 0 = 0 := rfl
  simp only [massAngleLong, toTorus, hc, h0, Int.cast_natCast, Int.cast_zero]

theorem project_across (ℓ : ℕ) :
    toTorus R (massAngleAcross (R := 0) ℓ) = massAngleAcross ℓ := by
  have hc (i : ℕ) : coordInt (i : ZMod 0) = (i : ℤ) := rfl
  have h0 : coordInt 0 = 0 := rfl
  simp only [massAngleAcross, toTorus, hc, h0, Int.cast_natCast, Int.cast_zero]

theorem project_zero : toTorus R (0 : Site 0 0) = 0 := by
  change ((coordInt 0 : ZMod R), (coordInt 0 : ZMod R)) = (0, 0)
  rw [show coordInt 0 = 0 from rfl]
  simp

variable (y : (MobOffset ℓ → Amb n) → Amb n)
variable (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (α k : ℝ)

def centredLocal (μ : Measure (Config (Site R R) n)) (o v : Site R R) :
    LocalFun (Site R R) n :=
  angleLocal y hy α k (∫ η, massAngleRaw y α o v (ambient η) ∂μ) o v

theorem centredLocal_val (μ : Measure (Config (Site R R) n)) (o v : Site R R)
    (q : Config (Site R R) n) :
    (centredLocal y hy α k μ o v).val q =
      (↑(k * massAngleCentred μ y α o v (ambient q)) : ℂ) := by
  unfold centredLocal massAngleCentred
  rw [angleLocal_val]

theorem centredLocal_sites (μ : Measure (Config (Site R R) n)) (o v : Site R R) :
    (centredLocal y hy α k μ o v).sites = massAngleSupport o v ℓ := by
  unfold centredLocal
  rw [angleLocal_sites]

theorem centredLocal_project (μ : Measure (Config (Site R R) n)) (o v : Site 0 0)
    (q : Config (Site R R) n) :
    (centredLocal y hy α k μ (toTorus R o) (toTorus R v)).val q =
      (angleLocal y hy α k 0 o v).val (q ∘ toTorus R) -
        ∫ η, (angleLocal y hy α k 0 o v).val (η ∘ toTorus R) ∂μ := by
  simp only [centredLocal_val, angleLocal_val, sub_zero, raw_project]
  unfold massAngleCentred
  push_cast
  rw [integral_const_mul, integral_complex_ofReal]
  ring

variable [NeZero R] {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]

theorem centredLocal_class (o v : Site R R) :
    funCls μ (centredLocal y hy α k μ o v).val =
      (k : ℂ) • funCls μ (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ)) := by
  rw [show (centredLocal y hy α k μ o v).val = _ from
    funext (centredLocal_val y hy α k μ o v)]
  exact scalar_class_scale (MassAngleMoments.smooth_centred hy α o v μ) k

theorem centredLocal_norm (o v : Site R R) :
    (∫ q, ‖(centredLocal y hy α k μ o v).val q‖ ^ 2 ∂μ) =
      ‖funCls μ (centredLocal y hy α k μ o v).val‖ ^ 2 := by
  have hH := (MassAngleMoments.smooth_centred hy α o v μ)
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u => (↑(k * massAngleCentred μ y α o v u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hH)
  rw [show (centredLocal y hy α k μ o v).val = _ from
    funext (centredLocal_val y hy α k μ o v)]
  exact (scalar_class_norm_sq (μ := μ) hs).symm

theorem centredLocal_energy (o v : Site R R) :
    (∫ q, ∑ x, ‖(centredLocal y hy α k μ o v).grad q x‖ ^ 2 ∂μ) =
      k ^ 2 * ‖cls μ (massDifferential (massAngleCentred μ y α o v))‖ ^ 2 := by
  unfold centredLocal
  exact angle_energy y hy α k o v μ

theorem energy_add (F G : LocalFun (Site R R) n) :
    (∫ q, ∑ x, (‖F.grad q x‖ ^ 2 + ‖G.grad q x‖ ^ 2) ∂μ) =
      (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂μ) + ∫ q, ∑ x, ‖G.grad q x‖ ^ 2 ∂μ := by
  simp_rw [Finset.sum_add_distrib]
  apply integral_add <;> exact (continuous_finsetSum _ fun x _ =>
    (ModelClosable.continuous_grad _ x).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem norm_bound {D : ℝ} (hk : 0 ≤ k) (hkD : k * D ≤ 1)
    (o v : Site R R)
    (hD : ‖funCls μ (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ))‖ ≤ D) :
    (∫ q, ‖(centredLocal y hy α k μ o v).val q‖ ^ 2 ∂μ) ≤ 1 := by
  rw [centredLocal_norm, centredLocal_class, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hk]
  have hh := (mul_le_mul_of_nonneg_left hD hk).trans hkD
  nlinarith [mul_nonneg hk (norm_nonneg (funCls μ
    (fun q => (massAngleCentred μ y α o v (ambient q) : ℂ))))]

private theorem grad_bound {β D : ℝ} {h : ℕ} (hh : 1 ≤ h) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hk : 0 ≤ k) (hkD : k * D ≤ 1) (o v : Site R R)
    (hD : ‖cls μ (massDifferential (massAngleCentred μ y α o v))‖ ≤
      D * Real.sqrt β / (ℓ * Real.sqrt h)) :
    (∫ q, ∑ x, ‖(centredLocal y hy α k μ o v).grad q x‖ ^ 2 ∂μ) ≤ β / (ℓ : ℝ)^2 := by
  have hh' : 1 ≤ Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hbound : k * ‖cls μ (massDifferential (massAngleCentred μ y α o v))‖ ≤
      Real.sqrt β / ℓ := calc
    _ ≤ k * (D * Real.sqrt β / (ℓ * Real.sqrt h)) :=
      mul_le_mul_of_nonneg_left hD hk
    _ = (k * D) * (Real.sqrt β / (ℓ * Real.sqrt h)) := by ring
    _ ≤ 1 * (Real.sqrt β / (ℓ * Real.sqrt h)) :=
      mul_le_mul_of_nonneg_right hkD (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hl
        (le_mul_of_one_le_right hl.le hh')
  rw [centredLocal_energy, ← mul_pow, ← Real.sq_sqrt hβ.le, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) hbound 2

/-- The fixed normalisation controls both cylinders, including the translated test. -/
theorem normalised_bounds {β D : ℝ} {h : ℕ} (hh : 1 ≤ h) (hℓ : 0 < ℓ)
    (hβ : 0 < β) (hD : 0 < D) (hk : 0 ≤ k) (hkD : k * (2 * D) ≤ 1)
    (o v : Site R R)
    (hN : MassAngleNorms β D ℓ h o v
      (massAngleCentred (torusLaw β R R n) y α o v)
      (massAngleCentred (torusLaw β R R n) y α (o + massAngleAcross ℓ) v))
    (hn : 3 ≤ n) :
    let μ := torusLaw β R R n
    let F := centredLocal y hy α k μ o v
    let G := centredLocal y hy α k μ (o + massAngleAcross ℓ) v
    (∀ q, (F.val q).im = 0 ∧ (G.val q).im = 0) ∧
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      F.val (rotConfig g q) = F.val q ∧ G.val (rotConfig g q) = G.val q) ∧
    (∫ q, ‖F.val q‖ ^ 2 ∂μ) ≤ 1 ∧ (∫ q, ‖G.val q‖ ^ 2 ∂μ) ≤ 1 ∧
    (∫ q, ∑ x, (‖F.grad q x‖ ^ 2 + ‖G.grad q x‖ ^ 2) ∂μ) ≤
      2 * β / (ℓ : ℝ)^2 := by
  dsimp only
  let μ := torusLaw β R R n
  let F := massAngleCentred μ y α o v
  let G := massAngleCentred μ y α (o + massAngleAcross ℓ) v
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨_, _, hinv, _, _, _, _, _, hf, hdf, hdg, hdiff⟩ := hN
  let f := funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
  let g := funCls (𝕜 := ℂ) μ (fun q => (G (ambient q) : ℂ))
  have hh' : 1 ≤ Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hg : ‖g‖ ≤ 2 * D := calc
    _ = ‖g - f + f‖ := by rw [sub_add_cancel]
    _ ≤ ‖g - f‖ + ‖f‖ := norm_add_le _ _
    _ ≤ D / Real.sqrt h + D := add_le_add hdiff hf
    _ ≤ _ := by linarith [div_le_self hD.le hh']
  have hkD' : k * D ≤ 1 := by nlinarith [mul_nonneg hk hD.le]
  refine ⟨?_, ?_, norm_bound y hy α k hk hkD' o v hf,
    norm_bound y hy α k hk hkD _ v hg, ?_⟩
  · intro q
    simp only [centredLocal_val, Complex.ofReal_im, and_self]
  · intro A q
    obtain ⟨h₁, h₂⟩ := hinv A q
    simp only [Function.comp_apply] at h₁ h₂
    simp only [centredLocal_val, h₁, h₂, and_self]
  · rw [energy_add]
    have h₁ := grad_bound y hy α k hh hℓ hβ hk hkD' o v hdf
    have h₂ := grad_bound y hy α k hh hℓ hβ hk hkD' _ v hdg
    exact (add_le_add h₁ h₂).trans_eq (by ring)

end
end SigmaModel.RangeTests
