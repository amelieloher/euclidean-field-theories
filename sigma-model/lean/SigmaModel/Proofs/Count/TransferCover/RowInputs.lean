module

public import SigmaModel.Proofs.Count.TransferCover.RowBudget
public import SigmaModel.Proofs.Count.TransferCover.RawAffine
public import SigmaModel.Proofs.Count.TransferCover.RegularNorm
public import SigmaModel.Proofs.Count.TransferCover.EnergyComparison
public import SigmaModel.Proofs.Count.TransferCover.PolyDifference
public import SigmaModel.Proofs.Count.TransferCover.StrengthPowers

/-! Uniform component rows from regularity, coefficient and root bounds (L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ}

structure RowInputs (R : Restoration ℂ n) (σ : ℕ → ℕ → ℝ) (A : ℝ) : Prop where
  scale : 0 < R.u
  invScale : (R.u ^ 2)⁻¹ ≤ A
  rawLocal : R.raw.IsLocal Periods.plane 8 R.u
  rawNorm : CountRemainder.smoothNorm Periods.plane 7 R.M R.u 32 R.raw ≤ ENNReal.ofReal A
  energyLocal : R.energyRaw.IsLocal Periods.plane 8 R.u
  energySlope : ∀ μ Y, (Summable fun k : PlaneKey =>
    ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2)‖) ≤ A
  root : ∀ e, (Summable fun f => ‖rootRow R e f‖) ∧ (∑' f, ‖rootRow R e f‖) ≤ A
  coef : CoefBound R.poly σ A
  strength : ‖R.strength‖ ≤ A
  strengthLower : A⁻¹ ≤ ‖R.strength‖
  c₀ : |R.geom.c₀| ≤ A
  dStar : |R.geom.dStar * R.u| ≤ A

structure RowPairInputs (R S : Restoration ℂ n) (σ : ℕ → ℕ → ℝ) (t : ℝ) : Prop where
  pole : R.e = S.e
  direction : R.v = S.v
  sym : R.sym = S.sym
  scale : R.u = S.u
  size : R.M = S.M
  oldStrength : R.b = S.b
  c₀ : R.geom.c₀ = S.geom.c₀
  dStar : R.geom.dStar = S.geom.dStar
  rStar : R.geom.rStar = S.geom.rStar
  raw : CountRemainder.smoothNorm Periods.plane 7 R.M R.u 32 (R.raw - S.raw) ≤ ENNReal.ofReal t
  root : ∀ e, (∑' f, ‖rootRow R e f - rootRow S e f‖) ≤ t
  coef : CoefBound (R.poly - S.poly) σ t
  strength : ‖R.strength - S.strength‖ ≤ t

theorem RowPairInputs.frame_eq {R S : Restoration ℂ n} {σ t}
    (h : RowPairInputs R S σ t) :
    ∀ (d : ℝ), tilt R.frame d = tilt S.frame d := by
  intro d
  apply Subtype.ext
  simp only [tilt, h.pole, h.direction]

theorem affine_line_smooth (R : Restoration ℂ n) (F : TermFamily ℂ n Lattice)
    (hF : F.IsLocal Periods.plane 8 R.u) (hu : 0 < R.u)
    (μ : Fin 2) (Y : Lattice) (k : PlaneKey) :
    ContDiffAt ℝ 2
      (fun t : ℝ => F Y k.1 k.2 (fun x => tilt R.frame (t * (x μ - Y μ : ℤ)))) 0 := by
  apply (RawBulkTests.angleLine_contDiffAt R.frame _
    (hF.smooth Y k.1 k.2 _ (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * R.u by positivity)) 1)).of_le
  norm_num

theorem RowInputs.raw_slope {R : Restoration ℂ n} {σ A}
    (h : RowInputs R σ A) (hA : 1 ≤ A) (μ : Fin 2) (Y : Lattice) :
    (Summable fun k : PlaneKey => ‖R.testSlope μ Y (R.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testSlope μ Y (R.raw Y k.1 k.2)‖) ≤ A ^ 2 := by
  have hrot (P E) (D : Fin 1 → Lattice → Skew n) :=
    (h.rawLocal.smooth Y P E (fun _ => tilt R.frame 0) (by
      intro e he
      simpa [Periods.diff] using (show 0 < 4 * R.u from mul_pos (by norm_num) h.scale)) 1 D).of_le
      (show (2 : WithTop ℕ∞) ≤ 8 by norm_num)
  obtain ⟨hs, hb⟩ := raw_affine_sum_le R.frame R.raw Y μ (by norm_num) h.scale
    (by norm_num) (by linarith) hrot h.rawNorm
  refine ⟨hs, hb.trans ?_⟩
  rw [div_eq_mul_inv, pow_two A]
  exact mul_le_mul_of_nonneg_left h.invScale (by linarith)

/-- All five strength prefactors are controlled by the same absolute bound. -/
theorem RowInputs.prefactor {R : Restoration ℂ n} {σ A}
    (h : RowInputs R σ A) (hA : 1 ≤ A) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ‖R.strength ^ ((p.2 : ℤ) - p.1)‖ ≤ A := by
  have hA0 : 0 < A := by linarith
  have hh := (polyOrders_strength_bound p hp R.strength R.strength A⁻¹ A
    (inv_pos.mpr hA0) h.strengthLower h.strengthLower h.strength h.strength).1
  rw [inv_inv, max_eq_right hA, max_self] at hh
  exact hh

theorem RowInputs.poly_budget {R : Restoration ℂ n} {σ A}
    (h : RowInputs R σ A) (hA : 1 ≤ A) (Y : Lattice) (V : Config Lattice n) :
    (Summable fun k : PlaneKey => ‖R.polyRaw R.strength Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey, ‖R.polyRaw R.strength Y k.1 k.2 V‖) ≤ 10 * A ^ 2 := by
  let S : Restoration ℂ n := { R with poly := 0 }
  have hS : CoefBound S.poly σ A := by
    intro p hp
    exact ⟨(h.coef p hp).1, fun F => by simp [S]; linarith⟩
  have hD : CoefBound (R.poly - S.poly) σ A := by simpa [S] using h.coef
  obtain ⟨hs, hb⟩ := polyRaw_sub_sum_le R S rfl h.coef hS hD
    R.strength R.strength Y V
  have he (k : PlaneKey) : S.polyRaw R.strength Y k.1 k.2 V = 0 := by
    classical
    simp [Restoration.polyRaw, S]
  simp only [he, sub_zero, sub_self, norm_zero, zero_mul, zero_add] at hs hb
  refine ⟨hs, hb.trans ?_⟩
  have hh : (∑ p ∈ polyOrders, ‖R.strength ^ ((p.2 : ℤ) - p.1)‖ * (2 * A)) ≤
      ∑ _ ∈ polyOrders, A * (2 * A) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h.prefactor hA p hp) (by linarith)
  refine hh.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : polyOrders.card = 5 := by decide
  rw [hc]
  push_cast
  ring

theorem RowInputs.rows {R : Restoration ℂ n} {σ A}
    (h : RowInputs R σ A) (hA : 1 ≤ A) : RestorationRows R (100 * A ^ 4) := by
  have hA0 : 0 ≤ A := by linarith
  have hp1 : A ≤ A ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hA (show 1 ≤ 4 by decide))
  have hp2 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA (show 2 ≤ 4 by decide)
  have hc := h.c₀
  have hd := h.dStar
  have h1 : A ≤ 100 * A ^ 4 := by nlinarith [pow_le_pow_right₀ hA (show 1 ≤ 4 by decide)]
  have h2 : A ^ 2 ≤ 100 * A ^ 4 := by nlinarith [pow_le_pow_right₀ hA (show 2 ≤ 4 by decide)]
  have h3 : 10 * A ^ 2 ≤ 100 * A ^ 4 := by
    nlinarith [pow_le_pow_right₀ hA (show 2 ≤ 4 by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y
    obtain ⟨hs, hb⟩ := raw_aligned_sum_le R.frame R.raw Y h.scale
      (by norm_num) hA0 h.rawNorm
    exact ⟨hs, hb.trans h1⟩
  · intro μ Y
    exact ⟨(h.raw_slope hA μ Y).1, (h.raw_slope hA μ Y).2.trans h2⟩
  · intro Y V
    obtain ⟨hs, hb⟩ := energyRaw_abs_sum_le R Y V A hA0
      (fun e => (h.root e).1) (fun e => (h.root e).2)
    exact ⟨hs, hb.trans (by nlinarith)⟩
  · intro μ Y
    exact ⟨(h.energySlope μ Y).1, (h.energySlope μ Y).2.trans h1⟩
  · intro Y V
    obtain ⟨hs, hb⟩ := energyChange_abs_sum_le R Y V A hA0
      (fun e => (h.root e).1) (fun e => (h.root e).2)
    exact ⟨hs, hb.trans (by nlinarith)⟩
  · intro Y V
    exact ⟨(h.poly_budget hA Y V).1, (h.poly_budget hA Y V).2.trans h3⟩
  · exact (norm_tsum_le_tsum_norm (h.raw_slope hA 0 0).1).trans
      ((h.raw_slope hA 0 0).2.trans h2)

end SigmaModel.CountTransferCover


