module

public import YMFlow.M1.Proofs.Cubes.Glue
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs03

/-!
# Cubes: (e.glue) at one level

With `err` the bound of (e.additive): `|𝒴| log 𝒵₀ - err - 128 D α |Λ|/R ≤ log 𝒵`, where
`D = |log c_b| + n |log(c/16)| + n`, `n = N² - 1`, `c_b` the constant of the small balls of
Statement 2.8 and `c` the constant of the construction.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The constant `D` of `-log a ≤ D α`. -/
def glueD (N : ℕ) (cb c : ℝ) : ℝ :=
  |Real.log cb| + ((N ^ 2 - 1 : ℕ) : ℝ) * |Real.log (c / 16)| + ((N ^ 2 - 1 : ℕ) : ℝ)

theorem glueD_nonneg (N : ℕ) (cb c : ℝ) : 0 ≤ glueD N cb c := by
  unfold glueD; positivity

open Classical in
/-- (e.glue) at one level. -/
theorem glue_flow (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hright : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (hinvH : (haarSU N).map (·⁻¹) = haarSU N) {cb : ℝ} (hcb : 0 < cb)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 2 →
      ENNReal.ofReal (cb * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r})
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hS : Continuous (F.S m hm)) {R : ℕ}
    (hR : 2 ≤ R) (hRL : R ^ 2 ≤ ((F.side m : ℕ+) : ℕ)) {err : ℝ}
    (hadd : ∀ U, |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U)| ≤ err) :
    (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) * Real.log (F.Z0 m hm R) -
      (err + 128 * glueD N cb K.c * F.βs m *
        (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R) ≤ Real.log (F.Zfull m hm) := by
  obtain ⟨hτ, hτc⟩ := Lib.Gaussian.tau_lower (F.adm m hm)
  have hα := (F.adm m hm).three_le
  have hc : 0 < K.c := (F.adm m hm).W.c_pos
  set τ := (F.adm m hm).τ with hτdef
  have hτF : F.tau m hm = τ := rfl
  set n := N ^ 2 - 1 with hn
  set r := min (τ / 16) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrτ : r ≤ τ / 16 := min_le_left _ _
  set a := cb * r ^ n with ha
  have ha0 : 0 < a := by positivity
  have hh1 : ENNReal.ofReal a ≤ haarSU N {v | absSU v ≤ r} := hball r hr0 (by linarith)
  have hh2 : ENNReal.ofReal a ≤ haarSU N {v | absSU v ≤ 2 * r} := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hball (2 * r) (by positivity) (by linarith))
    have : r ^ n ≤ (2 * r) ^ n := pow_le_pow_left₀ hr0.le (by linarith) n
    exact mul_le_mul_of_nonneg_left this hcb.le
  have hZ := Z0_pos hN hprod hconj hinv hcb hball F m hm hS R
  have hpos : 0 < ENNReal.ofReal (F.Z0 m hm R) *
      haarSU N {v | absSU v ≤ r} ^ (faceSet (L := F.side m) R).card :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hZ).ne'
      (ENNReal.pow_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 ha0) hh1) _).ne'
  obtain ⟨V0, hV0, hint⟩ := exists_ref hprod hinv hright F m hm hS R hpos
  have hlow := glue_lower hN hprod hconj hinv hright hinvH F m hm hS hR hRL V0 hV0
    (ρ := 2 * r) (by rw [hτF]; linarith) hadd
  set Y := Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R)
  set Fc := (faceSet (L := F.side m) R).card
  set E := (Finset.univ.filter fun e : Link (Torus (F.side m)) =>
    ¬ ∃ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, InternalK R k e).card
  set P := Real.exp (-err) * (F.Z0 m hm R * a ^ Fc) ^ Y * a ^ E with hP
  have hP0 : 0 < P := by positivity
  have e1 : ENNReal.ofReal P = ENNReal.ofReal (Real.exp (-err)) * (ENNReal.ofReal (F.Z0 m hm R) *
      ENNReal.ofReal a ^ Fc) ^ Y * ENNReal.ofReal a ^ E := by
    rw [hP, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hZ.le,
      ENNReal.ofReal_pow ha0.le, ENNReal.ofReal_pow ha0.le]
  have e2 : ENNReal.ofReal (Real.exp (-err)) * (ENNReal.ofReal (F.Z0 m hm R) *
      ENNReal.ofReal a ^ Fc) ^ Y * ENNReal.ofReal a ^ E ≤
      ENNReal.ofReal (Real.exp (-err)) *
        (∫⁻ V, gfun F m hm R V0 (2 * r) V ∂haarField (F.side m)) ^ Y *
        haarSU N {v | absSU v ≤ 2 * r} ^ E := by
    gcongr
    exact le_trans (by gcongr) hint
  have hPle : ENNReal.ofReal P ≤ ENNReal.ofReal (F.Zfull m hm) := by
    rw [e1]; exact e2.trans hlow
  have hPZ : P ≤ F.Zfull m hm :=
    (ENNReal.ofReal_le_ofReal_iff'.1 hPle).resolve_right (not_le.2 hP0)
  have hlog := Real.log_le_log hP0 hPZ
  have hlogP : Real.log P = -err + Y * (Real.log (F.Z0 m hm R) + Fc * Real.log a) +
      E * Real.log a := by
    rw [hP, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp, Real.log_pow, Real.log_mul hZ.ne' (by positivity),
      Real.log_pow, Real.log_pow]
  have hD := neg_log_le n hcb hc hα hτc
  rw [← hr, ← ha] at hD
  have hcnt := count_le (L := F.side m) hR hRL
  rw [← Lib.Graphs.card_pt] at hcnt
  have hDα : 0 ≤ glueD N cb K.c * F.βs m := mul_nonneg (glueD_nonneg N cb K.c) (by linarith)
  have hD' : -Real.log a ≤ glueD N cb K.c * F.βs m := by
    unfold glueD; rw [← hn]; exact hD
  set cnt : ℝ := (Y : ℝ) * (Fc : ℝ) + (E : ℝ)
  have hcnt0 : 0 ≤ cnt := by positivity
  have h1 : cnt * (-Real.log a) ≤ cnt * (glueD N cb K.c * F.βs m) :=
    mul_le_mul_of_nonneg_left hD' hcnt0
  have h2 : cnt * (glueD N cb K.c * F.βs m) ≤
      128 * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R * (glueD N cb K.c * F.βs m) :=
    mul_le_mul_of_nonneg_right hcnt hDα
  have h3 : 128 * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R * (glueD N cb K.c * F.βs m) =
      128 * glueD N cb K.c * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R := by ring
  have h4 : Real.log P = -err + Y * Real.log (F.Z0 m hm R) - cnt * (-Real.log a) := by
    rw [hlogP]; ring
  linarith

end YMFlow.M1.Cubes
