module

public import SigmaModel.Proofs.Loc.BulkUpper.Admission
public import SigmaModel.Proofs.Loc.BulkUpper.Square
public import SigmaModel.Proofs.Loc.LogDetCorrection.Assembly
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! `LocBulkUpper.Stmt` (L3181-L3185), from the pinned integral of L3176-L3179. -/

public section

namespace SigmaModel

namespace LocBulkUpper

private theorem pinned_remainder (n : ℕ) (hn : 3 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (κ : Lattice → ℝ) (v : ℕ) [NeZero v] (b : ℝ),
      0 < b → 1 ≤ Real.log b →
      |locReducedLog κ v v - (v : ℝ) ^ 2 * locAverageLog κ - 2 * Real.log v| ≤ C →
      locPinnedLog n b κ v v ≤
        (v : ℝ) ^ 2 * locGaussianBulk n b (locAverageLog κ) + D * Real.log b := by
  let d : ℝ := ((n : ℝ) - 1) / 2
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; linarith
  let D := 1 + |Real.log (locSphereArea n)| + d * (1 + |Real.log (2 * Real.pi)| + C)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro κ v _ b hb hl hdet
  have hv : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  let R := locReducedLog κ v v - (v : ℝ) ^ 2 * locAverageLog κ - 2 * Real.log v
  have hR : -C ≤ R := (abs_le.mp hdet).1
  have he : locPinnedLog n b κ v v -
      (v : ℝ) ^ 2 * locGaussianBulk n b (locAverageLog κ) =
        Real.log (locSphereArea n) + d * (Real.log b - Real.log (2 * Real.pi) - R) := by
    unfold locPinnedLog locGaussianBulk d R
    dsimp only
    rw [Real.log_mul hv.ne' hv.ne', Real.log_div (by positivity) hb.ne']
    ring
  have hinner : Real.log b - Real.log (2 * Real.pi) - R ≤
      Real.log b + |Real.log (2 * Real.pi)| + C := by
    linarith [neg_le_abs (Real.log (2 * Real.pi))]
  have hmul := mul_le_mul_of_nonneg_left hinner hd.le
  have hconst : 0 ≤ |Real.log (locSphereArea n)| +
      d * (|Real.log (2 * Real.pi)| + C) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hl hconst
  dsimp [D] at hD ⊢
  linarith [he, hmul, hbound, le_abs_self (Real.log (locSphereArea n))]

private theorem bulk_from_pin {n L i v : ℕ} [NeZero L] [NeZero v]
    {β p vol b D C : ℝ} {κ : Lattice → ℝ} {E : ℕ}
    (hb : 0 < b) (hl : 1 ≤ Real.log b) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hsize : b ≤ 4 * (v : ℝ) ^ 2 * Real.log b ^ 24)
    (hexcess : 0 ≤ excess n β p (towerSide L v i 0) (towerSide L v i 0))
    (hpin : Real.log (partitionFn β (towerSide L v i 0) (towerSide L v i 0) n) ≤
      (v : ℝ) * v * vol + locPinnedLog n b κ v v +
        C * v * v * b⁻¹ * Real.log b ^ E)
    (hrem : locPinnedLog n b κ v v ≤
      (v : ℝ) ^ 2 * locGaussianBulk n b (locAverageLog κ) + D * Real.log b) :
    (L : ℝ) ^ (2 * i) * p ≤ vol + locGaussianBulk n b (locAverageLog κ) +
      (C + 4 * D) * b⁻¹ * Real.log b ^ max E 25 := by
  have hv : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  have he : (v : ℝ) ^ 2 * ((L : ℝ) ^ (2 * i) * p) ≤
      Real.log (partitionFn β (towerSide L v i 0) (towerSide L v i 0) n) := by
    unfold excess at hexcess
    have h := sub_nonneg.mp hexcess
    convert h using 1
    simp only [towerSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, pow_mul]
    ring
  have hr : D * Real.log b ≤ (v : ℝ) ^ 2 * (4 * D * b⁻¹ * Real.log b ^ 25) := by
    calc
      _ = b * (D * b⁻¹ * Real.log b) := by field_simp
      _ ≤ (4 * (v : ℝ) ^ 2 * Real.log b ^ 24) * (D * b⁻¹ * Real.log b) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := by ring
  have hp₁ := pow_le_pow_right₀ hl (le_max_left E 25)
  have hp₂ := pow_le_pow_right₀ hl (le_max_right E 25)
  have herr₁ := mul_le_mul_of_nonneg_left hp₁
    (show 0 ≤ C * (v : ℝ) * v * b⁻¹ by positivity)
  have herr₂ := mul_le_mul_of_nonneg_left hp₂
    (show 0 ≤ (v : ℝ) ^ 2 * (4 * D * b⁻¹) by positivity)
  apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos hv))
  linarith [he, hpin, hrem, hr, herr₁, herr₂]

end LocBulkUpper

open LocBulkUpper in
/-- The pressure is bounded by the pinned square free energy, using L3185. -/
theorem LocBulkUpper.proof_of (pin : LocPinUpper.Stmt) : LocBulkUpper.Stmt := by
  intro n L _ hn hL φ A F K σ CL rate Croot hCL hregular hgrid hgeom hc hcoef
    κ hκ0 hκ hroot hsym
  obtain ⟨E, hpin⟩ := pin n L hn hL φ A F K σ CL rate Croot hCL hregular hgrid hgeom hc
    hcoef κ hκ0 hκ hroot hsym
  obtain ⟨Cd, hCd, hdet⟩ := LocLogDetSquare.proof F
  obtain ⟨D, hD, hrem⟩ := pinned_remainder n hn hCd.le
  refine ⟨max E 25, ?_⟩
  intro P Dlog hP
  obtain ⟨C, bp, hC, hbp, hpinned⟩ := hpin P Dlog hP 1 1 zero_lt_one le_rfl 0
  obtain ⟨bs, hbs⟩ := Filter.eventually_atTop.mp
    (eventually_square (C := CL) (by linarith))
  let b₀ := max bp (max bs (stiffGamma n L))
  have hbp₀ : bp ≤ b₀ := le_max_left _ _
  have hbs₀ : bs ≤ b₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hγ₀ : stiffGamma n L ≤ b₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C + 4 * D, b₀, by positivity, hbp.trans_le hbp₀, ?_⟩
  intro s β p b Y i hbzero hY hpressure hr hs hb hprefix
  obtain ⟨hsL, _, _, hH, hi, hri⟩ := hs
  obtain ⟨hb2, hl, v, hv4, hv3, hvpin, hvad, hvscale⟩ := hbs (b i) (hbs₀.trans hb)
  let : NeZero v := ⟨by omega⟩
  have hv : 0 < (v : ℝ) := by exact_mod_cast NeZero.pos v
  have haspect : LocAspect 1 1 v v := by
    unfold LocAspect
    rw [div_self hv.ne']
    exact ⟨le_rfl, le_rfl⟩
  have hadmit (k : ℕ) (hk : k ≤ i) : CL * s.M k ≤ (L : ℝ) ^ (i - k) * v := by
    have hcut := cutoff_width hn (by rwa [hsL]) hH hi hk hb2 hl
      (by rw [hsL]; exact hγ₀.trans hb) hri
    rw [hsL] at hcut
    calc
      _ ≤ CL * (17 * Real.log (b i) ^ 2 * (L : ℝ) ^ (i - k)) :=
        mul_le_mul_of_nonneg_left hcut (by linarith)
      _ = (L : ℝ) ^ (i - k) * (17 * CL * Real.log (b i) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvad (by positivity)
  have havail : i = 0 ∨
      K.IsAvailable s β b Y i (rectChain (towerSide L v i) (towerSide L v i)) :=
    hprefix.imp id (fun h => locRectanglePrefix K s φ L v v i CL β b Y hgrid h hi
      (fun k hk => ⟨hadmit k hk, hadmit k hk⟩))
  have hpin' := hpinned s β b Y i v v hbzero hY hr
    ⟨hsL, by assumption, by assumption, hH, hi, hri⟩ (hbp₀.trans hb)
    hv3 hv3 haspect (Or.inl ⟨hv4, hv4⟩) (by simpa only [max_self] using hvpin) havail
  have hβ : 0 < β := by
    rw [← hbzero]
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (by rw [hsL]; exact Tools.stiffGamma_nonneg hn (by omega)) hH
      (hr 0 (Nat.zero_le i)))
  have hmicro : 3 ≤ towerSide L v i 0 := by
    unfold towerSide
    calc
      3 ≤ v := hv3
      _ = 1 * v := by simp
      _ ≤ L ^ (i - 0) * v := Nat.mul_le_mul_right v (by
        have hp : 0 < L ^ (i - 0) := by positivity
        omega)
  have hexcess := (LocRectanglePressure.proof n hn β p hβ hpressure
    (towerSide L v i 0) (towerSide L v i 0) hmicro hmicro).1
  exact bulk_from_pin (by linarith : 0 < b i) hl hD.le hC.le hvscale hexcess hpin'
    (hrem (κ i) v (b i) (by linarith) hl (hdet (κ i) (hκ i) v hv3))

end SigmaModel
