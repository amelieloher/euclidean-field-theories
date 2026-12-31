module

public import SigmaModel.Proofs.Point.Patch.Forward
public import SigmaModel.Statements.Point.Prediction
import SigmaModel.Proofs.Spin.Divergence.BlockLift
import SigmaModel.Proofs.Spin.Means.Geometry
import SigmaModel.Proofs.Cost.Tuples.Geometry
import SigmaModel.Proofs.Loc.Score.Scales

/-! The square embedding and window margin in L7611–L7615. -/

public section

namespace SigmaModel.PointPatch

open scoped Matrix
open Filter

/-- Embed the nonnegative representatives of a square torus in a larger one. -/
@[expose] def squareEmbed {a c : ℕ} [NeZero a] (h : a ≤ c) : Site a a ↪ Site c c where
  toFun z := ((z.1.val : ZMod c), (z.2.val : ZMod c))
  inj' := by
    intro z w he
    apply Prod.ext
    · apply ZMod.val_injective a
      simpa only [ZMod.val_natCast_of_lt ((ZMod.val_lt z.1).trans_le h),
        ZMod.val_natCast_of_lt ((ZMod.val_lt w.1).trans_le h)] using
          congrArg (fun x : Site c c => x.1.val) he
    · apply ZMod.val_injective a
      simpa only [ZMod.val_natCast_of_lt ((ZMod.val_lt z.2).trans_le h),
        ZMod.val_natCast_of_lt ((ZMod.val_lt w.2).trans_le h)] using
          congrArg (fun x : Site c c => x.2.val) he

/-- The embedding sends a projected point of the nonnegative square to the same lifted point. -/
theorem squareEmbed_proj {a c : ℕ} [NeZero a] (h : a ≤ c) (z : Lattice)
    (hz : ∀ μ, 0 ≤ z μ ∧ z μ < (a : ℤ)) :
    squareEmbed h ((Periods.square a a).proj z) = (Periods.square c c).proj z := by
  have hval (μ : Fin 2) : ((z μ : ZMod a).val : ℤ) = z μ := by
    have he : ((z μ).toNat : ℤ) = z μ := Int.toNat_of_nonneg (hz μ).1
    rw [← he, Int.cast_natCast, ZMod.val_natCast_of_lt]
    have hz' := (hz μ).2
    omega
  apply Prod.ext
  · change ((↑((z 0 : ZMod a).val) : ZMod c)) = _
    rw [← Int.cast_natCast, hval 0]
    rfl
  · change ((↑((z 1 : ZMod a).val) : ZMod c)) = _
    rw [← Int.cast_natCast, hval 1]
    rfl

theorem side_le (L t J i : ℕ) [NeZero t] :
    towerSide L 1 J i ≤ towerSide L t J i := by
  unfold towerSide
  simpa using Nat.mul_le_mul_left (L ^ (J - i)) (show 1 ≤ t from NeZero.pos t)

/-- An entire comparison square and its successive aligned blocks embed into every
multiple of its period. -/
@[expose] def square_blocks (φ : ℝ → ℝ) (L t J : ℕ) [NeZero L] [NeZero t] (j : ℕ)
    (hj : j ≤ J) :
    BlockEmbedding (rectChain (towerSide L t J) (towerSide L t J))
      (rectChain (towerSide L 1 J) (towerSide L 1 J)) (fun _ => ordinaryGrid φ L) j where
  site i := squareEmbed (side_le L t J i)
  child i hi z k := by
    let A := towerSide L 1 J
    let C := towerSide L t J
    let g := ordinaryGrid φ L
    let v : Lattice := ![(z.1.val : ℤ), (z.2.val : ℤ)]
    have hv : ∀ μ, 0 ≤ v μ ∧ v μ < (A (i+1) : ℤ) := by
      intro μ
      fin_cases μ
      · change 0 ≤ (z.1.val : ℤ) ∧ (z.1.val : ℤ) < (A (i+1) : ℤ)
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt z.1⟩
      · change 0 ≤ (z.2.val : ℤ) ∧ (z.2.val : ℤ) < (A (i+1) : ℤ)
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt z.2⟩
    have hz : (Periods.square (A (i+1)) (A (i+1))).proj v = z := by
      apply Prod.ext <;> simp [Periods.square, v]
    have hA := rectChain_isCompatible φ L A A J (fun _ h => towerSide_eq_mul L 1 h)
      (fun _ h => towerSide_eq_mul L 1 h)
    have hC := rectChain_isCompatible φ L C C J (fun _ h => towerSide_eq_mul L t h)
      (fun _ h => towerSide_eq_mul L t h)
    have hroom (μ : Fin 2) : 0 ≤ (g.mat *ᵥ v + k.1) μ ∧
        (g.mat *ᵥ v + k.1) μ < (A i : ℤ) := by
      have hk := (ObsGrid.ordinary_mem_block φ (NeZero.pos L) k.1).mp k.2 μ
      have hs : A i = L * A (i+1) := towerSide_eq_mul L 1 (by omega)
      rw [Pi.add_apply, DriftSchur.ordinaryMat_apply, hs, Nat.cast_mul]
      constructor
      · exact add_nonneg (mul_nonneg (by positivity) (hv μ).1) hk.1
      · have hv' := (hv μ).2
        have hh : v μ + 1 ≤ (A (i+1) : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℤ) ≤ L by positivity)
        nlinarith only [hmul, hk.2]
    change squareEmbed (side_le L t J i)
      ((Periods.square (A i) (A i)).siteOf g (Periods.square (A (i+1)) (A (i+1))) z k) =
      (Periods.square (C i) (C i)).siteOf g (Periods.square (C (i+1)) (C (i+1)))
        (squareEmbed (side_le L t J (i+1)) z) k
    rw [← hz, squareEmbed_proj _ v hv,
      SpinDivergence.siteOf_project g _ _ (hA i (by omega)),
      SpinDivergence.siteOf_project g _ _ (hC i (by omega)),
      squareEmbed_proj _ _ hroom]


/-- A polynomial comparison side contains the logarithmic prediction window. -/
theorem window_threshold {L : ℕ} (hL : 4 ≤ L) {A P : ℝ} (hP : 1 ≤ P) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ B ≥ B₀, ∀ c : ℝ, |c - B| ≤ A →
      4 * (spinRadius 1 c + 1) ≤ L ^ ⌈(P + 2) * Real.logb (L : ℝ) B⌉₊ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le 10 (a := 1) (ε := 1 / 64) (by norm_num) (by norm_num))
  refine ⟨max 16 (max A (T + A)), by simp, ?_⟩
  intro B hB c hc
  have h16 : 16 ≤ B := (le_max_left ..).trans hB
  have hBA : A ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hBT : T + A ≤ B := (le_max_right ..).trans ((le_max_right ..).trans hB)
  have hcT : T ≤ c := by linarith [(abs_le.mp hc).1]
  have hcB : c ≤ 2 * B := by linarith [(abs_le.mp hc).2]
  have hlog := hT c hcT
  norm_num only [Real.rpow_one, Real.rpow_ofNat] at hlog
  have hradius : (spinRadius 1 c : ℝ) ≤ c / 64 + 1 := by
    unfold spinRadius
    rw [one_mul, Nat.ceil_natCast]
    by_cases hh : 0 ≤ Real.log c ^ (10 : ℕ)
    · have h := Nat.ceil_lt_add_one hh
      linarith
    · simp only [Nat.ceil_eq_zero.mpr (le_of_not_ge hh), Nat.cast_zero]
      have h := pow_nonneg (abs_nonneg (Real.log c)) 10
      have hh' : 0 ≤ Real.log c ^ 10 := by positivity
      exact (hh hh').elim
  have hB' : 1 < B := by linarith
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hpow : B ≤ (L : ℝ) ^ ⌈(P+2)*Real.logb (L : ℝ) B⌉₊ := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow hL' (by positivity)).mp
    exact (le_mul_of_one_le_left (Real.logb_nonneg hL' hB'.le) (by linarith)).trans
      (Nat.le_ceil _)
  have h : (4 : ℝ) * ((spinRadius 1 c : ℝ) + 1) ≤ B := by linarith
  exact_mod_cast h.trans hpow

/-- The level-j test window is inside the nonnegative square of side L^(J-j). -/
theorem window_inside {L j J : ℕ} (hL : 0 < L) (hj : j ≤ J)
    (φ : ℝ → ℝ) (b : ℕ → ℝ)
    (hroom : 4 * (spinRadius 1 (b j) + 1) ≤ L ^ (J-j))
    (x : pointMiddle (0 : Site 0 0) (L ^ J))
    (z : spinPredWindow (fun _ => ordinaryGrid φ L) b 0 j (Bg.centeredSite x.1)) :
    ∀ μ, 0 ≤ z.1 μ ∧ z.1 μ < (L ^ (J-j) : ℕ) := by
  let d := L ^ j
  let s := L ^ (J-j)
  let r := spinRadius 1 (b j)
  have hd : 0 < d := pow_pos hL _
  have hm : L ^ J = d * s := by
    dsimp [d, s]
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hroom' : 4 * (r+1) ≤ s := hroom
  have hmul := Nat.mul_le_mul_left d hroom'
  have hmargin : 4 * (d * (r+1)) ≤ d * s := by nlinarith only [hmul]
  have hx : ∀ μ, (d * (r+1) : ℕ) ≤ Bg.centeredSite x.1 μ ∧
      Bg.centeredSite x.1 μ < (d*s - d*(r+1) : ℕ) := by
    obtain ⟨a, ha, c, hc, he⟩ := CostTuples.mem_square_coords.mp x.2
    have ha' : a < d*s / 2 := by simpa [hm] using ha
    have hc' : c < d*s / 2 := by simpa [hm] using hc
    have h₁ : (d*(r+1)) ≤ d*s/4 := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by omega)
    have h₂ : d*s/4 + d*s/2 ≤ d*s - d*(r+1) := by omega
    have hcoord (u : ℕ) (hu : u < d*s/2) :
        (d*(r+1) : ℕ) ≤ (d*s/4 + u : ℕ) ∧
          (d*s/4 + u : ℕ) < d*s - d*(r+1) := by omega
    intro μ
    fin_cases μ
    · have h := hcoord a ha'
      rw [he]
      simp only [Bg.centeredSite, CostTuples.squareCorner, zero_add, Prod.fst_add,
        Matrix.cons_val_zero, Fin.zero_eta]
      rw [hm]
      simp only [ZMod.valMinAbs_def_zero]
      change (d*(r+1) : ℕ) ≤ ((d*s/4 + a : ℕ) : ℤ) ∧
        ((d*s/4 + a : ℕ) : ℤ) < (d*s-d*(r+1) : ℕ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · have h := hcoord c hc'
      rw [he]
      simp only [Bg.centeredSite, CostTuples.squareCorner, zero_add, Prod.snd_add,
        Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one]
      rw [hm]
      simp only [ZMod.valMinAbs_def_zero]
      change (d*(r+1) : ℕ) ≤ ((d*s/4 + c : ℕ) : ℤ) ∧
        ((d*s/4 + c : ℕ) : ℤ) < (d*s-d*(r+1) : ℕ)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  intro μ
  have hmem := z.2
  simp only [spinPredWindow, zero_add, spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hmem
  have hz := hmem μ
  rw [SpinMeanProof.ancestor_coord φ hL] at hz
  have hlow := (hx μ).1
  have hhigh := (hx μ).2
  have hlo : (r : ℤ) ≤ Bg.centeredSite x.1 μ / (d : ℤ) := by
    apply (Int.le_ediv_iff_mul_le (by exact_mod_cast hd)).mpr
    push_cast at hlow
    nlinarith only [hlow, show (0 : ℤ) ≤ d by positivity]
  have hhi : Bg.centeredSite x.1 μ / (d : ℤ) < (s : ℤ) - r := by
    apply (Int.ediv_lt_iff_lt_mul (by exact_mod_cast hd)).mpr
    rw [Nat.cast_sub (by nlinarith only [Nat.mul_le_mul_left d (show r + 1 ≤ s by omega)])]
      at hhigh
    push_cast at hhigh
    nlinarith only [hhigh, show (0 : ℤ) ≤ d by positivity]
  change _ ≤ z.1 μ ∧ z.1 μ < (s : ℤ)
  change Bg.centeredSite x.1 μ / (d : ℤ) - r ≤ z.1 μ ∧
    z.1 μ ≤ Bg.centeredSite x.1 μ / (d : ℤ) + r at hz
  omega

end SigmaModel.PointPatch
