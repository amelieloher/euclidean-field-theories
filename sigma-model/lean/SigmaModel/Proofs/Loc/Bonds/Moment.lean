module

public import SigmaModel.Proofs.Loc.Bonds.Integrand
public import SigmaModel.Proofs.Loc.Bonds.Geometry
public import SigmaModel.Statements.Loc.History
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The subset estimate `LocBondMoment` by chessboard dissemination (L2799–L2805). -/

public section

open MeasureTheory

namespace SigmaModel.LocBonds

section Tests

variable {a b n : ℕ}
local notation "Sites" => Site (2 * a * 2) (2 * b * 2)
local notation "Tiles" => Site (2 * a) (2 * b)
local notation "T" => Periods.square (2 * a * 2) (2 * b * 2)

private noncomputable def tileTest (I : Finset (EdgeOf Sites)) (B c d u : ℝ) (j : Fin 2)
    (z : Tiles) : LocTileTest 2 n := fun q =>
  Real.exp (B * ∑ p : Fin 2 × Fin 2, if diagonalEdge j z p ∈ I then
    surrogate c d u ‖(q (tileTip (tileLabel z p)) : Amb n) - q (tileTail (tileLabel z p))‖ else 0)

private theorem admissible_tileTest (I : Finset (EdgeOf Sites)) {B c d u : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (j : Fin 2) (z : Tiles) :
    (tileTest (n := n) I B c d u j z).IsAdmissible := by
  constructor
  · have h (p : Fin 2 × Fin 2) :
        Measurable (fun q : Config (Fin 2 × Fin 2) n => if diagonalEdge j z p ∈ I then
          surrogate c d u ‖(q (tileTip (tileLabel z p)) : Amb n) -
            q (tileTail (tileLabel z p))‖ else 0) := by
      by_cases hp : diagonalEdge j z p ∈ I
      · simp only [ite_eq_left hp]
        let k := tileLabel z p
        exact measurable_surrogate
          (continuous_chord (n := n) (tileTail k) (tileTip k)).measurable c d u
      · simp only [ite_eq_right hp]
        exact measurable_const
    exact (measurable_const.mul (Finset.measurable_sum _ fun p _ => h p)).exp
  · refine ⟨Real.exp (B * (4 * (2 * c + 2 * d * u))), fun q => ⟨Real.exp_nonneg _, ?_⟩⟩
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      _ ≤ ∑ _p : Fin 2 × Fin 2, (2 * c + 2 * d * u) := by
        apply Finset.sum_le_sum
        intro p _
        split
        · exact surrogate_le_bound hc hd hu (norm_nonneg _)
            (chord_le_two q (tileTail (tileLabel z p)) (tileTip (tileLabel z p)))
        · positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

variable [NeZero a] [NeZero b]

private theorem tileTest_disseminated_le (I : Finset (EdgeOf Sites)) {B c d u : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (j : Fin 2) (z : Tiles)
    (q : Config Sites n) :
    (∏ y : Tiles, tileTest I B c d u j z (locMirrorTile 2 (diagonalOrigin j) y q)) ≤
      Real.exp (B * ∑ e : EdgeOf Sites, surrogate c d u ‖(T).diff q e‖) := by
  let f (e : EdgeOf Sites) := surrogate c d u ‖(T).diff q e‖
  have hf (e : EdgeOf Sites) : 0 ≤ f e := surrogate_nonneg hc hd hu (norm_nonneg _)
  have htile (y : Tiles) :
      tileTest I B c d u j z (locMirrorTile 2 (diagonalOrigin j) y q) ≤
        Real.exp (B * ∑ p, f (diagonalEdge j y p)) := by
    let Q := locMirrorTile 2 (diagonalOrigin j) y q
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      _ ≤ ∑ p : Fin 2 × Fin 2, surrogate c d u
          ‖(Q (tileTip (tileLabel z p)) : Amb n) - Q (tileTail (tileLabel z p))‖ := by
        apply Finset.sum_le_sum
        intro p _
        split
        · exact le_rfl
        · exact surrogate_nonneg hc hd hu (norm_nonneg _)
      _ = ∑ p : Fin 2 × Fin 2, surrogate c d u ‖(Q (tileTip p) : Amb n) - Q (tileTail p)‖ :=
        Equiv.sum_comp (tileLabel z) (fun p =>
          surrogate c d u ‖(Q (tileTip p) : Amb n) - Q (tileTail p)‖)
      _ = _ := sum_tile_chords j y q (surrogate c d u)
  calc
    _ ≤ ∏ y : Tiles, Real.exp (B * ∑ p, f (diagonalEdge j y p)) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun y _ => htile y
    _ = Real.exp (B * ∑ y : Tiles, ∑ p, f (diagonalEdge j y p)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hB
      change (∑ y : Tiles, ∑ p, f (diagonalEdge j y p)) ≤ ∑ e, f e
      rw [← sum_diagonalEdges f]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin 2 => ∑ y : Tiles, ∑ p, f (diagonalEdge j y p))
        (fun j _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun p _ => hf _)
        (Finset.mem_univ j)

private noncomputable def occupied (I : Finset (EdgeOf Sites)) (j : Fin 2) (z : Tiles) : ℝ :=
  if ∃ p : Fin 2 × Fin 2, diagonalEdge j z p ∈ I then 1 else 0

private theorem occupied_sum_le (I : Finset (EdgeOf Sites)) :
    (∑ z, occupied I 0 z) + (∑ z, occupied I 1 z) ≤ (I.card : ℝ) := by
  rw [← Fin.sum_univ_two (fun j => ∑ z, occupied I j z)]
  calc
    _ ≤ ∑ j : Fin 2, ∑ z : Tiles, ∑ p : Fin 2 × Fin 2,
        (if diagonalEdge j z p ∈ I then 1 else 0 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => ?_
      unfold occupied
      split
      next h =>
        obtain ⟨p, hp⟩ := h
        have hsum := Finset.single_le_sum (s := Finset.univ)
          (f := fun p => if diagonalEdge j z p ∈ I then (1 : ℝ) else 0)
          (fun x _ => by split <;> norm_num) (Finset.mem_univ p)
        simpa only [ite_eq_left hp] using hsum
      next _ => exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    _ = ∑ e : EdgeOf Sites, (if e ∈ I then 1 else 0 : ℝ) :=
      sum_diagonalEdges (fun e => if e ∈ I then 1 else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

local notation "TileCount" => (2 * a * (2 * b) : ℕ)

private theorem disseminated_integral_bound (μ : Measure (Config Sites n))
    [IsProbabilityMeasure μ] (I : Finset (EdgeOf Sites)) {B c d u M : ℝ}
    (hB : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hrough : ∫ q, Real.exp (B * ∑ e : EdgeOf Sites, surrogate c d u ‖(T).diff q e‖) ∂μ ≤
      Real.exp ((TileCount : ℝ) * (4 * M)))
    (j : Fin 2) (z : Tiles) :
    (∫ q, ∏ y : Tiles, tileTest I B c d u j z (locMirrorTile 2 (diagonalOrigin j) y q) ∂μ) ≤
      Real.exp ((TileCount : ℝ) * (4 * M) * occupied I j z) := by
  classical
  by_cases h : ∃ p : Fin 2 × Fin 2, diagonalEdge j z p ∈ I
  · rw [occupied, ite_eq_left h, mul_one]
    refine le_trans (integral_mono_of_nonneg ?_ ?_ ?_) hrough
    · exact ae_of_all _ fun q => Finset.prod_nonneg fun y _ => Real.exp_nonneg _
    · have hmeas := measurable_chordMoment (n := n) T Finset.univ B c d u
      exact Integrable.of_bound hmeas.aestronglyMeasurable _
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact chordMoment_le_bound T Finset.univ hB hc hd hu q)
    · exact ae_of_all _ (tileTest_disseminated_le I hB hc hd hu j z)
  · have hnone (p : Fin 2 × Fin 2) : diagonalEdge j z p ∉ I := fun hp => h ⟨p, hp⟩
    simp [occupied, tileTest, hnone, MeasureTheory.integral_const]

private noncomputable def offsetScore (I : Finset (EdgeOf Sites)) (c d u : ℝ) (j : Fin 2)
    (q : Config Sites n) : ℝ :=
  ∑ z : Tiles, ∑ p : Fin 2 × Fin 2, if diagonalEdge j z p ∈ I then
    surrogate c d u ‖(T).diff q (diagonalEdge j z p)‖ else 0

private theorem offsetScore_nonneg (I : Finset (EdgeOf Sites)) {c d u : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (j : Fin 2) (q : Config Sites n) :
    0 ≤ offsetScore I c d u j q := by
  unfold offsetScore
  refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun p _ => ?_
  split
  · exact surrogate_nonneg hc hd hu (norm_nonneg _)
  · exact le_rfl

private theorem offsetScore_add (I : Finset (EdgeOf Sites)) (c d u : ℝ) (q : Config Sites n) :
    offsetScore I c d u 0 q + offsetScore I c d u 1 q =
      ∑ e ∈ I, surrogate c d u ‖(T).diff q e‖ := by
  unfold offsetScore
  rw [← Fin.sum_univ_two (fun j => ∑ z : Tiles, ∑ p : Fin 2 × Fin 2,
    if diagonalEdge j z p ∈ I then surrogate c d u ‖(T).diff q (diagonalEdge j z p)‖ else 0)]
  rw [sum_diagonalEdges (fun e => if e ∈ I then surrogate c d u ‖(T).diff q e‖ else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

private theorem offsetScore_measurable (I : Finset (EdgeOf Sites)) (c d u : ℝ) (j : Fin 2) :
    Measurable (offsetScore (n := n) I c d u j) := by
  unfold offsetScore
  refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun p _ => ?_
  by_cases hp : diagonalEdge j z p ∈ I
  · simp only [ite_eq_left hp]
    let e := diagonalEdge j z p
    exact measurable_surrogate (continuous_chord (n := n) e.1 ((T).tip e)).measurable c d u
  · simp only [ite_eq_right hp]
    exact measurable_const

private theorem exp_offsetScore (I : Finset (EdgeOf Sites)) (B c d u : ℝ)
    (j : Fin 2) (q : Config Sites n) :
    Real.exp (B * offsetScore I c d u j q) =
      ∏ z : Tiles, tileTest I B c d u j z (locMirrorTile 2 (diagonalOrigin j) z q) := by
  rw [offsetScore, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro z _
  unfold tileTest
  congr 2
  exact Finset.sum_congr rfl fun p _ => by rw [diagonal_canonical_chord]

private theorem chess_offset_bound (hChess : LocChessboardLaw.Stmt) (hn : 3 ≤ n)
    (μ : Measure (Config Sites n)) [IsProbabilityMeasure μ]
    (hmap : ∀ o d, μ.map (fun q => q ∘ locBondReflection o d) = μ)
    (hrp : ∀ o d (f : Config Sites n → ℝ), Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
      DependsOn f (locCutHalf o d) → 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ)
    (I : Finset (EdgeOf Sites)) {B c d u M : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hrough : ∫ q, Real.exp (B * ∑ e : EdgeOf Sites, surrogate c d u ‖(T).diff q e‖) ∂μ ≤
      Real.exp ((TileCount : ℝ) * (4 * M))) (j : Fin 2) :
    ∫ q, Real.exp (B * offsetScore I c d u j q) ∂μ ≤ Real.exp (4 * M * ∑ z, occupied I j z) := by
  let F : Tiles → LocTileTest 2 n := tileTest I B c d u j
  let J (G : Tiles → LocTileTest 2 n) := ∫ q, ∏ z : Tiles,
    G z (locMirrorTile 2 (diagonalOrigin j) z q) ∂μ
  have hch : J F ^ TileCount ≤ ∏ z, J (fun _ => F z) :=
    hChess n a b 2 hn le_rfl μ hmap hrp _ F
      (fun z => admissible_tileTest I hB hc hd hu j z)
  have hF : ∫ q, Real.exp (B * offsetScore I c d u j q) ∂μ = J F :=
    integral_congr_ae (ae_of_all _ (exp_offsetScore I B c d u j))
  have hJF : 0 ≤ J F := by rw [← hF]; exact integral_nonneg fun _ => Real.exp_nonneg _
  have hN : TileCount ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne a))
      (Nat.mul_ne_zero (by decide) (NeZero.ne b))
  rw [hF]
  apply (pow_le_pow_iff_left₀ hJF (Real.exp_nonneg _) hN).1
  refine hch.trans ?_
  calc
    _ ≤ ∏ z : Tiles, Real.exp ((TileCount : ℝ) * (4 * M) * occupied I j z) := by
      apply Finset.prod_le_prod₀
      · intro z _
        exact integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
      · intro z _
        exact disseminated_integral_bound μ I hB hc hd hu hrough j z
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_nat_mul]
      ring_nf


private theorem exp_cauchySchwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {A B : ℝ}
    (hf : MemLp (fun x => Real.exp (f x / 2)) (ENNReal.ofReal 2) μ)
    (hg : MemLp (fun x => Real.exp (g x / 2)) (ENNReal.ofReal 2) μ)
    (hf' : ∫ x, Real.exp (f x) ∂μ ≤ Real.exp A)
    (hg' : ∫ x, Real.exp (g x) ∂μ ≤ Real.exp B) :
    ∫ x, Real.exp ((f x + g x) / 2) ∂μ ≤ Real.exp ((A + B) / 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_mul,
    show ∀ r : ℝ, r / 2 * 2 = r by intro r; ring] at h
  have heq (x : Ω) : f x / 2 + g x / 2 = (f x + g x) / 2 := by ring
  simp_rw [heq] at h
  refine h.trans ?_
  calc
    _ ≤ Real.exp A ^ ((1 : ℝ) / 2) * Real.exp B ^ ((1 : ℝ) / 2) := by
      have hf₀ : 0 ≤ ∫ x, Real.exp (f x) ∂μ := integral_nonneg fun _ => Real.exp_nonneg _
      have hg₀ : 0 ≤ ∫ x, Real.exp (g x) ∂μ := integral_nonneg fun _ => Real.exp_nonneg _
      exact mul_le_mul (Real.rpow_le_rpow hf₀ hf' (by norm_num))
        (Real.rpow_le_rpow hg₀ hg' (by norm_num)) (Real.rpow_nonneg hg₀ _)
        (Real.rpow_nonneg (Real.exp_nonneg _) _)
    _ = _ := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring


private theorem chess_torus_moment (hChess : LocChessboardLaw.Stmt) (hn : 3 ≤ n)
    (μ : Measure (Config Sites n)) [IsProbabilityMeasure μ]
    (hmap : ∀ o d, μ.map (fun q => q ∘ locBondReflection o d) = μ)
    (hrp : ∀ o d (f : Config Sites n → ℝ), Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
      DependsOn f (locCutHalf o d) → 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ)
    (I : Finset (EdgeOf Sites)) {B c d u M : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hrough : ∫ q, Real.exp (B * ∑ e : EdgeOf Sites, surrogate c d u ‖(T).diff q e‖) ∂μ ≤
      Real.exp ((TileCount : ℝ) * (4 * M))) :
    ∫ q, Real.exp (B / 2 * ∑ e ∈ I, surrogate c d u ‖(T).diff q e‖) ∂μ ≤
      Real.exp (2 * M * I.card) := by
  have hBound := chess_offset_bound hChess hn μ hmap hrp I hB hc hd hu hrough
  have hMem (j : Fin 2) : MemLp (fun q => Real.exp (B * offsetScore I c d u j q / 2))
      (ENNReal.ofReal 2) μ := by
    have hm : Measurable (fun q : Config Sites n => Real.exp (B * offsetScore I c d u j q / 2)) :=
      ((measurable_const.mul (offsetScore_measurable I c d u j)).div_const _).exp
    refine MemLp.of_bound hm.aestronglyMeasurable
      (Real.exp (B / 2 * I.card * (2 * c + 2 * d * u))) (ae_of_all _ fun q => ?_)
    have hsum : offsetScore I c d u j q ≤ ∑ e ∈ I, surrogate c d u ‖(T).diff q e‖ := by
      rw [← offsetScore_add]
      fin_cases j
      · exact le_add_of_nonneg_right (offsetScore_nonneg I hc hd hu 1 q)
      · exact le_add_of_nonneg_left (offsetScore_nonneg I hc hd hu 0 q)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (B / 2 * ∑ e ∈ I, surrogate c d u ‖(T).diff q e‖) := by
        apply Real.exp_le_exp.mpr
        rw [show ∀ x : ℝ, B * x / 2 = B / 2 * x by intro x; ring]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := chordMoment_le_bound T I (by positivity) hc hd hu q
  calc
    _ = ∫ q, Real.exp ((B * offsetScore I c d u 0 q + B * offsetScore I c d u 1 q) / 2) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        dsimp only
        rw [← offsetScore_add]
        congr 1
        ring
    _ ≤ Real.exp ((4 * M * (∑ z, occupied I 0 z) + 4 * M * (∑ z, occupied I 1 z)) / 2) :=
      exp_cauchySchwarz (hMem 0) (hMem 1) (hBound 0) (hBound 1)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [show (4 * M * (∑ z, occupied I 0 z) + 4 * M * (∑ z, occupied I 1 z)) / 2 =
        2 * M * ((∑ z, occupied I 0 z) + (∑ z, occupied I 1 z)) by ring]
      exact mul_le_mul_of_nonneg_left (occupied_sum_le I) (by positivity)

end Tests

private theorem chess_rectangle_moment (hChess : LocChessboardLaw.Stmt) {n t w : ℕ}
    [NeZero t] [NeZero w] (hn : 3 ≤ n) (ht : 4 ∣ t) (hw : 4 ∣ w)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hmap : ∀ o d, μ.map (fun q => q ∘ locBondReflection o d) = μ)
    (hrp : ∀ o d (f : Config (Site t w) n → ℝ), Measurable f → (∃ C, ∀ q, |f q| ≤ C) →
      DependsOn f (locCutHalf o d) → 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ)
    (I : Finset (EdgeOf (Site t w))) {B c d u M : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hrough : ∫ q, Real.exp (B * ∑ e : EdgeOf (Site t w),
        surrogate c d u ‖(Periods.square t w).diff q e‖) ∂μ ≤
      Real.exp (M * Fintype.card (Site t w))) :
    ∫ q, Real.exp (B / 2 * ∑ e ∈ I,
      surrogate c d u ‖(Periods.square t w).diff q e‖) ∂μ ≤ Real.exp (2 * M * I.card) := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hw
  replace ha : t = 2 * a * 2 := by omega
  replace hb : w = 2 * b * 2 := by omega
  subst t w
  let : NeZero a := ⟨fun h => NeZero.ne (2 * a * 2) (by simp [h])⟩
  let : NeZero b := ⟨fun h => NeZero.ne (2 * b * 2) (by simp [h])⟩
  apply chess_torus_moment hChess hn μ hmap hrp I hB hc hd hu hM
  convert hrough using 2
  rw [Fintype.card_prod, ZMod.card, ZMod.card]
  push_cast
  ring

end SigmaModel.LocBonds

namespace SigmaModel

open LocBonds

/-- The subset exponential moment from the full moment and the reflected law (L2772–L2775,
L2799–L2805). -/
theorem LocBondMoment.proof_of (hRough : LocRoughMoment.Stmt)
    (hReflect : LocObservationReflection.Stmt) (hChess : LocChessboardLaw.Stmt)
    (hHistory : LocHistoryMarginals.Stmt) : LocBondMoment.Stmt := by
  intro n L _ hn hL φ A K C_L σ hreg hgrid hgeom hc₁ hcoef P D hP
  obtain ⟨C, B, hC, hB, hRough⟩ := hRough n L hn hL φ A K C_L σ hgeom hc₁ hcoef P D hP
  refine ⟨2 * C, max B 4, by positivity, hB.trans_le (le_max_left ..), ?_⟩
  intro s β b Y i t w _ _ hb₀ hbpos hrange hb h4t h4w
  dsimp only
  intro hav I
  let X := rectChain (towerSide L t i) (towerSide L w i)
  let μ := X.locMarginal (n := n) K.grid b β i
  have hcompat : X.IsCompatible K.grid i := by
    rw [hgrid]
    exact rectChain_isCompatible φ L _ _ i
      (fun _ hj => towerSide_eq_mul L t hj) (fun _ hj => towerSide_eq_mul L w hj)
  have hprefix j (hj : j < i) : (K.grid j).IsRegular A ∧ 0 < b j :=
    ⟨by rw [hgrid]; exact hreg, hbpos j hj⟩
  let : IsProbabilityMeasure μ :=
    ((hHistory n hn K.grid A b β i X hcompat hprefix).2
      ⟨i, Nat.lt_succ_self _⟩).2.2.1
  have hd : 0 < K.geom.dStar := hgeom.pos.1
  have hc : 0 < K.geom.c₀ := by linarith [hgeom.pos.2.1]
  have hB' : B ≤ b i := (le_max_left ..).trans hb
  have hb₄ : 4 ≤ b i := (le_max_right ..).trans hb
  have hb' : 0 < b i := by linarith
  have hh : 1 < s.h i := by linarith [hrange.2.2.2.2.2.2]
  have hu : 0 ≤ s.u i := by
    change 0 ≤ Real.log (s.h i) ^ s.P / √(s.h i)
    exact div_nonneg (Real.rpow_nonneg (Real.log_pos hh).le _) (Real.sqrt_nonneg _)
  have hβ : 0 < β := by
    rw [← hb₀]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · simpa only [hi] using hb'
    · exact hbpos 0 hi
  have h3t : 3 ≤ t := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos t) h4t)
  have h3w : 3 ≤ w := (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos w) h4w)
  have heven {v : ℕ} (hv : 4 ∣ v) : Even v := by
    obtain ⟨a, ha⟩ := hv
    exact ⟨2 * a, by omega⟩
  have href o d := hReflect n L hn hL φ A hreg β hβ b i hbpos t w h3t h3w o d
    (by split <;> first | exact heven h4t | exact heven h4w)
  have hm : ∀ o d, μ.map (fun q => q ∘ locBondReflection o d) = μ := by
    intro o d
    change (X.locMarginal K.grid b β i).map _ = X.locMarginal K.grid b β i
    rw [hgrid]
    exact (href o d).1
  have hp o d (f : Config (X.Grp i) n → ℝ) (hf : Measurable f) (hf' : ∃ C, ∀ q, |f q| ≤ C)
      (hdep : DependsOn f (locCutHalf o d)) : 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂μ := by
    change 0 ≤ ∫ q, f q * f (q ∘ locBondReflection o d) ∂X.locMarginal K.grid b β i
    rw [hgrid]
    exact (href o d).2 f hf hf' hdep
  have hrough := hRough s β b Y i X hcompat hprefix hb₀ hrange hB' hav
  have h4T : 4 ∣ towerSide L t i i := by simpa [towerSide] using h4t
  have h4W : 4 ∣ towerSide L w i i := by simpa [towerSide] using h4w
  have hM : 0 ≤ C * Real.log (b i) := mul_nonneg hC.le (Real.log_nonneg (by linarith))
  have hrough' : ∫ q, Real.exp (b i * ∑ e : EdgeOf (X.Grp i),
      surrogate K.geom.c₀ K.geom.dStar (s.u i) ‖(X.per i).diff q e‖) ∂μ ≤
        Real.exp ((C * Real.log (b i)) * Fintype.card (X.Grp i)) := by
    exact hrough.trans (Real.exp_le_exp.mpr (by ring_nf; rfl))
  have hcM := chess_rectangle_moment hChess hn h4T h4W μ hm hp I hb'.le hc.le hd.le hu hM hrough'
  exact hcM.trans (Real.exp_le_exp.mpr (by ring_nf; rfl))

end SigmaModel
