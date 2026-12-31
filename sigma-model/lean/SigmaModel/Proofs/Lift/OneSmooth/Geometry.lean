module

public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-! LiftOneSmooth (L4018–L4020): coherence of a receiving completion on the
closed chord window. -/

public section

namespace SigmaModel.LiftOneSmoothProof

open LiftOneProof Tools LiftEdge
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

/-- The geometric scales for the closed receiving patch. -/
structure Geometry (D : LiftStepData n L) (X : TorusChain) (i : ℕ) (Q : ℝ) where
  phi : ℝ → ℝ
  grid : D.grid = ordinaryGrid phi L
  period : LiftPatchPeriod D X i
  log : 16 ≤ Real.log D.strength
  ratio : D.strength ≤ Q * D.nextStrength
  ratio_one : 1 ≤ Q
  ratio_log : 16 * Q ≤ Real.log D.strength ^ 30
  scale : Real.log D.strength ^ 60 ≤ Real.sqrt D.strength

variable {Q : ℝ} (H : Geometry D X i Q)

abbrev Geometry.s (_H : Geometry D X i Q) := Real.log D.strength

include H

omit [NeZero L] in
theorem Geometry.log_one : 1 ≤ H.s := by linarith [H.log]

omit [NeZero L] in
theorem Geometry.positive : 0 < D.strength := by
  apply Real.sqrt_pos.mp
  exact (pow_pos (zero_lt_one.trans_le H.log_one) _).trans_le H.scale

omit [NeZero L] in
theorem Geometry.next_positive : 0 < D.nextStrength := by
  by_contra! h
  exact (not_lt_of_ge (H.ratio.trans (mul_nonpos_of_nonneg_of_nonpos
    (zero_le_one.trans H.ratio_one) h))) H.positive

omit [NeZero L] in
theorem Geometry.sqrt_ratio : Real.sqrt D.strength ≤ Q * Real.sqrt D.nextStrength := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity [H.ratio_one])).mp
  rw [mul_pow, Real.sq_sqrt H.positive.le, Real.sq_sqrt H.next_positive.le]
  refine H.ratio.trans (mul_le_mul_of_nonneg_right ?_ H.next_positive.le)
  nlinarith [H.ratio_one]

/-- The patch walk depends only on the grid, period and input strength.
Use the existing path geometry with the output scale set to the input scale. -/
def Geometry.walkPatch : LiftEdge.Patch
    ({ D with nextStrength := D.strength } : LiftStepData n L) X i :=
  { phi := H.phi
    grid := H.grid
    period := H.period
    side := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    log := H.log
    next := by change D.strength / 2 ≤ D.strength; linarith [H.positive]
    scale := (pow_le_pow_right₀ H.log_one (by decide : 45 ≤ 60)).trans H.scale }

omit H in
@[expose] def ClosedChords (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : Prop :=
  ∀ a, X.liftPatchChords D.grid D.strength D.nextStrength i (patch D X i x)
    q V a ≤ 2 * Real.log D.strength

private theorem Geometry.output_distance (x : X.Grp i) (Z : X.Grp (i + 1))
    (hZ : Z ∈ patch D X i x) :
    (X.per (i + 1)).dist ((X.per i).blockOf D.grid (X.per (i + 1)) x) Z ≤ H.s ^ 14 + 1 := by
  have hh := LiftChordProof.parentDist_lower X H.walkPatch.lawful i H.period.1 x Z
  have hside : D.grid.side = L := by rw [H.grid]; rfl
  rw [hside] at hh
  have hpatch : X.liftParentDist D.grid i x Z ≤ H.s ^ 14 := by
    simpa [patch, TorusChain.liftBlocks] using hZ
  let d := (X.per (i + 1)).dist ((X.per i).blockOf D.grid (X.per (i + 1)) x) Z
  change d * (L : ℝ) ≤ _ at hh
  have hL : (1 : ℝ) ≤ L := H.walkPatch.side
  by_cases hpos : 0 ≤ d - 1
  · nlinarith [mul_le_mul_of_nonneg_left hL hpos]
  · linarith [show 0 ≤ H.s ^ 14 by positivity [H.log_one]]

private theorem Geometry.output_path (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedChords (D := D) x q V)
    (Z : X.Grp (i + 1)) (hZ : Z ∈ patch D X i x) :
    Real.sqrt D.strength * ‖(V Z : Amb n) -
      V ((X.per i).blockOf D.grid (X.per (i + 1)) x)‖ ≤ H.s ^ 45 := by
  let U := X.per (i + 1)
  let o := anchor D X i x
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V (U.proj (o + w)) : Amb n)
  obtain ⟨v, hv, hlen, hmem⟩ := H.walkPatch.patch_walk x Z hZ
  have hlen' : euclNorm v ≤ 2 + U.dist ((X.per i).blockOf D.grid U x) Z :=
    le_of_mul_le_mul_left hlen (by exact_mod_cast NeZero.pos L : 0 < (L : ℝ))
  change U.proj (o + v) = Z at hv
  have hs0 : 0 ≤ H.s := zero_le_one.trans H.log_one
  have hpath := box_chord f v (u := 2 * H.s) (by positivity)
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i + 1)) := (U.proj (o + w), j)
      have he : e.1 ∈ patch D X i x := hmem w hw
      have htip : U.tip e = U.proj (o + (w + unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have ht' : U.tip e ∈ patch D X i x := htip ▸ hmem _ ht
      have hh := h (Sum.inr (Sum.inl e))
      change (X.per (i + 1)).tip e ∈ patch D X i x at ht'
      simp only [TorusChain.liftPatchChords, he, ht', and_self, ite_true] at hh
      dsimp [f]
      rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hh)
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength *
      ‖(V Z : Amb n) - V ((X.per i).blockOf D.grid U x)‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hd := H.output_distance x Z hZ
  have hpow : 1 ≤ H.s ^ 14 := one_le_pow₀ H.log_one
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  have hstep' : (stepNorm v : ℝ) ≤ 8 * H.s ^ 14 := by linarith
  calc
    _ ≤ (Q * Real.sqrt D.nextStrength) * _ :=
      mul_le_mul_of_nonneg_right H.sqrt_ratio (norm_nonneg _)
    _ ≤ Q * (2 * H.s * stepNorm v) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpath (by linarith [H.ratio_one])
    _ ≤ Q * (2 * H.s * (8 * H.s ^ 14)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep' (by positivity))
        (zero_le_one.trans H.ratio_one)
    _ = (16 * Q) * H.s ^ 15 := by ring
    _ ≤ H.s ^ 30 * H.s ^ 15 := mul_le_mul_of_nonneg_right H.ratio_log (by positivity)
    _ = H.s ^ 45 := by ring

theorem Geometry.complete_output (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedChords (D := D) x q V)
    (j : AuxCoarse D) :
    Real.sqrt D.strength * ‖(completeV D X i x V j : Amb n) -
      V ((X.per i).blockOf D.grid (X.per (i + 1)) x)‖ ≤ H.s ^ 45 := by
  classical
  unfold completeV
  split_ifs with hj
  · exact H.output_path x q V h _ hj
  · change Real.sqrt D.strength * ‖(V ((X.per i).blockOf D.grid (X.per (i + 1)) x) :
      Amb n) - V ((X.per i).blockOf D.grid (X.per (i + 1)) x)‖ ≤ _
    simp [show 0 ≤ H.s ^ 45 by positivity [H.log_one]]

theorem Geometry.complete_parent (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedChords (D := D) x q V)
    (y : AuxFine D) :
    Real.sqrt D.strength * ‖(completeQ D X i x q V y : Amb n) -
      completeV D X i x V (D.chart.parent y)‖ ≤ 2 * H.s := by
  classical
  unfold completeQ
  split_ifs with hy
  · have hp := parent_pull D X i H.walkPatch.lawful H.period x y
    have hv : completeV D X i x V (D.chart.parent y) =
        V ((X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x y)) := by
      unfold completeV
      rw [← hp, ite_eq_left hy]
    rw [hv]
    have hh := h (Sum.inr (Sum.inr (pullFine D X i x y)))
    simpa [TorusChain.liftPatchChords, TorusChain.liftBlockSites, hy,
      TorusChain.liftParentChord] using hh
  · simp [show 0 ≤ 2 * H.s by positivity [H.log_one]]

omit [NeZero L] in
private theorem Geometry.short_of_scaled (e v : Sph n)
    (h : Real.sqrt D.strength * ‖(v : Amb n) - e‖ ≤ H.s ^ 60) :
    0 < inner ℝ (e : Amb n) (v : Amb n) := by
  have hr := Real.sqrt_pos.mpr H.positive
  have hch : ‖(v : Amb n) - e‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hr
    simpa only [mul_one] using h.trans H.scale
  exact lt_of_lt_of_le (by norm_num) (inner_ge_half_of_chord e v hch)

theorem Geometry.coherent (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedChords (D := D) x q V) :
    LiftCoherentPair D (V ((X.per i).blockOf D.grid (X.per (i + 1)) x))
      (completeQ D X i x q V) (completeV D X i x V) := by
  let p := V ((X.per i).blockOf D.grid (X.per (i + 1)) x)
  let U := completeV D X i x V
  let u := completeQ D X i x q V
  have hV j := H.complete_output x q V h j
  have hu y := H.complete_parent x q V h y
  have hs : 1 ≤ H.s := H.log_one
  have hsmall : 2 * H.s ≤ H.s ^ 60 := by
    calc
      _ ≤ H.s ^ 2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hpow : H.s ^ 45 ≤ H.s ^ 60 := pow_le_pow_right₀ hs (by decide)
  have hcoord (e v : Sph n) :
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (v : Amb n)‖ ≤
        Real.sqrt D.strength * ‖(v : Amb n) - e‖ := by
    rw [spinNoise, inv_inv]
    exact chartCoord_norm_le_chord D.strength e v
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact ⟨H.short_of_scaled p (U j) ((hV j).trans hpow),
      (hcoord p (U j)).trans (hV j)⟩
  · intro y
    exact H.short_of_scaled (U (D.chart.parent y)) (u y) ((hu y).trans hsmall)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change ‖((spinNoise D.strength)⁻¹ •
      Bg.spinProj (U (D.chart.parent a.1) : Amb n) (u a.1 : Amb n) : Amb n) a.2‖ ≤ _
    exact (PiLp.norm_apply_le _ a.2).trans
      ((hcoord _ _).trans ((hu a.1).trans (by
        gcongr; exact le_self_pow₀ hs (by decide))))

private theorem Geometry.card_ball_bound {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (x : G) (S : Finset G)
    (h : ∀ y ∈ S, (T.graphDist x y : ℝ) ≤ 8 * (L : ℝ) * H.s ^ 14) :
    (S.card : ℝ) ≤ 400 * (L : ℝ) ^ 2 * D.strength := by
  classical
  let R := 8 * (L : ℝ) * H.s ^ 14
  have hL : (1 : ℝ) ≤ L := H.walkPatch.side
  have hR : 8 ≤ R := by dsimp [R]; nlinarith [one_le_pow₀ H.log_one (n := 14)]
  have hcard : S.card ≤ (2 * ⌈R⌉₊ + 1) ^ 2 :=
    (Finset.card_le_card (show S ⊆ Finset.univ.filter
      (fun y => T.graphDist x y ≤ ⌈R⌉₊) from fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.cast_le.mp ((h y hy).trans (Nat.le_ceil _)))).trans
      (graphBall_card_le T x ⌈R⌉₊)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ R by linarith)).le
  have hs : H.s ^ 28 ≤ D.strength := by
    have ht := (sq_le_sq₀ (by positivity : 0 ≤ H.s ^ 60) (Real.sqrt_nonneg _)).mpr H.scale
    rw [Real.sq_sqrt H.positive.le, ← pow_mul] at ht
    exact (pow_le_pow_right₀ H.log_one (by decide : 28 ≤ 60 * 2)).trans ht
  calc
    _ ≤ (2 * (⌈R⌉₊ : ℝ) + 1) ^ 2 := by exact_mod_cast hcard
    _ ≤ (20 * (L : ℝ) * H.s ^ 14) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [R] at hceil
      nlinarith [one_le_pow₀ H.log_one (n := 14)]
    _ = 400 * (L : ℝ) ^ 2 * H.s ^ 28 := by ring
    _ ≤ _ := by gcongr

theorem Geometry.patch_card (x : X.Grp i) :
    ((patch D X i x).card : ℝ) ≤ 400 * (L : ℝ) ^ 2 * D.strength := by
  apply H.card_ball_bound (X.per (i + 1)) ((X.per i).blockOf D.grid (X.per (i + 1)) x)
  intro Z hZ
  have h := H.output_distance x Z hZ
  have ht := graphDist_le_two_dist (X.per (i + 1))
    ((X.per i).blockOf D.grid (X.per (i + 1)) x) Z
  have hL := H.walkPatch.side
  have hs := one_le_pow₀ H.log_one (n := 14)
  nlinarith

theorem Geometry.blockSites_card (x : X.Grp i) :
    ((X.liftBlockSites D.grid i (patch D X i x)).card : ℝ) ≤
      400 * (L : ℝ) ^ 2 * D.strength := by
  classical
  apply H.card_ball_bound (X.per i) x
  intro y hy
  have hy' : (X.per i).blockOf D.grid (X.per (i + 1)) y ∈ patch D X i x := by
    simpa [TorusChain.liftBlockSites] using hy
  have h := H.output_distance x _ hy'
  have ht := graphDist_le_two_dist (X.per i) x y
  have hf := H.walkPatch.fineDist_upper x y
  change (X.per i).dist x y ≤ (L : ℝ) *
    (2 + (X.per (i + 1)).dist ((X.per i).blockOf D.grid (X.per (i + 1)) x)
      ((X.per i).blockOf D.grid (X.per (i + 1)) y)) at hf
  have hL := H.walkPatch.side
  have hs := one_le_pow₀ H.log_one (n := 14)
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (L : ℝ) by positivity)]

end

end SigmaModel.LiftOneSmoothProof
