module

public import SigmaModel.Proofs.Pin.Patch.Range
public import SigmaModel.Proofs.Pin.Patch.Paths
public import SigmaModel.Proofs.Lift.OneSmooth.Geometry

/-! PinPatchTensor, L4521: coherence on the closed support of the two-site cutoff. -/

public section

namespace SigmaModel.PinPatch

open Tools LiftOneProof LiftEdge
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "T" => X.per i
local notation "U" => X.per (i + 1)

variable (H : LiftEdge.Patch D X i)

@[expose] def ClosedWindow (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : Prop :=
  ∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i
    (blocks D X i x y) q V e ≤ 2 * s

include H in
theorem output_path (x y a : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedWindow (D := D) x y q V)
    (Z : X.Grp (i + 1)) (hZ : Z ∈ X.liftBlocks D.grid i a (s ^ 20))
    (ha : X.liftBlocks D.grid i a (s ^ 20) ⊆ blocks D X i x y) :
    Real.sqrt D.strength * ‖(V Z : Amb n) - V ((T).blockOf D.grid U a)‖ ≤ 32 * s ^ 21 := by
  let o := anchor D X i a
  let f := fun w : Lattice => Real.sqrt D.nextStrength • (V ((U).proj (o + w)) : Amb n)
  obtain ⟨v, hv, hlen, hmem⟩ := block_walk H (s ^ 20) a Z hZ
  have hlen' : euclNorm v ≤ 2 + (U).dist ((T).blockOf D.grid U a) Z :=
    le_of_mul_le_mul_left hlen (by exact_mod_cast NeZero.pos L : 0 < (L : ℝ))
  change (U).proj (o + v) = Z at hv
  have hs : 1 ≤ s := by linarith [H.log]
  have hpath := box_chord f v (u := 2 * s) (by positivity)
    (fun w j hw ht => by
      let e : EdgeOf (X.Grp (i + 1)) := ((U).proj (o + w), j)
      have he : e.1 ∈ blocks D X i x y := ha (hmem w hw)
      have htip : (U).tip e = (U).proj (o + (w + unitStep j)) := by
        simp [e, Periods.tip, Periods.step, map_add, add_assoc]
      have ht' : (U).tip e ∈ blocks D X i x y := htip ▸ ha (hmem _ ht)
      have hh := h (Sum.inr (Sum.inl e))
      simp only [TorusChain.liftPatchChords, he, ht', and_self, ite_true] at hh
      dsimp [f]
      rw [← htip, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hh)
  have hh : ‖f v - f 0‖ = Real.sqrt D.nextStrength *
      ‖(V Z : Amb n) - V ((T).blockOf D.grid U a)‖ := by
    dsimp [f]
    rw [hv, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hh] at hpath
  have hd := LiftChordProof.parentDist_lower X H.lawful i H.period.1 a Z
  rw [H.side_eq] at hd
  have hpatch : X.liftParentDist D.grid i a Z ≤ s ^ 20 := by
    simpa [TorusChain.liftBlocks] using hZ
  have hd' : (U).dist ((T).blockOf D.grid U a) Z ≤ s ^ 20 + 1 := by
    by_cases hpos : 0 ≤ (U).dist ((T).blockOf D.grid U a) Z - 1
    · nlinarith [mul_le_mul_of_nonneg_left H.side hpos]
    · linarith [one_le_pow₀ hs (n := 20)]
  have hstep := (DriftHighPrediction.stepNorm_le_two_eucl v).trans
    (mul_le_mul_of_nonneg_left hlen' (by norm_num))
  have hstep' : (stepNorm v : ℝ) ≤ 8 * s ^ 20 := by
    linarith [one_le_pow₀ hs (n := 20)]
  have hnext : 0 < D.nextStrength := by linarith [H.next, H.strength_pos]
  have hratio : Real.sqrt D.strength ≤ 2 * Real.sqrt D.nextStrength := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt H.strength_pos.le, Real.sq_sqrt hnext.le]
    nlinarith [H.next]
  calc
    _ ≤ (2 * Real.sqrt D.nextStrength) * _ :=
      mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    _ ≤ 2 * (2 * s * stepNorm v) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpath (by norm_num)
    _ ≤ 2 * (2 * s * (8 * s ^ 20)) := by gcongr
    _ = _ := by ring

include H in
theorem complete_output (hside : (L : ℝ) ≤ s) (x y : X.Grp i)
    (hd : (T).dist x y ≤ s ^ 13) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedWindow (D := D) x y q V) (j : AuxCoarse D) :
    Real.sqrt D.strength * ‖(completeV D X i x y V j : Amb n) -
      V ((T).blockOf D.grid U x)‖ ≤ s ^ 45 := by
  classical
  have hs : 1 ≤ s := by linarith [H.log]
  have hpow : 64 * s ^ 21 ≤ s ^ 45 := by
    calc
      _ ≤ s ^ 2 * s ^ 21 := mul_le_mul_of_nonneg_right (by nlinarith [H.log]) (by positivity)
      _ = s ^ 23 := by ring
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  unfold completeV
  split_ifs with hj
  · have hj' : pull D X i x j ∈ X.liftBlocks D.grid i x (s ^ 20) ∨
        pull D X i x j ∈ X.liftBlocks D.grid i y (s ^ 20) := Finset.mem_union.mp hj
    rcases hj' with hx | hy
    · exact (output_path H x y x q V h _ hx Finset.subset_union_left).trans
        (by linarith [show 0 ≤ s ^ 21 by positivity])
    · have hp : (T).blockOf D.grid U y ∈ X.liftBlocks D.grid i x (s ^ 20) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hp := parentDist_triangle X D.grid i H.period.1 x y ((T).blockOf D.grid U y)
        have hn := place_near_parent H.lawful T U H.period.1 y
        rw [← LiftChordProof.parentDist_eq_place X D.grid i H.period.1, H.side_eq] at hn
        exact hp.trans (by
          have h1 := pow_le_pow_right₀ hs (show 1 ≤ 13 by decide)
          have h2 := pow_le_pow_right₀ hs (show 14 ≤ 20 by decide)
          have h3 : 2 * s ^ 13 ≤ s ^ 14 := by
            rw [pow_succ]
            nlinarith [mul_nonneg (show 0 ≤ s - 2 by linarith [H.log])
              (show 0 ≤ s ^ 13 by positivity)]
          linarith)
      have h1 := output_path H x y y q V h _ hy Finset.subset_union_right
      have h2 := output_path H x y x q V h _ hp Finset.subset_union_left
      calc
        _ ≤ Real.sqrt D.strength *
            (‖(V (pull D X i x j) : Amb n) - V ((T).blockOf D.grid U y)‖ +
              ‖(V ((T).blockOf D.grid U y) : Amb n) - V ((T).blockOf D.grid U x)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (Real.sqrt_nonneg _)
        _ ≤ 64 * s ^ 21 := by rw [mul_add]; linarith
        _ ≤ _ := hpow
  · change Real.sqrt D.strength * ‖(V ((T).blockOf D.grid U x) : Amb n) -
      V ((T).blockOf D.grid U x)‖ ≤ _
    simp [show 0 ≤ s ^ 45 by positivity]

include H in
theorem complete_parent (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedWindow (D := D) x y q V) (j : AuxFine D) :
    Real.sqrt D.strength * ‖(completeQ D X i x y q V j : Amb n) -
      completeV D X i x y V (D.chart.parent j)‖ ≤ 2 * s := by
  classical
  unfold completeQ
  split_ifs with hj
  · have hp := LiftOneProof.parent_pull D X i H.lawful H.period x j
    have hv : completeV D X i x y V (D.chart.parent j) =
        V ((T).blockOf D.grid U (pullFine D X i x j)) := by
      unfold completeV
      rw [← hp, ite_eq_left hj]
    rw [hv]
    have hh := h (Sum.inr (Sum.inr (pullFine D X i x j)))
    simpa [TorusChain.liftPatchChords, TorusChain.liftBlockSites, hj,
      TorusChain.liftParentChord] using hh
  · simp [show 0 ≤ 2 * s by linarith [H.log]]

include H in
theorem coherent (hside : (L : ℝ) ≤ s) (x y : X.Grp i)
    (hd : (T).dist x y ≤ s ^ 13) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (h : ClosedWindow (D := D) x y q V) :
    LiftCoherentPair D (V ((T).blockOf D.grid U x))
      (completeQ D X i x y q V) (completeV D X i x y V) := by
  let p := V ((T).blockOf D.grid U x)
  let W := completeV D X i x y V
  let u := completeQ D X i x y q V
  have hV j := complete_output H hside x y hd q V h j
  have hu j := complete_parent H x y q V h j
  have hs : 1 ≤ s := by linarith [H.log]
  have hsmall : 2 * s ≤ s ^ 45 := by
    calc
      _ ≤ s ^ 2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hshort (e v : Sph n) (h : Real.sqrt D.strength * ‖(v : Amb n) - e‖ ≤ s ^ 45) :
      0 < inner ℝ (e : Amb n) (v : Amb n) := by
    have hr := Real.sqrt_pos.mpr H.strength_pos
    have hch : ‖(v : Amb n) - e‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ hr
      simpa only [mul_one] using h.trans H.scale
    exact lt_of_lt_of_le (by norm_num) (inner_ge_half_of_chord e v hch)
  have hcoord (e v : Sph n) :
      ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (v : Amb n)‖ ≤
        Real.sqrt D.strength * ‖(v : Amb n) - e‖ := by
    rw [spinNoise, inv_inv]
    exact chartCoord_norm_le_chord D.strength e v
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact ⟨hshort p (W j) (hV j), (hcoord p (W j)).trans
      ((hV j).trans (pow_le_pow_right₀ hs (by decide)))⟩
  · intro j
    exact hshort (W (D.chart.parent j)) (u j) ((hu j).trans hsmall)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change ‖((spinNoise D.strength)⁻¹ •
      Bg.spinProj (W (D.chart.parent a.1) : Amb n) (u a.1 : Amb n) : Amb n) a.2‖ ≤ _
    exact (PiLp.norm_apply_le _ a.2).trans
      ((hcoord _ _).trans ((hu a.1).trans (by
        gcongr; exact le_self_pow₀ hs (by decide))))

end

end SigmaModel.PinPatch

