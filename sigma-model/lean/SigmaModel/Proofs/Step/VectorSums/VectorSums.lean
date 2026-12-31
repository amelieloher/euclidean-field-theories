module

public import SigmaModel.Statements.Step.FormalSums
public import SigmaModel.Proofs.Step.FormalBounds.KernelBounds
public import SigmaModel.Proofs.Step.FormalBounds.SpinNorm
public import SigmaModel.Proofs.Step.VectorSums.KernelNorms
public import SigmaModel.Proofs.Step.VectorSums.PathSums
import Mathlib.Tactic.Ring

/-!
# FormalVectorSums and FormalPrimitiveSums

Absolute coefficient sums in the formal fields and determinant and tangent paths
(L1904–L1928, L1943, L1962).
-/

public section

namespace SigmaModel

open FormalBoundsEstimates ObsFold

namespace VectorSums

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private structure KernelBounds (I : FormalInput G G') : Prop where
  pred : AbsBound I.ops.pred
  avg : AbsBound I.ops.avg
  cov : AbsBound I.ops.cov
  rows : AbsBound I.rows
  rows' : AbsBound I.rows'
  full : AbsBound I.full
  isoM : AbsBound I.ops.isoM
  isoN : AbsBound I.ops.isoN
  prec : AbsBound I.prec

private theorem abs_of_dist {A D : Type} {K : A → D → ℝ} (T : Periods G)
    (s : A → G) (t : D → G) {c R C : ℝ} (hc : 0 ≤ c)
    (h : KernelLe (fun x y => T.dist (s x) (t y)) c K R C) : AbsBound K :=
  AbsBound.of_weighted hc (fun _ _ => ObsEnergy.dist_nonneg T _ _) h

private theorem kernelBounds (I : FormalInput G G') {c B : ℝ} (hc : 0 ≤ c)
    (h : I.ops.SmallOn I.grid I.fine I.coarse c B) : KernelBounds I := by
  have hB : 0 ≤ B := (tsum_nonneg (fun _ => by positivity)).trans (h.cov.1 0).2
  exact ⟨abs_of_dist I.fine id (I.fine.blockBase I.grid I.coarse) hc h.pred,
    abs_of_dist I.fine (I.fine.blockBase I.grid I.coarse) id hc h.avg,
    abs_of_dist I.fine id id hc h.cov,
    abs_of_dist I.fine rowSite id hc (rowKernel_full_bound I.fine hc hB h.root),
    abs_of_dist I.coarse rowSite id hc (rowKernel_full_bound I.coarse hc hB h.root'),
    abs_of_dist I.fine (Sum.elim rowSite (I.fine.blockBase I.grid I.coarse)) id hc
      (full_kernel_bound I hc hB h),
    abs_of_dist I.fine (Sum.elim rowSite (I.fine.blockBase I.grid I.coarse))
      (I.fine.blockBase I.grid I.coarse ∘ rowSite) hc h.isoM,
    abs_of_dist I.coarse (Sum.elim rowSite id) rowSite hc h.isoN,
    abs_of_dist I.fine id id hc (prec_kernel_bound I hc hB h)⟩

private abbrev Budget {X X' A : Type} (U : A → FormalVec X X') : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ i, VectorNormLe (U i) (fun _ => 1) N

private theorem budget_kernel {X X' A B : Type} {K : A → B → ℝ}
    {U : B → FormalVec X X'} (hK : AbsBound K) (hU : Budget U) :
    FormalVec.HasKernelSums K U ∧ Budget (kerVec K U) := by
  obtain ⟨N, hN, hU⟩ := hU
  exact hK.vectorNormLe (fun _ => le_rfl) hN hU

private theorem budget_outSpin {X X' : Type} :
    Budget (outSpin : X' → FormalVec X X') := by
  refine ⟨17000, by norm_num, fun Y => ?_⟩
  simpa only [one_pow, mul_one] using outSpin_bound (fun _ => le_rfl) rfl Y

private theorem budget_ref (I : FormalInput G G') : Budget I.ref := by
  obtain ⟨N, hN, h⟩ := budget_outSpin (X := G) (X' := G')
  exact ⟨N, hN, fun x => h (I.parent x)⟩

private theorem budget_sub {X X' A : Type} {U V : A → FormalVec X X'}
    (hU : Budget U) (hV : Budget V) : Budget (fun i => U i - V i) := by
  obtain ⟨N, hN, hU⟩ := hU
  obtain ⟨M, hM, hV⟩ := hV
  exact ⟨N + M, add_nonneg hN hM, fun i => vec_sub (fun _ => le_rfl) (hU i) (hV i)⟩

private theorem budget_join {X X' A B : Type} {U : A → FormalVec X X'}
    {V : B → FormalVec X X'} (hU : Budget U) (hV : Budget V) : Budget (Sum.elim U V) := by
  obtain ⟨N, hN, hU⟩ := hU
  obtain ⟨M, hM, hV⟩ := hV
  refine ⟨N + M, add_nonneg hN hM, ?_⟩
  rintro (i | i)
  · exact vec_mono (hU i) (le_add_of_nonneg_right hM)
  · exact vec_mono (hV i) (le_add_of_nonneg_left hN)

private theorem budget_tang {X X' A : Type} {T U : A → FormalVec X X'}
    (hT : Budget T) (hU : Budget U) : Budget (fun i => formalTang (T i) (U i)) := by
  obtain ⟨N, hN, hT⟩ := hT
  obtain ⟨M, hM, hU⟩ := hU
  exact ⟨_, by positivity, fun i => vec_tang (fun _ => le_rfl) (hT i) (hU i)⟩

private theorem budget_neg {X X' A : Type} {U : A → FormalVec X X'}
    (hU : Budget U) : Budget (fun i => -U i) := by
  obtain ⟨N, hN, hU⟩ := hU
  exact ⟨N, hN, fun i => vec_neg (hU i)⟩

private theorem budget_chart (I : FormalInput G G') (hmean : Budget I.mean) :
    Budget I.chart := by
  obtain ⟨N, hN, hmean⟩ := hmean
  obtain ⟨R, hR, href⟩ := budget_ref I
  refine ⟨N + 8 * (1 * (1 + 8 * ((64 * (R * 1)) * R))), by positivity, fun x => ?_⟩
  exact vec_add (fun _ => le_rfl) (hmean x)
    (vec_formal_smul (trunc_g (fun _ => zero_le_one))
      (vec_tang (fun _ => le_rfl) (href x) (vec_leg (fun _ => le_rfl) (.noise x))))

private theorem budget_fineSpin (I : FormalInput G G') (hchart : Budget I.chart) :
    Budget I.fineSpin := by
  obtain ⟨N, hN, hchart⟩ := hchart
  obtain ⟨R, hR, href⟩ := budget_ref I
  refine ⟨8 * ((1 + (64 * (N * N)) / 2 + (64 * (N * N)) ^ 2 +
    4 * (64 * (N * N)) ^ 3) * R) + N, by positivity, fun x => ?_⟩
  exact vec_add (fun _ => le_rfl)
    (vec_formal_smul (trunc_sqrt (trunc_dot (fun _ => le_rfl) (hchart x) (hchart x)))
      (href x)) (hchart x)

private theorem budget_blockDir (I : FormalInput G G') (h : Budget I.blockMean) :
    Budget I.blockDir := by
  obtain ⟨N, hN, h⟩ := h
  let D := 1 + 64 * (N * N)
  refine ⟨8 * ((1 + D / 2 + 3 * D ^ 2 + 20 * D ^ 3) * N), by dsimp [D]; positivity,
    fun Y => ?_⟩
  exact vec_formal_smul (trunc_invSqrt (trunc_sub (trunc_one (fun _ => zero_le_one))
    (trunc_dot (fun _ => le_rfl) (h Y) (h Y)))) (h Y)

private structure AffineBounds (I : FormalInput G G') : Prop where
  dual : Budget I.dual
  carry : Budget I.carry
  mean : Budget I.mean
  dualSums : FormalVec.HasKernelSums I.rows' (outSpin : G' → FormalVec G G')
  carrySums : FormalVec.HasKernelSums I.ops.isoM I.dual
  refSums : FormalVec.HasKernelSums I.rows I.ref
  offsetSums : FormalVec.HasKernelSums (kerT I.full) I.offset
  meanSums : FormalVec.HasKernelSums I.ops.cov
    (fun y => formalTang (I.ref y) (kerVec (kerT I.full) I.offset y))

private theorem affineBounds (I : FormalInput G G') (h : KernelBounds I) :
    AffineBounds I := by
  have href := budget_ref I
  obtain ⟨hsref, hrows⟩ := budget_kernel h.rows href
  obtain ⟨hsdual, hdual⟩ := budget_kernel h.rows' budget_outSpin
  obtain ⟨hscarry, hcarry⟩ := budget_kernel h.isoM hdual
  have hoffset : Budget I.offset := by
    unfold FormalInput.offset FormalInput.physicalAt
    exact budget_sub (budget_join hrows (budget_sub budget_outSpin budget_outSpin)) hcarry
  obtain ⟨hsoff, hoff⟩ := budget_kernel h.full.transpose hoffset
  obtain ⟨hsm, hm⟩ := budget_kernel h.cov (budget_tang href hoff)
  exact ⟨hdual, hcarry, budget_neg (budget_tang href hm), hsdual, hscarry, hsref, hsoff, hsm⟩

private theorem sampleSums (I : FormalInput G G') (h : KernelBounds I)
    (a : AffineBounds I) :
    FormalVec.HasKernelSums I.rows I.fineSpin ∧
    FormalVec.HasKernelSums I.full I.mean ∧ FormalVec.HasKernelSums I.full I.chart ∧
    FormalVec.HasKernelSums I.ops.avg I.fineSpin ∧
    FormalVec.HasKernelSums (kerT I.ops.isoM)
      (Sum.elim (kerVec I.rows I.fineSpin) fun Y => outSpin Y - I.blockDir Y) := by
  have hchart := budget_chart I a.mean
  have hfine := budget_fineSpin I hchart
  obtain ⟨hsrows, hrows⟩ := budget_kernel h.rows hfine
  obtain ⟨hsavg, havg⟩ := budget_kernel h.avg hfine
  have hdir := budget_blockDir I havg
  exact ⟨hsrows, (budget_kernel h.full a.mean).1, (budget_kernel h.full hchart).1,
    hsavg, (budget_kernel h.isoM.transpose
      (budget_join hrows (budget_sub budget_outSpin hdir))).1⟩

end VectorSums

theorem FormalVectorSums.proof : FormalVectorSums.Stmt := by
  intro G G' _ _ I c B hc _ _ h
  have k := VectorSums.kernelBounds I hc.le h
  have a := VectorSums.affineBounds I k
  obtain ⟨hrows, hmean, hchart, havg, hsample⟩ := VectorSums.sampleSums I k a
  obtain ⟨hn, hnvec⟩ := VectorSums.budget_kernel k.isoN a.dual
  exact ⟨(VectorSums.budget_kernel k.pred VectorSums.budget_outSpin).1,
    a.refSums, hrows, a.dualSums, a.carrySums, a.offsetSums, a.meanSums,
    hmean, hchart, havg, hsample, (VectorSums.budget_kernel k.isoM.transpose a.carry).1,
    hn, (VectorSums.budget_kernel k.isoN.transpose hnvec).1⟩

namespace VectorSums

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem radialNorm (I : FormalInput G G') {R : ℝ}
    (href : ∀ x, VectorNormLe (I.ref x) (fun _ => 1) R) (x y : G) :
    TruncatedNormLe (I.radial x y) (fun _ => 1)
      (|I.prec x y| * (64 * ((R + R) * (R + R)) / 2)) := by
  have h := vec_sub (fun _ => le_rfl) (href x) (href y)
  unfold FormalInput.radial
  apply trunc_mono (trunc_smul (trunc_dot (fun _ => le_rfl) h h) (-I.prec x y / 2))
  rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  ring_nf
  exact le_rfl

private theorem determinant_linear (I : FormalInput G G') (k : KernelBounds I)
    (href : Budget I.ref) (x y : G) :
    Formal.SummableThrough 7 (fun z => I.ops.cov x z • I.radial z y) := by
  obtain ⟨R, hR, href⟩ := href
  let N := 64 * ((R + R) * (R + R)) / 2
  have hs : Summable (fun z => |I.ops.cov x z| * |I.prec z y|) := by
    simpa only [Real.norm_eq_abs, abs_mul] using (k.cov.mul k.prec).1 x y
  have hb (z : G) : TruncatedNormLe (I.ops.cov x z • I.radial z y) (fun _ => 1)
      (N * (|I.ops.cov x z| * |I.prec z y|)) := by
    apply trunc_mono (trunc_smul (radialNorm I href z y) (I.ops.cov x z))
    dsimp [N]
    ring_nf
    exact le_rfl
  exact (Tools.formalNormLe_formalSum (fun _ => one_pos) hb (hs.mul_left N)).1

private theorem determinant_square (I : FormalInput G G') (k : KernelBounds I)
    (href : Budget I.ref) (x : G) :
    Formal.SummableThrough 7 (fun p : G × G × G =>
      (I.ops.cov x p.1 • I.radial p.1 p.2.1) *
        (I.ops.cov p.2.1 p.2.2 • I.radial p.2.2 x)) := by
  obtain ⟨R, hR, href⟩ := href
  let N := 64 * ((R + R) * (R + R)) / 2
  obtain ⟨D, hD, hentry⟩ := k.prec.abs_le
  obtain ⟨A, hA⟩ := k.cov.pathRows
  obtain ⟨B, hB⟩ := k.prec.extendPath (f := fun y z => |I.ops.cov y z|)
    (fun _ _ => abs_nonneg _) hA
  obtain ⟨C, hC⟩ := k.cov.extendPath
    (f := fun y (p : G × G) => |I.prec y p.1| * |I.ops.cov p.1 p.2|)
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  have hb (p : G × G × G) : TruncatedNormLe
      ((I.ops.cov x p.1 • I.radial p.1 p.2.1) *
        (I.ops.cov p.2.1 p.2.2 • I.radial p.2.2 x)) (fun _ => 1)
      ((8 * N * N * D) *
        (|I.ops.cov x p.1| * (|I.prec p.1 p.2.1| * |I.ops.cov p.2.1 p.2.2|))) := by
    have hlast := trunc_mono (radialNorm I href p.2.2 x)
      (mul_le_mul_of_nonneg_right (hentry p.2.2 x) (show 0 ≤ N by dsimp [N]; positivity))
    apply trunc_mono (trunc_mul
      (trunc_smul (radialNorm I href p.1 p.2.1) (I.ops.cov x p.1))
      (trunc_smul hlast (I.ops.cov p.2.1 p.2.2)))
    dsimp [N]
    ring_nf
    exact le_rfl
  exact (Tools.formalNormLe_formalSum (fun _ => one_pos) hb
    ((hC x).1.mul_left (8 * N * N * D))).1

private theorem tangent_linear (I : FormalInput G G') (k : KernelBounds I)
    (href : Budget I.ref) {U : G → FormalVec G G'} (hU : Budget U) (x : G) :
    Formal.SummableThrough 7 (fun p : G × G × G =>
      (I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
        (I.ops.cov p.1 p.2.1 • (I.prec p.2.2 p.2.1 •
          formalDot (I.ref p.2.1) (U p.2.2)))) := by
  obtain ⟨R, hR, href⟩ := href
  obtain ⟨M, hM, hU⟩ := hU
  let N := 64 * (R * M)
  obtain ⟨A, hA⟩ := k.prec.transpose.pathRows
  obtain ⟨B, hB⟩ := k.cov.extendPath (f := fun y z => |I.prec z y|)
    (fun _ _ => abs_nonneg _) hA
  obtain ⟨C, hC⟩ := k.prec.extendPath
    (f := fun y (p : G × G) => |I.ops.cov y p.1| * |I.prec p.2 p.1|)
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  have hb (p : G × G × G) : TruncatedNormLe
      ((I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
        (I.ops.cov p.1 p.2.1 • (I.prec p.2.2 p.2.1 •
          formalDot (I.ref p.2.1) (U p.2.2)))) (fun _ => 1)
      ((8 * N * N) *
        (|I.prec x p.1| * (|I.ops.cov p.1 p.2.1| * |I.prec p.2.2 p.2.1|))) := by
    apply trunc_mono (trunc_mul
      (trunc_smul (trunc_dot (fun _ => le_rfl) (href p.1) (hU x)) (I.prec x p.1))
      (trunc_smul (trunc_smul (trunc_dot (fun _ => le_rfl) (href p.2.1)
        (hU p.2.2)) (I.prec p.2.2 p.2.1)) (I.ops.cov p.1 p.2.1)))
    dsimp [N]
    ring_nf
    exact le_rfl
  exact (Tools.formalNormLe_formalSum (fun _ => one_pos) hb
    ((hC x).1.mul_left (8 * N * N))).1

private theorem tangent_square (I : FormalInput G G') (k : KernelBounds I)
    (href : Budget I.ref) {U : G → FormalVec G G'} (hU : Budget U) (x : G) :
    Formal.SummableThrough 7 (fun p : G × G × G × G × G =>
      (I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
        (I.ops.cov p.1 p.2.1 • I.radial p.2.1 p.2.2.1) *
        (I.ops.cov p.2.2.1 p.2.2.2.1 •
          (I.prec p.2.2.2.2 p.2.2.2.1 • formalDot (I.ref p.2.2.2.1) (U p.2.2.2.2)))) := by
  obtain ⟨R, hR, href⟩ := href
  obtain ⟨M, hM, hU⟩ := hU
  let N := 64 * (R * M)
  let D := 64 * ((R + R) * (R + R)) / 2
  obtain ⟨A, hA⟩ := k.prec.transpose.pathRows
  obtain ⟨B, hB⟩ := k.cov.extendPath (f := fun y z => |I.prec z y|)
    (fun _ _ => abs_nonneg _) hA
  obtain ⟨C, hC⟩ := k.prec.extendPath
    (f := fun y (p : G × G) => |I.ops.cov y p.1| * |I.prec p.2 p.1|)
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
  obtain ⟨E, hE⟩ := k.cov.extendPath
    (f := fun y (p : G × G × G) =>
      |I.prec y p.1| * (|I.ops.cov p.1 p.2.1| * |I.prec p.2.2 p.2.1|))
    (fun _ _ => by positivity) hC
  obtain ⟨F, hF⟩ := k.prec.extendPath
    (f := fun y (p : G × G × G × G) =>
      |I.ops.cov y p.1| *
        (|I.prec p.1 p.2.1| * (|I.ops.cov p.2.1 p.2.2.1| * |I.prec p.2.2.2 p.2.2.1|)))
    (fun _ _ => by positivity) hE
  have hb (p : G × G × G × G × G) : TruncatedNormLe
      ((I.prec x p.1 • formalDot (I.ref p.1) (U x)) *
        (I.ops.cov p.1 p.2.1 • I.radial p.2.1 p.2.2.1) *
        (I.ops.cov p.2.2.1 p.2.2.2.1 •
          (I.prec p.2.2.2.2 p.2.2.2.1 • formalDot (I.ref p.2.2.2.1) (U p.2.2.2.2))))
      (fun _ => 1) ((64 * N * N * D) *
        (|I.prec x p.1| * (|I.ops.cov p.1 p.2.1| * (|I.prec p.2.1 p.2.2.1| *
          (|I.ops.cov p.2.2.1 p.2.2.2.1| * |I.prec p.2.2.2.2 p.2.2.2.1|))))) := by
    have h₁ := trunc_smul (trunc_dot (fun _ => le_rfl) (href p.1) (hU x)) (I.prec x p.1)
    have h₂ := trunc_smul (radialNorm I href p.2.1 p.2.2.1) (I.ops.cov p.1 p.2.1)
    have h₃ := trunc_smul
      (trunc_smul (trunc_dot (fun _ => le_rfl) (href p.2.2.2.1) (hU p.2.2.2.2))
        (I.prec p.2.2.2.2 p.2.2.2.1)) (I.ops.cov p.2.2.1 p.2.2.2.1)
    apply trunc_mono (trunc_mul (trunc_mul h₁ h₂) h₃)
    dsimp [N, D]
    ring_nf
    exact le_rfl
  exact (Tools.formalNormLe_formalSum (fun _ => one_pos) hb
    ((hF x).1.mul_left (64 * N * N * D))).1

end VectorSums

theorem FormalPrimitiveSums.proof : FormalPrimitiveSums.Stmt := by
  intro G G' _ _ I c B hc _ _ h
  have k := VectorSums.kernelBounds I hc.le h
  have href := VectorSums.budget_ref I
  have a := VectorSums.affineBounds I k
  refine ⟨VectorSums.determinant_linear I k href,
    VectorSums.determinant_square I k href, ?_⟩
  intro U hU x
  have hbudget : VectorSums.Budget U := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
    rcases hU with rfl | rfl
    · exact VectorSums.budget_chart I a.mean
    · exact a.mean
  exact ⟨VectorSums.tangent_linear I k href hbudget x,
    VectorSums.tangent_square I k href hbudget x⟩

end SigmaModel
