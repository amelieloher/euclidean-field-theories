module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Lift.Tdual
public import YMFlow.M1.Proofs.Lift.L1
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus02

/-!
# Lift: (e.pij) for `ℓ¹` fields at every `q` with `h(q) ≠ 0` (helper of Lift)

Statement 4.9 (e.pij) is for finitely supported `B` and `q ∈ [-π,π]⁴ \\ {0}`:
`Π(q) (J_n B)^(q) = C_n(q) (T^* K_{n+1} B)^(q)`. With the dual plane wave and the convolution rule it
reads `Π(q)(J_nB)^(q) = C_n(q) T̂(q)^* K̂_{n+1}(bq) B̂(bq)`, both sides are `2π`-periodic, and both
sides are continuous for the `ℓ¹` norm.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix Filter

/-- The identity (e.pij) in its Fourier form, at `q`, for the field `B` and the scale `n`. -/
def PijAt (p : BlockParams) (n : ℕ) (B : Field ℤ ℝ) (q : Dir → ℝ) : Prop :=
  piK q *ᵥ fourierField ((Jseq p n).act B) q =
    (Kseq p n).transInv q *ᵥ ((That p.b p.r 1 (realK q))ᴴ *ᵥ
      ((Kseq p (n + 1)).symbolK (((p.b : ℝ) ^ 1) • q) *ᵥ fourierField B (((p.b : ℝ) ^ 1) • q)))

/-- The hypotheses of (e.pij) for `ℓ¹` fields. -/
structure PijHyp (p : BlockParams) (n : ℕ) : Prop where
  planeWave : Symbols.PlaneWave p.b p.r 1
  l1 : Facts.Fourier.L1Stmt
  partIII : Fluctuation.PartIII p (Kseq p n)
  col' : ∃ M, Lib.Series.ColB (Kseq p (n + 1)) M
  row' : ∃ C, ∀ e, Summable (fun f => |Kseq p (n + 1) e f|) ∧ ∑' f, |Kseq p (n + 1) e f| ≤ C
  transInv' : (Kseq p (n + 1)).TransInv
  jcol : ∃ M, Lib.Series.ColB (Jseq p n) M

theorem smul_shiftK (c : ℕ) (q : Dir → ℝ) (z : Pt ℤ) :
    ((c : ℝ) ^ 1) • Lib.Torus.shiftK q z = Lib.Torus.shiftK (((c : ℝ) ^ 1) • q) (fun a => (c : ℤ) * z a) := by
  funext a
  simp only [Lib.Torus.shiftK, Pi.smul_apply, smul_eq_mul, pow_one]
  push_cast
  ring

theorem PijAt_shift (p : BlockParams) (n : ℕ) (B : Field ℤ ℝ) (q : Dir → ℝ) (z : Pt ℤ) :
    PijAt p n B (Lib.Torus.shiftK q z) ↔ PijAt p n B q := by
  unfold PijAt
  rw [Lib.Torus.piK_shift, Lib.Torus.fourierField_shift, Lib.Torus.transInv_shift, smul_shiftK, Lib.Torus.symbolK_shift, Lib.Torus.fourierField_shift]
  have : That p.b p.r 1 (realK (Lib.Torus.shiftK q z)) = That p.b p.r 1 (realK q) := That_shift _ _ _ q z
  rw [this]

theorem pij_finite {p : BlockParams} {n : ℕ} (H : PijHyp p n) (B : Link ℤ →₀ ℝ) (q : Dir → ℝ) (hq : hvec q ≠ 0) :
    PijAt p n (⇑B) q := by
  obtain ⟨q', hq', z, hz⟩ := Lib.Torus.exists_shift q
  have hq0 := hvec_ne_of_shift hz hq
  subst hz
  rw [PijAt_shift]
  obtain ⟨M, hM⟩ := H.col'
  have hBs : Summable fun e => |(⇑B : Field ℤ ℝ) e| :=
    summable_of_hasFiniteSupport ((B.support.finite_toSet).subset fun e he => by simpa using he)
  have hg := (hM.act_norm (⇑B) hBs).1
  have h3 := H.partIII.2.2.2 B q' hq' hq0
  unfold PijAt
  have h4 := fourierField_Tdual H.planeWave ((Kseq p (n + 1)).act ⇑B) hg q'
  have h5 := H.l1 (⇑B) hBs |>.2.2 (Kseq p (n + 1)) H.transInv' H.row' (((p.b : ℝ) ^ 1) • q')
  have h3' : piK q' *ᵥ fourierField ((Jseq p n).act ⇑B) q' =
      (Kseq p n).transInv q' *ᵥ fourierField
        ((Tker p.b p.r).transpose.act ((Kseq p (n + 1)).act ⇑B)) q' := h3
  rw [h3', h4, h5]

theorem pij_l1 {p : BlockParams} {n : ℕ} (H : PijHyp p n) (B : Field ℤ ℝ)
    (hB : Summable fun e => |B e|) (q : Dir → ℝ) (hq : hvec q ≠ 0) : PijAt p n B q := by
  obtain ⟨M, hM⟩ := H.jcol
  have hAS : ∀ S, Summable fun e => |(Jseq p n).act (⇑(Lib.Misc.truncF S B)) e| := fun S =>
    (hM.act_norm _ (trunc_summable S B)).1
  have hA0 : Summable fun e => |(Jseq p n).act B e| := (hM.act_norm _ hB).1
  have ha : Tendsto (fun S : Finset (Link ℤ) => fourierField ((Jseq p n).act (⇑(Lib.Misc.truncF S B))) q)
      atTop (nhds (fourierField ((Jseq p n).act B) q)) := by
    refine tendsto_fourier_of_bound hAS hA0 M (fun S => ?_) (tendsto_trunc B) q
    have h1 : (Jseq p n).act B - (Jseq p n).act (⇑(Lib.Misc.truncF S B)) =
        (Jseq p n).act (B - ⇑(Lib.Misc.truncF S B)) := ((YMFlow.M1.Lift.ColB.act_sub hM) B _ hB (trunc_summable S B)).symm
    rw [h1]
    exact (hM.act_norm _ (summable_sub_trunc S B hB)).2
  have hb : Tendsto (fun S : Finset (Link ℤ) => fourierField (⇑(Lib.Misc.truncF S B)) (((p.b : ℝ) ^ 1) • q))
      atTop (nhds (fourierField B (((p.b : ℝ) ^ 1) • q))) := by
    refine tendsto_fourier_of_bound (fun S => trunc_summable S B) hB 1 (fun S => ?_)
      (tendsto_trunc B) _
    rw [one_mul]
  have cL : Continuous (fun x : Dir → ℂ => piK q *ᵥ x) :=
    continuous_const.matrix_mulVec continuous_id
  have cR : Continuous (fun x : Dir → ℂ => (Kseq p n).transInv q *ᵥ ((That p.b p.r 1 (realK q))ᴴ *ᵥ
      ((Kseq p (n + 1)).symbolK (((p.b : ℝ) ^ 1) • q) *ᵥ x))) :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_const.matrix_mulVec continuous_id))
  have hL := (cL.tendsto _).comp ha
  have hR := (cR.tendsto _).comp hb
  refine tendsto_nhds_unique hL ?_
  refine (hR.congr fun S => ?_)
  exact (pij_finite H (Lib.Misc.truncF S B) q hq).symm

end YMFlow.M1.Lift

end
