module

public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Proofs.Lift.Grad
public import YMFlow.M1.Proofs.Lift.Step
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc11

/-!
# Lift (i): the induction over `j` for all `ℓ¹` fields (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix MeasureTheory

/-- The conclusions (i) for the field `B`, the kernel `J`, and the right side `L` of (e.longlift). -/
def Good (J : Kern) (B : Field ℤ ℝ) (L : (Dir → ℝ) → Dir → ℂ) : Prop :=
  ∃ (A : Field ℤ ℝ) (ψ : Pt ℤ → ℝ), Memℓ2 A ∧ (∀ φ : Pt ℤ →₀ ℝ, l2inner A (gradFin φ) = 0) ∧
    J.act B = A + grad ψ ∧ (∀ i : Dir, IntegrableOn (fun k => L k i) kbox) ∧
    ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * L k e.2).re

theorem Good.congr {J : Kern} {B : Field ℤ ℝ} {L L' : (Dir → ℝ) → Dir → ℂ} (h : Good J B L)
    (hL : ∀ᵐ k ∂(volume : Measure (Dir → ℝ)), L k = L' k) : Good J B L' := by
  obtain ⟨A, ψ, h1, h2, h3, h4, h5⟩ := h
  have hL' : ∀ᵐ k ∂(volume.restrict kbox), L k = L' k := ae_restrict_of_ae hL
  refine ⟨A, ψ, h1, h2, h3, fun i => (h4 i).congr_fun_ae ?_, fun e => ?_⟩
  · filter_upwards [hL'] with k hk using by rw [hk]
  · have : ∫ k in kbox, ewave k e.1 * L k e.2 = ∫ k in kbox, ewave k e.1 * L' k e.2 :=
      integral_congr_ae (by filter_upwards [hL'] with k hk using by rw [hk])
    rw [h5 e, this]

/-- The hypotheses of the induction. -/
structure IndHyp (p : BlockParams) : Prop where
  hF : Facts.Fourier.Stmt
  hL1 : Facts.Fourier.L1Stmt
  hLap : Facts.LaplacianStmt
  odd : Odd p.b
  proj : Symbols.Proj p.b p.r 1
  leg : ∀ n, ∃ η, Legendre.Concl η (Kseq p n)
  pij : ∀ n, PijHyp p n
  l1pres : ∀ n (B : Field ℤ ℝ), (Summable fun e => |B e|) →
    Summable fun e => |(Jseq p n).act B e|
  comp : ∀ m j (B : Field ℤ ℝ), (Summable fun e => |B e|) →
    (Jmulti p m (j + 1)).act B = (Jmulti p m j).act ((Jseq p (m + j)).act B)

theorem longlift_zero {η : ℝ} {p : BlockParams} {m : ℕ} (hK : Legendre.Concl η (Kseq p m))
    (B : Field ℤ ℝ) (k : Dir → ℝ) (hk : hvec k ≠ 0) :
    _root_.YMFlow.Lift.longlift p m 0 B k = Phi B k := by
  unfold _root_.YMFlow.Lift.longlift Phi
  obtain ⟨-, -, hKC, -⟩ := leg_all hK k hk
  simp only [That_zero, conjTranspose_one, pow_zero, one_smul, mulVec_mulVec, add_zero,
    Matrix.one_mul]
  rw [hKC]

theorem good_zero {p : BlockParams} (H : IndHyp p) (m : ℕ) (B : Field ℤ ℝ)
    (hB : Summable fun e => |B e|) : Good (Jmulti p m 0) B (_root_.YMFlow.Lift.longlift p m 0 B) := by
  obtain ⟨A, ψ, h1, h2, h3, h5⟩ := base_exists H.hF H.hL1 H.hLap B hB
  obtain ⟨η, hK⟩ := H.leg m
  have hae : ∀ᵐ k ∂(volume : Measure (Dir → ℝ)), Phi B k = _root_.YMFlow.Lift.longlift p m 0 B k := by
    filter_upwards [Lib.Graphs.ae_hvec_ne 1 one_ne_zero] with k hk
    exact (longlift_zero hK B k (by simpa using hk)).symm
  refine Good.congr ⟨A, ψ, h1, h2, ?_, phi_integrable B hB, h5⟩ hae
  show Kern.idK.act B = A + grad ψ
  rw [Lib.Misc.idK_act]; exact h3

theorem good_succ {p : BlockParams} (H : IndHyp p) (m j : ℕ) (B : Field ℤ ℝ)
    (hB : Summable fun e => |B e|)
    (ih : ∀ B' : Field ℤ ℝ, (Summable fun e => |B' e|) →
      Good (Jmulti p m j) B' (_root_.YMFlow.Lift.longlift p m j B')) :
    Good (Jmulti p m (j + 1)) B (_root_.YMFlow.Lift.longlift p m (j + 1) B) := by
  obtain ⟨A, ψ, h1, h2, h3, h4, h5⟩ := ih _ (H.l1pres (m + j) B hB)
  obtain ⟨η, hK⟩ := H.leg (m + j)
  obtain ⟨η', hK'⟩ := H.leg (m + j + 1)
  have hae : ∀ᵐ k ∂(volume : Measure (Dir → ℝ)),
      _root_.YMFlow.Lift.longlift p m j ((Jseq p (m + j)).act B) k =
        _root_.YMFlow.Lift.longlift p m (j + 1) B k := by
    have hb : ((p.b : ℝ) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (by
      have := H.odd.pos; positivity)
    filter_upwards [Lib.Graphs.ae_hvec_ne _ hb] with k hk
    exact longlift_step H.odd hK hK' H.proj B (fun q hq => pij_l1 (H.pij (m + j)) B hB q hq) k hk
  refine Good.congr ⟨A, ψ, h1, h2, ?_, h4, h5⟩ hae
  rw [H.comp m j B hB]; exact h3

theorem good_all {p : BlockParams} (H : IndHyp p) (m : ℕ) :
    ∀ (j : ℕ) (B : Field ℤ ℝ), (Summable fun e => |B e|) →
      Good (Jmulti p m j) B (_root_.YMFlow.Lift.longlift p m j B) := by
  intro j
  induction j with
  | zero => exact fun B hB => good_zero H m B hB
  | succ j ih => exact fun B hB => good_succ H m j B hB ih

end YMFlow.M1.Lift

end
