module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.Paper.Defs.Formal
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Critical.Critical09

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Loc.QTerm`
- `YMFlow.M2.Proofs.CritField.Lat.Fam`
- `YMFlow.M2.Proofs.CritField.Lat.Flat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open scoped Topology Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}

theorem FQ_eq (K : Construction N ε) (i : Dir) (w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N) :
    FQ K i w = (2 * (N : ℝ))⁻¹ * ∑ s, ∑ t, ‖(YMFlow.Lib.Taylor.expE _) w.2 s t -
      ((K.q i (UF (YMFlow.Lib.Taylor.XB K) w.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 :=
  YMFlow.Lib.Torus.rho_mul_inv_eq (by have := K.two_le_N; omega) _ _

theorem FQ_smooth (K : Construction N ε) (h : SUFacts N c₁) (i : Dir) {w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N}
    (hp : ‖w‖ ≤ c₁ / 8) (hδ : 8 * ‖w‖ ≤ K.δ₀) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FQ K i) w := by
  have hq := qUF_smooth K h i (p₀ := w.1) ((norm_fst_le w).trans hp) (by linarith [norm_fst_le w])
  have hq' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N => fun s t =>
      ((K.q i (UF (YMFlow.Lib.Taylor.XB K) w.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) s t : _ → Fin N → Fin N → ℂ) w :=
    ContDiffAt.comp (g := fun p => (fun s t =>
      ((K.q i (UF (YMFlow.Lib.Taylor.XB K) p) : SU N) : Matrix (Fin N) (Fin N) ℂ) s t : Fin N → Fin N → ℂ))
      (f := Prod.fst) w hq contDiffAt_fst
  have he : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N => (YMFlow.Lib.Taylor.expE _) w.2) w :=
    (YMFlow.Lib.Torus.contDiff_expE.comp contDiff_snd).contDiffAt
  have hfun : FQ K i = fun w => (2 * (N : ℝ))⁻¹ * ∑ s, ∑ t, ‖(YMFlow.Lib.Taylor.expE _) w.2 s t -
      ((K.q i (UF (YMFlow.Lib.Taylor.XB K) w.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) s t‖ ^ 2 :=
    funext fun w => FQ_eq K i w
  rw [hfun]
  refine contDiffAt_const.mul (ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ => ?_)
  exact (((contDiff_apply_apply ℝ ℂ s t).contDiffAt.comp w he).sub
    ((contDiff_apply_apply ℝ ℂ s t).contDiffAt.comp w hq')).norm_sq ℝ

/-- **The uniform jets of `FQ`.** -/
theorem exists_FQ_jets (K : Construction N ε) (h : SUFacts N c₁) {ρ : ℝ} (h1 : ρ ≤ c₁ / 8)
    (h2 : 8 * ρ ≤ K.δ₀) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ i, ∀ w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N,
      ‖w‖ ≤ ρ → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FQ K i) w ∧
        ∀ k, ‖iteratedFDeriv ℝ k (FQ K i) w‖ ≤ C k := by
  have hs : ∀ i, ∀ w ∈ Metric.closedBall (0 : PS N (YMFlow.Lib.Taylor.XB K) × Lie N) ρ,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FQ K i) w := fun i w hw => by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact FQ_smooth K h i (hw.trans h1) (by linarith)
  choose C hC0 hC using fun i => jet_compact (isCompact_closedBall _ _) (hs i)
  refine ⟨fun k => ∑ i, C i k, fun k => Finset.sum_nonneg fun i _ => hC0 i k, fun i w hw => ?_⟩
  have hw' : w ∈ Metric.closedBall (0 : PS N (YMFlow.Lib.Taylor.XB K) × Lie N) ρ := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact ⟨hs i w hw', fun k => (hC i k w hw').trans
    (Finset.single_le_sum (f := fun i => C i k) (fun i _ => hC0 i k) (Finset.mem_univ i))⟩

/-- At `a = 0` the function is `Hq` of x.laplaceradius. -/
theorem FQ_zero_snd (K : Construction N ε) (i : Dir) (α : YMFlow.Lib.Taylor.Cc K) (β : Lie N) :
    FQ K i ((α, 0), β) = YMFlow.Lib.Torus.Hq K i (α, β) := by
  have hU : UF (YMFlow.Lib.Taylor.XB K) (α, (0 : YMFlow.Lib.Taylor.Cc K)) = expMul (extendZero (YMFlow.Lib.Taylor.XB K) α) 1 := by
    funext e
    by_cases he : e ∈ YMFlow.Lib.Taylor.XB K
    · rw [UF_mem _ he]; simp [expMul, extendZero, he, YMFlow.Lib.SUChart.expSU_zero']
    · rw [UF_not_mem _ he]; simp [expMul, extendZero, he, YMFlow.Lib.SUChart.expSU_zero']
  rw [FQ_eq]
  unfold YMFlow.Lib.Torus.Hq
  rw [show ∑ j : YMFlow.Lib.Misc.Idx N, YMFlow.Lib.Torus.ucomp K i j (α, β) ^ 2 = ∑ s, ∑ t, ‖YMFlow.Lib.Torus.phiE K i (α, β) s t‖ ^ 2 from
    YMFlow.Lib.Torus.sum_comp_sq _, hU]
  rfl

theorem FQ_nonneg (K : Construction N ε) (i : Dir) (w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N) : 0 ≤ FQ K i w := by
  rw [FQ_eq]; positivity

theorem FQ_zero (K : Construction N ε) (i : Dir) : FQ K i 0 = 0 := by
  have := FQ_zero_snd K i 0 0
  rw [show (((0 : YMFlow.Lib.Taylor.Cc K), (0 : YMFlow.Lib.Taylor.Cc K)), (0 : Lie N)) = 0 from rfl] at this
  rw [this]; exact YMFlow.Lib.Torus.Hq_zero K i

theorem fderiv_FQ_zero (K : Construction N ε) (i : Dir) : fderiv ℝ (FQ K i) 0 = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun w => by
    rw [FQ_zero]; exact FQ_nonneg K i w)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]

theorem exists_jetC (K : Construction N ε) (h : SUFacts N c₁) : Nonempty (JetC K h) := by
  have h1 := h.c₁_pos
  have h2 := K.δ₀_pos
  obtain ⟨KJ, hK0, hK⟩ := h.exists_lam_jets
  have a1 : min (c₁ / 8) (K.δ₀ / 8) ≤ c₁ / 8 := min_le_left _ _
  have a2 : 8 * min (c₁ / 8) (K.δ₀ / 8) ≤ K.δ₀ := by
    have := min_le_right (c₁ / 8) (K.δ₀ / 8); linarith
  obtain ⟨CQ, hC0, hC⟩ := exists_FQ_jets K h a1 a2
  exact ⟨⟨_, KJ, CQ, lt_min (by linarith) (by linarith), a1, a2, hK0, hK, hC0, hC⟩⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h} {L : Lat R Rc}

omit [DecidableEq R] in
theorem tau_inr_jA (f : Link Rc) (A : FE L.Fr (Lie N)) :
    (latFam K W D.KJ D.CQ L).τ (.inr f) (jA N L A) = YMFlow.Lib.Torus.Hq K f.2 (rH K L f A) := by
  have h1 : L.prQ (YMFlow.Lib.Taylor.XB K) f (jA N L A) = ((L.rdF (L.rdQ f) A, 0), 0) := by
    rw [L.prQ_apply, L.prS_apply]
    have h2 : (jA N L A).2.1 = 0 := rfl
    rw [h2, map_zero]
    rfl
  rw [latFam_τ_inr, Function.comp_apply, h1, FQ_zero_snd]
  rfl

omit [DecidableEq R] in
theorem fderiv_inr_zero (f : Link Rc) (v : L.ZP N) :
    fderiv ℝ ((latFam K W D.KJ D.CQ L).τ (.inr f)) 0 v = 0 := by
  rw [latFam_τ_inr]
  have h0 : ‖(0 : PS N (YMFlow.Lib.Taylor.XB K) × Lie N)‖ ≤ D.ρ := by rw [norm_zero]; exact D.ρ_pos.le
  have h1 : DifferentiableAt ℝ (FQ K f.2) (L.prQ (YMFlow.Lib.Taylor.XB K) f 0) := by
    rw [map_zero]; exact (D.hCQ f.2 0 h0).1.differentiableAt (by simp)
  have h2 := h1.hasFDerivAt.comp (0 : L.ZP N) (L.prQ (YMFlow.Lib.Taylor.XB K) f).hasFDerivAt
  rw [map_zero, fderiv_FQ_zero] at h2
  rw [h2.fderiv]
  rfl

theorem gradAt_zero (e : L.Fr) : (latFam K W D.KJ D.CQ L).gradAt e 0 = 0 := by
  have : ∀ t, (latFam K W D.KJ D.CQ L).gterm e t 0 = 0 := fun t => by
    refine ext_inner_right ℝ fun X => ?_
    rw [LocalFam.inner_gterm, inner_zero_left]
    rcases t with p | f
    · exact fderiv_inl_zero p e X
    · exact fderiv_inr_zero f _
  unfold LocalFam.gradAt
  simp only [this, tsum_zero]

end YMFlow.Lib.Critical
