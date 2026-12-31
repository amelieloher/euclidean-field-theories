module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16

/-!
# YMFlow.Lib.Taylor.Taylor18

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Stat`
- `YMFlow.M2.Proofs.CovOps.LinField`
- `YMFlow.M2.Proofs.CriticalField.Near`
- `YMFlow.M2.Proofs.CriticalField.Poly`
- `YMFlow.M2.Proofs.ExactStep.FlowStep`
- `YMFlow.M2.Proofs.FieldDensity.Gauge`
- `YMFlow.M2.Proofs.JetForm.Coeff`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tree_exponent (b : ℕ) (hb : 0 < b) (e : Link ℤ) (he : inTree b e) :
    phB b e.1 + YMFlow.Lib.Laplace.th1 e - phB b e.tgt = 0 := by
  obtain ⟨x, i⟩ := e
  obtain ⟨h1, h2⟩ := he
  simp only at h1 h2
  have htg : Link.tgt ((x, i) : Link ℤ) = x + unit i := rfl
  rw [htg]
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have uz : ∀ k : Dir, k ≠ i → (unit i : Pt ℤ) k = 0 := fun k hk => by
    simp [unit, hk]
  have ph : ∀ z : Pt ℤ, phB b z = (z 0 : ℝ) * ((z 1 % (b : ℤ) : ℤ) : ℝ) := fun _ => rfl
  by_cases hi1 : i = 1
  · subst hi1
    have e0 : (x + unit 1 : Pt ℤ) 0 = x 0 := by rw [Pi.add_apply, uz 0 (by decide), add_zero]
    have e1 : (x + unit 1 : Pt ℤ) 1 = x 1 + 1 := by simp [unit]
    have hnn := Int.emod_nonneg (x 1) (ne_of_gt hbz)
    have key : (x 1 + 1) % (b : ℤ) = x 1 % b + 1 := by
      have := Int.emod_add_mul_ediv (x 1) b
      rw [show x 1 + 1 = (x 1 % b + 1) + b * (x 1 / b) by linarith, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) h1]
    have ht : YMFlow.Lib.Laplace.th1 ((x, 1) : Link ℤ) = (x 0 : ℝ) := by simp [YMFlow.Lib.Laplace.th1]
    rw [ph, ph, ht, e0, e1, key]
    push_cast; ring
  · have u1 : (unit i : Pt ℤ) 1 = 0 := uz 1 (Ne.symm hi1)
    have ht : YMFlow.Lib.Laplace.th1 ((x, i) : Link ℤ) = 0 := by simp [YMFlow.Lib.Laplace.th1, hi1]
    have e1 : (x + unit i : Pt ℤ) 1 = x 1 := by rw [Pi.add_apply, u1, add_zero]
    rw [ph, ph, ht, e1]
    by_cases hi0 : i = 0
    · subst hi0
      have hx1 : x 1 % (b : ℤ) = 0 := h2 1 (by decide)
      rw [hx1]; simp
    · have e0 : (x + unit i : Pt ℤ) 0 = x 0 := by rw [Pi.add_apply, uz 0 (Ne.symm hi0), add_zero]
      rw [e0]; ring

/-- `g'(x) = g(x) g(x₀)⁻¹`, `g` the cell tree gauge of `U^{(s)}`. -/
def gT (b : ℕ) (X : Lie N) (s : ℝ) (x₀ : Pt ℤ) : Gauge ℤ N := fun x =>
  expSU ((s * phB b x) • X) * (expSU ((s * phB b x₀) • X))⁻¹

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

/-- The exponent of `Ũ^{(t)}` in units of `t`. -/
def thB (b : ℕ) (e : Link ℤ) : ℝ := (phB b e.1 + YMFlow.Lib.Laplace.th1 e - phB b e.tgt) / (b : ℝ) ^ 2

theorem segProd_exp (U : Link ℤ → SU N) (p : Pt ℤ) (i : Dir) (X : Lie N) (c : ℝ)
    (hU : ∀ k : ℤ, U (p + k • unit i, i) = expSU (c • X)) (t : ℤ) :
    segProd U p i t = expSU ((c * t) • X) := by
  induction t using Int.induction_on with
  | zero => rw [segProd_zero]; simp [YMFlow.Lib.SUChart.expSU_zero']
  | succ k ih =>
    rw [segProd_succ U p i (by positivity), ih]
    have h := hU k
    simp only [Int.cast_id] at h ⊢
    rw [h, YMFlow.Lib.SUChart.expSU_mul_smul]
    congr 2; push_cast; ring
  | pred k ih =>
    rw [segProd_neg U p i (by omega), show (-(k : ℤ) - 1 + 1) = -(k : ℤ) by ring, ih]
    have h := hU (-(k : ℤ) - 1)
    simp only [Int.cast_id] at h ⊢
    rw [h, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul]
    congr 2; push_cast; ring

theorem pathPt_one_zero (o : Pt ℤ) (z : Pt ℤ) : pathPt o z 1 0 = o 0 + z 0 := by
  simp [pathPt, unit]

theorem pathProd_magField (X : Lie N) (s : ℝ) (o z : Pt ℤ) :
    pathProd (magField X s) o z = expSU ((s * ((o 0 + z 0 : ℤ) : ℝ) * (z 1 : ℝ)) • X) := by
  have h0 : ∀ (p : Pt ℤ) (i : Dir), i ≠ 1 → ∀ t, segProd (magField X s) p i t = 1 := by
    intro p i hi t
    rw [segProd_exp (magField X s) p i X 0 (fun k => by simp [magField, hi, YMFlow.Lib.SUChart.expSU_zero']) t,
      zero_mul, YMFlow.Lib.SUChart.expSU_smul_zero]
  have h1 : segProd (magField X s) (pathPt o z 1) 1 (z 1) =
      expSU ((s * ((o 0 + z 0 : ℤ) : ℝ) * (z 1 : ℝ)) • X) := by
    rw [segProd_exp (magField X s) (pathPt o z 1) 1 X (s * ((o 0 + z 0 : ℤ) : ℝ)) ?_ (z 1)]
    intro k
    simp only [magField, if_true]
    congr 3
    simp [pathPt_one_zero, unit]
  unfold pathProd
  rw [h0 _ 0 (by decide), h0 _ 2 (by decide), h0 _ 3 (by decide), h1, one_mul, mul_one, mul_one]

theorem cellTreeGaugeZ_magField (b : ℕ) (X : Lie N) (s : ℝ) (x : Pt ℤ) :
    cellTreeGaugeZ b (magField X s) x = expSU ((s * phB b x) • X) := by
  rw [cellTreeGaugeZ, pathProd_magField]
  congr 2
  have : cellBaseZ b x 0 + cellOffZ b x 0 = x 0 := by
    simp only [cellBaseZ, cellOffZ]; exact Int.mul_ediv_add_emod (x 0) b
  rw [this, phB, cellOffZ]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem magTilde_tree (b : ℕ) (hb : 0 < b) (X : Lie N) (t : ℝ) (e : Link ℤ) (he : inTree b e) :
    magTilde b X t e = 1 := by
  simp only [magTilde, gaugeAct, cellTreeGaugeZ_magField]
  rw [YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
  have h := tree_exponent b hb e he
  have : t / (b : ℝ) ^ 2 * phB b e.1 + t / (b : ℝ) ^ 2 * YMFlow.Lib.Laplace.th1 e + -(t / (b : ℝ) ^ 2 * phB b e.tgt) =
      t / (b : ℝ) ^ 2 * (phB b e.1 + YMFlow.Lib.Laplace.th1 e - phB b e.tgt) := by ring
  rw [this, h, mul_zero, YMFlow.Lib.SUChart.expSU_smul_zero]

theorem magTilde_gT (b : ℕ) (X : Lie N) (t : ℝ) (x₀ : Pt ℤ) :
    magTilde b X t = gaugeAct (gT b X (t / (b : ℝ) ^ 2) x₀) (magField X (t / (b : ℝ) ^ 2)) := by
  funext f
  simp only [magTilde, gaugeAct, gT, cellTreeGaugeZ_magField]
  set C := expSU ((t / (b : ℝ) ^ 2 * phB b x₀) • X)
  set M := magField X (t / (b : ℝ) ^ 2) f
  have hc : C⁻¹ * M = M * C⁻¹ := by
    simp only [C, M]
    rw [YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.Misc.magField_th1]
    exact (YMFlow.Lib.SUChart.expSU_commute X _ _).eq
  calc expSU ((t / (b : ℝ) ^ 2 * phB b f.1) • X) * M * (expSU ((t / (b : ℝ) ^ 2 * phB b f.tgt) • X))⁻¹
      = expSU ((t / (b : ℝ) ^ 2 * phB b f.1) • X) * (M * C⁻¹) * C *
          (expSU ((t / (b : ℝ) ^ 2 * phB b f.tgt) • X))⁻¹ := by group
    _ = _ := by rw [← hc]; group

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ}

theorem magTilde_eq_CovOps (b : ℕ) (X : Lie N) (t : ℝ) : magTilde b X t = YMFlow.Lib.Taylor.linF_CovOps (thB b) X t := by
  funext e
  rw [magTilde, gaugeAct, cellTreeGaugeZ_magField, cellTreeGaugeZ_magField, YMFlow.Lib.SUChart.expSU_inv]
  have hm : magField X (t / (b : ℝ) ^ 2) e = expSU ((t / (b : ℝ) ^ 2 * YMFlow.Lib.Laplace.th1 e) • X) := by
    simp only [magField, YMFlow.Lib.Laplace.th1]
    split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']
  rw [hm, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.Taylor.linF_CovOps, thB]
  congr 2; ring

theorem thB_one (e : Link ℤ) : thB 1 e = YMFlow.Lib.Laplace.th1 e := by
  simp [thB, phB]

theorem magField_eq_CovOps (X : Lie N) (t : ℝ) : magField X t = YMFlow.Lib.Taylor.linF_CovOps (thB 1) X t := by
  funext e
  simp only [magField, YMFlow.Lib.Taylor.linF_CovOps, thB_one, YMFlow.Lib.Laplace.th1]
  split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']

/-- The magnetic translation of the exponent: `θ(e + bu) = θ(e) + u₀(⌊(e.tgt)₁/b⌋ - ⌊(e.1)₁/b⌋)`. -/
theorem thB_shift (b : ℕ) (hb : 0 < b) (u : Pt ℤ) (e : Link ℤ) :
    thB b (e.1 + coarseZ b u, e.2) = thB b e +
      (u 0 : ℝ) * (((e.tgt 1 / (b : ℤ) : ℤ) : ℝ) - ((e.1 1 / (b : ℤ) : ℤ) : ℝ)) := by
  obtain ⟨x, i⟩ := e
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have hbr : (b : ℝ) ≠ 0 := by positivity
  have htg : ∀ v : Pt ℤ, Link.tgt ((v, i) : Link ℤ) = v + unit i := fun v => rfl
  simp only [thB, htg, phB, YMFlow.Lib.Laplace.th1, coarseZ, Pi.add_apply]
  have hm1 : (x 1 + (b : ℤ) * u 1) % (b : ℤ) = x 1 % (b : ℤ) := by
    rw [Int.add_mul_emod_self_left]
  have hm2 : (x 1 + (b : ℤ) * u 1 + (unit i : Pt ℤ) 1) % (b : ℤ) = (x 1 + (unit i : Pt ℤ) 1) % (b : ℤ) := by
    rw [show x 1 + (b : ℤ) * u 1 + (unit i : Pt ℤ) 1 = x 1 + (unit i : Pt ℤ) 1 + (b : ℤ) * u 1 by ring,
      Int.add_mul_emod_self_left]
  rw [hm1, hm2]
  have e1 := Int.emod_add_mul_ediv (x 1) b
  have e2 := Int.emod_add_mul_ediv (x 1 + (unit i : Pt ℤ) 1) b
  have e1' : ((x 1 % (b : ℤ) : ℤ) : ℝ) = (x 1 : ℝ) - (b : ℝ) * ((x 1 / (b : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun n : ℤ => (n : ℝ)) e1; push_cast at this ⊢; linarith
  have e2' : (((x 1 + (unit i : Pt ℤ) 1) % (b : ℤ) : ℤ) : ℝ) =
      (x 1 : ℝ) + ((unit i : Pt ℤ) 1 : ℝ) - (b : ℝ) * (((x 1 + (unit i : Pt ℤ) 1) / (b : ℤ) : ℤ) : ℝ) := by
    have := congrArg (fun n : ℤ => (n : ℝ)) e2; push_cast at this ⊢; linarith
  have hu1 : ((unit i : Pt ℤ) 1 : ℝ) = if i = 1 then 1 else 0 := by
    by_cases h : i = 1
    · subst h; simp [unit]
    · simp [unit, h, Ne.symm h]
  rw [e1', e2']
  push_cast
  rw [hu1]
  field_simp
  split_ifs <;> ring

/-- **The magnetic translation** (11:39): `θ_{bu} Ũ^{(t)} = γ_u Ũ^{(t)}`. -/
theorem translate_linF (b : ℕ) (hb : 0 < b) (X : Lie N) (t : ℝ) (u : Pt ℤ) :
    translate (coarseZ b u) (YMFlow.Lib.Taylor.linF_CovOps (thB b) X t) = gaugeAct (magGammaGauge b X t u) (YMFlow.Lib.Taylor.linF_CovOps (thB b) X t) := by
  funext e
  simp only [translate, YMFlow.Lib.Taylor.linF_CovOps, gaugeAct, magGammaGauge]
  rw [thB_shift b hb u e, YMFlow.Lib.SUChart.expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
  congr 2; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The second order chain rule** at a point. -/
theorem iteratedFDeriv_two_comp {g : F → ℝ} {μ : E → F} {x₀ : E}
    (hg : ContDiffAt ℝ 2 g (μ x₀)) (hμ : ContDiffAt ℝ 2 μ x₀) (u w : E) :
    iteratedFDeriv ℝ 2 (g ∘ μ) x₀ ![u, w] =
      iteratedFDeriv ℝ 2 g (μ x₀) ![fderiv ℝ μ x₀ u, fderiv ℝ μ x₀ w] +
        fderiv ℝ g (μ x₀) (iteratedFDeriv ℝ 2 μ x₀ ![u, w]) := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hge : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g (μ y) :=
    hμ.continuousAt.eventually ((hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num))
  have hμe : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ μ y :=
    (hμ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (g ∘ μ) =ᶠ[𝓝 x₀] fun y => (fderiv ℝ g (μ y)).comp (fderiv ℝ μ y) := by
    filter_upwards [hge, hμe] with y h1 h2
    exact fderiv_comp y h1 h2
  rw [heq.fderiv_eq]
  have hc : HasFDerivAt (fun y => fderiv ℝ g (μ y)) ((fderiv ℝ (fderiv ℝ g) (μ x₀)).comp (fderiv ℝ μ x₀)) x₀ :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x₀
      (hμ.differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ μ) (fderiv ℝ (fderiv ℝ μ) x₀) x₀ :=
    ((hμ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [(hc.clm_comp hd).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ}

/-- `μ(b, v)_l = L(exp b_l exp v_l)`. -/
def muL (L : YMFlow.Lib.SUChart.Mat N → Lie N) (S : Finset (Link ℤ)) (p : (S → Lie N) × (S → Lie N)) : S → Lie N :=
  fun l => L (m3 N (projL S l p))

theorem contDiff_muL {L : YMFlow.Lib.SUChart.Mat N → Lie N} {k : ℕ} (hL : ContDiff ℝ k L) (S : Finset (Link ℤ)) :
    ContDiff ℝ k (muL L S) :=
  contDiff_pi.2 fun l => hL.comp (contDiff_m3.comp (projL S l).contDiff)

theorem L_one {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) : L 1 = 0 := by
  rw [hL.self_of_nhds, YMFlow.Lib.SUChart.lg_one]

theorem muL_zero {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (S : Finset (Link ℤ)) :
    muL L S 0 = 0 := funext fun l => by
  simp only [muL, map_zero, m3_zero, L_one hL, Pi.zero_apply]

/-- **The chart change near `0`.** -/
theorem gc_eq_near {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Finset (Link ℤ)) {E : Type} (f : Field ℤ (SU N) → E),
      DependsOn f (S : Set (Link ℤ)) → ∀ (U₀ : Field ℤ (SU N)) (p : (S → Lie N) × (S → Lie N)), ‖p‖ < δ →
        f (expMul (extendZero S p.1) (expMul (extendZero S p.2) U₀)) =
          f (expMul (extendZero S (muL L S p)) U₀) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_M3 hL)
  refine ⟨δ, hδ, fun S E f hd U₀ p hp => ?_⟩
  apply hd
  intro e he
  have heS : e ∈ S := he
  simp only [expMul, extendZero, dif_pos heS]
  set l : S := ⟨e, heS⟩
  have hmem : projL S l p ∈ Metric.ball (0 : Lie N × Lie N × Lie N) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    refine ((projL S l).le_opNorm p).trans_lt ?_
    calc ‖projL (N := N) S l‖ * ‖p‖ ≤ 1 * ‖p‖ := by gcongr; exact norm_projL_le S l
      _ < δ := by rw [one_mul]; exact hp
  have h1 := hball _ hmem
  rw [projL_apply] at h1
  show expSU (p.1 l) * (expSU (p.2 l) * U₀ e) = expSU (muL L S p l) * U₀ e
  have h2 : muL L S p l = L (m3 N (0, p.1 l, p.2 l)) := by simp only [muL, projL_apply]
  rw [h2, h1, neg_zero, YMFlow.Lib.SUChart.expSU_zero', mul_one, mul_assoc]

theorem eventually_L_exp {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) :
    ∀ᶠ X in 𝓝 (0 : Lie N), L (NormedSpace.exp X.mat) = X := by
  have hc : Tendsto (fun X : Lie N => X.mat) (𝓝 0) (𝓝 0) := by
    have h := (YMFlow.Lib.SUChart.iota N).continuous.tendsto 0
    rw [map_zero] at h
    exact h
  have he : Tendsto (fun X : Lie N => NormedSpace.exp X.mat) (𝓝 0) (𝓝 1) := by
    have h := ((YMFlow.Lib.SUChart.contDiff_exp_mat (N := N) (n := 0)).continuous.tendsto 0).comp hc
    rwa [NormedSpace.exp_zero] at h
  filter_upwards [hc.eventually YMFlow.Lib.SUChart.eventually_lmat_exp, he.eventually hL] with X h1 h2
  rw [h2, YMFlow.Lib.SUChart.lg, h1, YMFlow.Lib.SUChart.skewL_apply_Mixed, YMFlow.Lib.SUChart.skewPart_mat]

theorem eventually_muL_inl {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M)
    (S : Finset (Link ℤ)) : ∀ᶠ b in 𝓝 (0 : S → Lie N), muL L S (b, 0) = b := by
  have h : ∀ l : S, ∀ᶠ b in 𝓝 (0 : S → Lie N), L (NormedSpace.exp (b l).mat) = b l := fun l => by
    have hc : Tendsto (fun b : S → Lie N => b l) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_apply l).tendsto (0 : S → Lie N)
    exact hc.eventually (eventually_L_exp hL)
  filter_upwards [Filter.eventually_all.2 h] with b hb
  funext l
  simp only [muL, projL_apply, m3, Pi.zero_apply, YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, mul_one, neg_zero]
  exact hb l

theorem eventually_muL_inr {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M)
    (S : Finset (Link ℤ)) : ∀ᶠ v in 𝓝 (0 : S → Lie N), muL L S (0, v) = v := by
  have h : ∀ l : S, ∀ᶠ v in 𝓝 (0 : S → Lie N), L (NormedSpace.exp (v l).mat) = v l := fun l => by
    have hc : Tendsto (fun b : S → Lie N => b l) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_apply l).tendsto (0 : S → Lie N)
    exact hc.eventually (eventually_L_exp hL)
  filter_upwards [Filter.eventually_all.2 h] with v hv
  funext l
  simp only [muL, projL_apply, m3, Pi.zero_apply, YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, one_mul, mul_one, neg_zero]
  exact hv l

theorem fderiv_muL {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (hLc : ContDiff ℝ 1 L)
    (S : Finset (Link ℤ)) (b v : S → Lie N) : fderiv ℝ (muL L S) 0 (b, v) = b + v := by
  have hd : DifferentiableAt ℝ (muL L S) 0 := (contDiff_muL hLc S).differentiable (by norm_num) 0
  have e1 : (muL L S ∘ ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N)) =ᶠ[𝓝 0] fun b' => b' :=
    eventually_muL_inl hL S
  have e2 : (muL L S ∘ ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N)) =ᶠ[𝓝 0] fun v' => v' :=
    eventually_muL_inr hL S
  have hc1 : HasFDerivAt (muL L S ∘ ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N))
      ((fderiv ℝ (muL L S) 0).comp (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N))) 0 :=
    HasFDerivAt.comp (0 : S → Lie N) hd.hasFDerivAt (ContinuousLinearMap.inl ℝ (S → Lie N) (S → Lie N)).hasFDerivAt
  have hc2 : HasFDerivAt (muL L S ∘ ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N))
      ((fderiv ℝ (muL L S) 0).comp (ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N))) 0 :=
    HasFDerivAt.comp (0 : S → Lie N) hd.hasFDerivAt (ContinuousLinearMap.inr ℝ (S → Lie N) (S → Lie N)).hasFDerivAt
  have i1 := hc1.fderiv.symm.trans (e1.fderiv_eq.trans fderiv_fun_id)
  have i2 := hc2.fderiv.symm.trans (e2.fderiv_eq.trans fderiv_fun_id)
  have hb := congrArg (fun T => T b) i1
  have hv := congrArg (fun T => T v) i2
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] at hb hv
  rw [show ((b, v) : (S → Lie N) × (S → Lie N)) = (b, 0) + (0, v) by simp, map_add, hb, hv]

/-- The mixed second derivative at `0` of `(Y, Z) ↦ L(exp Y exp Z)`. -/
def K2 (L : YMFlow.Lib.SUChart.Mat N → Lie N) (Y Z : Lie N) : Lie N :=
  iteratedFDeriv ℝ 2 (fun p => L (m3 N p)) 0 ![(0, Y, 0), (0, 0, Z)]

theorem K2_zero_left (L : YMFlow.Lib.SUChart.Mat N → Lie N) (Z : Lie N) : K2 L 0 Z = 0 := by
  unfold K2
  have : ((0 : Lie N), (0 : Lie N), (0 : Lie N)) = 0 := rfl
  rw [this]
  exact (iteratedFDeriv ℝ 2 (fun p => L (m3 N p)) 0).map_coord_zero (0 : Fin 2) (by simp)

theorem kappa_apply {L : YMFlow.Lib.SUChart.Mat N → Lie N} {k : ℕ} (hLc : ContDiff ℝ k L) (hk : 2 ≤ k) (S : Finset (Link ℤ))
    (β w : S → Lie N) (l : S) :
    iteratedFDeriv ℝ 2 (muL L S) 0 ![(β, 0), (0, w)] l = K2 L (β l) (w l) := by
  have hm : ContDiff ℝ 2 (muL L S) := (contDiff_muL hLc S).of_le (by exact_mod_cast hk)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Lie N) l).iteratedFDeriv_comp_left
    hm.contDiffAt (x := 0) (i := 2) le_rfl
  have h2 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => Lie N) l) ∘ muL L S =
      (fun p => L (m3 N p)) ∘ projL S l := rfl
  have hh : ContDiff ℝ 2 (fun p => L (m3 N p)) := (hLc.comp contDiff_m3).of_le (by exact_mod_cast hk)
  rw [h2, (projL S l).iteratedFDeriv_comp_right hh 0 le_rfl] at h1
  have h3 := congrArg (fun T => T ![(β, 0), (0, w)]) h1
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.proj_apply, map_zero] at h3
  rw [← h3, K2]
  congr 1
  funext i
  fin_cases i <;> simp [projL_apply]

/-- **The mixed derivative of `Gc` at `0`**: the second derivative of the chart, plus the first derivative in the
bracket direction. -/
theorem gc_bch {L : YMFlow.Lib.SUChart.Mat N → Lie N} (hL : ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), L M = YMFlow.Lib.SUChart.lg N M) (hLc : ContDiff ℝ 2 L)
    (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ) (hd : DependsOn f (S : Set (Link ℤ)))
    (U₀ : Field ℤ (SU N)) (hf : ContDiffAt ℝ 2 (chart f S U₀) 0) (β w : S → Lie N) :
    iteratedFDeriv ℝ 2 (Gc f S U₀) 0 ![(β, 0), (0, w)] =
      iteratedFDeriv ℝ 2 (chart f S U₀) 0 ![β, w] + fderiv ℝ (chart f S U₀) 0 (fun l => K2 L (β l) (w l)) := by
  obtain ⟨δ, hδ, h⟩ := gc_eq_near hL
  have heq : Gc f S U₀ =ᶠ[𝓝 0] chart f S U₀ ∘ muL L S := by
    filter_upwards [Metric.ball_mem_nhds (0 : (S → Lie N) × (S → Lie N)) hδ] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    exact h S f hd U₀ p hp
  rw [(heq.iteratedFDeriv ℝ 2).self_of_nhds]
  have hm : ContDiff ℝ 2 (muL L S) := contDiff_muL hLc S
  have hm0 := muL_zero hL S
  have hf' : ContDiffAt ℝ 2 (chart f S U₀) (muL L S 0) := by rw [hm0]; exact hf
  rw [iteratedFDeriv_two_comp hf' hm.contDiffAt, hm0, fderiv_muL hL (hLc.of_le (by norm_num)),
    fderiv_muL hL (hLc.of_le (by norm_num)), add_zero, zero_add]
  congr 2
  funext l
  exact kappa_apply hLc le_rfl S β w l

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Σ_{k≤n} s^k c_k`. -/
def jpoly (n : ℕ) (c : ℕ → E) (s : ℝ) : E := ∑ k ∈ Finset.range (n + 1), s ^ k • c k

/-- `[sⁿ] Ψ(Σ_{k≤n} s^k c_k)`. -/
def polyJ (Ψ : E → ℝ) (c : ℕ → E) (n : ℕ) : ℝ := taylorCoeff n (fun s => Ψ (jpoly n c s))

theorem contDiff_jpoly (n : ℕ) (c : ℕ → E) {m : WithTop ℕ∞} : ContDiff ℝ m (jpoly n c) := by
  unfold jpoly
  exact ContDiff.sum fun k _ => (contDiff_id.pow k).smul contDiff_const

theorem jpoly_zero (n : ℕ) (c : ℕ → E) : jpoly n c 0 = c 0 := by
  unfold jpoly
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, zero_smul]) (by simp), pow_zero, one_smul]

/-- **Jets of compositions**: `[sⁿ] Ψ(γ(s)) = P_n(Taylor coefficients of γ)`. -/
theorem polyJ_comp {Ψ : E → ℝ} {γ : ℝ → E} {n : ℕ} (hΨ : ContDiffAt ℝ (n + 1) Ψ (γ 0))
    (hγ : ContDiffAt ℝ (n + 1) γ 0) :
    taylorCoeff n (fun s => Ψ (γ s)) = polyJ Ψ (fun k => taylorCoeffV k γ) n :=
  taylorCoeff_comp_jet hΨ hγ

theorem iteratedDeriv_jpoly (n : ℕ) (c : ℕ → E) {i : ℕ} (hi : i ≤ n) :
    iteratedDeriv i (jpoly n c) 0 = (i.factorial : ℝ) • c i := by
  have h1 : jpoly n c = fun s => ∑ k ∈ Finset.range (n + 1), (fun k s => s ^ k • c k) k s := rfl
  rw [h1, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_sum (f := fun k (s : ℝ) => s ^ k • c k) (u := Finset.range (n + 1)) (i := i)
      (fun k _ => (contDiff_id.pow k).smul contDiff_const)]
  rw [Finset.sum_apply, sum_apply]
  have h2 : ∀ k, iteratedFDeriv ℝ i (fun s : ℝ => s ^ k • c k) 0 (fun _ => 1) =
      if i = k then (k.factorial : ℝ) • c k else 0 := by
    intro k
    rw [← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_smul_const ((contDiff_id.pow k).contDiffAt) (c k)]
    have h3 : iteratedDeriv i (fun x : ℝ => x ^ k) 0 = ((if i = k then k.factorial else 0 : ℕ) : ℝ) :=
      iteratedDeriv_fun_pow_zero
    rw [h3]
    split_ifs <;> simp
  simp only [h2]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) i, if_pos (Finset.mem_range.2 (by omega))]

theorem norm_iteratedFDeriv_jpoly (n : ℕ) (c : ℕ → E) {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (jpoly n c) 0‖ = i.factorial * ‖c i‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_jpoly n c hi, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- **The linear part.** -/
theorem polyJ_lin {Ψ : E → ℝ} {n : ℕ} (hn : 1 ≤ n) (hΨ : ContDiffAt ℝ (n + 1) Ψ 0) (c c' : ℕ → E)
    (h0 : c 0 = 0) (heq : ∀ k < n, c k = c' k) :
    polyJ Ψ c n = polyJ Ψ c' n + fderiv ℝ Ψ 0 (c n - c' n) := by
  set p : ℝ → E := fun s => ∑ k ∈ Finset.range n, s ^ k • c k with hp
  have hpc : ContDiff ℝ (n + 1) p := ContDiff.sum fun k _ => (contDiff_id.pow k).smul contDiff_const
  have hp0 : p 0 = 0 := by
    simp only [hp]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, zero_smul]) (by simp; omega), pow_zero,
      one_smul, h0]
  have e1 : ∀ s, jpoly n c s = p s + s ^ n • c n := fun s => by
    simp only [jpoly, hp, Finset.sum_range_succ]
  have e2 : ∀ s, jpoly n c' s = p s + s ^ n • c' n := fun s => by
    simp only [jpoly, hp, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [heq k (Finset.mem_range.1 hk)]
  unfold polyJ
  simp only [e1, e2]
  rw [taylorCoeff_lin hn hΨ hpc hp0, taylorCoeff_lin hn hΨ hpc hp0, map_sub]
  ring

/-- **The bound** by Faà di Bruno. -/
theorem abs_polyJ_le {Ψ : E → ℝ} {n : ℕ} {c : ℕ → E} (hΨ : ContDiffAt ℝ n Ψ 0) (h0 : c 0 = 0) {C M : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Ψ 0‖ ≤ C) (hM : 0 ≤ M) (hc : ∀ k ≤ n, ‖c k‖ ≤ M) :
    |polyJ Ψ c n| ≤ C * (n.factorial * (1 + M)) ^ n := by
  have hD1 : (1 : ℝ) ≤ n.factorial * (1 + M) := by
    have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    nlinarith
  have hΨ' : ContDiffAt ℝ n Ψ (jpoly n c 0) := by rw [jpoly_zero, h0]; exact hΨ
  have hC' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i Ψ (jpoly n c 0)‖ ≤ C := by rw [jpoly_zero, h0]; exact hC
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (jpoly n c) 0‖ ≤ (n.factorial * (1 + M)) ^ i := by
    intro i h1 hi
    rw [norm_iteratedFDeriv_jpoly n c hi]
    calc (i.factorial : ℝ) * ‖c i‖ ≤ n.factorial * (1 + M) := by
          have hf : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
          have := hc i hi
          nlinarith [norm_nonneg (c i), (by exact_mod_cast i.factorial_pos : (0 : ℝ) < i.factorial)]
      _ = (n.factorial * (1 + M)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hD1 h1
  have h := norm_iteratedFDeriv_comp_le_at hΨ' ((contDiff_jpoly n c).contDiffAt) hC' hD
  unfold polyJ taylorCoeff
  rw [abs_div, abs_of_pos (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n.factorial), div_le_iff₀
    (by exact_mod_cast n.factorial_pos), ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc ‖iteratedFDeriv ℝ n (fun s => Ψ (jpoly n c s)) 0‖ ≤ n.factorial * C * (n.factorial * (1 + M)) ^ n := h
    _ = _ := by ring

/-- `(v, s) ↦ Σ_k s^k v_k`. -/
def polyArg (n : ℕ) (x : (Fin (n + 1) → E) × ℝ) : E := ∑ k : Fin (n + 1), x.2 ^ (k : ℕ) • x.1 k

/-- `(v, s) ↦ Ψ(Σ_k s^k v_k)`. -/
def polyF (Ψ : E → ℝ) (n : ℕ) (x : (Fin (n + 1) → E) × ℝ) : ℝ := Ψ (polyArg n x)

theorem jpoly_eq_fin (n : ℕ) (c : ℕ → E) (s : ℝ) :
    jpoly n c s = ∑ k : Fin (n + 1), s ^ (k : ℕ) • (fun k : Fin (n + 1) => c k) k := by
  unfold jpoly
  rw [Fin.sum_univ_eq_sum_range (fun k => s ^ k • c k)]

theorem contDiff_polyArg (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (polyArg (E := E) n) := by
  unfold polyArg
  refine ContDiff.sum fun k _ => (contDiff_snd.pow _).smul ?_
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E) k).contDiff.comp contDiff_fst

theorem polyJ_eq_iteratedFDeriv {Ψ : E → ℝ} {n : ℕ} (c : ℕ → E)
    (hF : ContDiffAt ℝ n (polyF Ψ n) ((fun k : Fin (n + 1) => c k), 0)) :
    polyJ Ψ c n = iteratedFDeriv ℝ n (polyF Ψ n) ((fun k : Fin (n + 1) => c k), 0)
      (fun _ => ((0 : Fin (n + 1) → E), (1 : ℝ))) / n.factorial := by
  set v : Fin (n + 1) → E := fun k => c k
  set L : ℝ →L[ℝ] (Fin (n + 1) → E) × ℝ := ContinuousLinearMap.inr ℝ (Fin (n + 1) → E) ℝ
  have e1 : (fun s => Ψ (jpoly n c s)) = (fun y => polyF Ψ n ((v, 0) + y)) ∘ L := by
    funext s
    simp only [Function.comp_apply, L, ContinuousLinearMap.inr_apply, polyF, polyArg, jpoly_eq_fin]
    simp [v]
  have hF' : ContDiffAt ℝ n (fun y => polyF Ψ n ((v, 0) + y)) (L 0) := by
    rw [map_zero]
    have : ContDiffAt ℝ n (polyF Ψ n) ((v, 0) + 0) := by rw [add_zero]; exact hF
    exact this.comp (0 : (Fin (n + 1) → E) × ℝ) ((contDiff_const.add contDiff_id).contDiffAt)
  unfold polyJ taylorCoeff
  rw [e1, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_right_at L hF' le_rfl, map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  rfl

/-- **Continuity** of `P_n` in `c_0, …, c_n` at a jet with `c_0 = 0`. -/
theorem tendsto_polyJ {α : Type} {Ψ : E → ℝ} {n : ℕ} (hΨ : ContDiffAt ℝ n Ψ 0) {c : ℕ → E} (h0 : c 0 = 0)
    {l : Filter α} {cR : α → ℕ → E} (hR : ∀ k ≤ n, Tendsto (fun R => cR R k) l (𝓝 (c k)))
    (h0R : ∀ R, cR R 0 = 0) :
    Tendsto (fun R => polyJ Ψ (cR R) n) l (𝓝 (polyJ Ψ c n)) := by
  have hF : ∀ c' : ℕ → E, c' 0 = 0 → ContDiffAt ℝ n (polyF Ψ n) ((fun k : Fin (n + 1) => c' k), 0) := by
    intro c' h0'
    have hv : polyArg n (((fun k : Fin (n + 1) => c' k), (0 : ℝ)) : (Fin (n + 1) → E) × ℝ) = 0 := by
      unfold polyArg
      rw [← jpoly_eq_fin n c' 0, jpoly_zero, h0']
    have hΨ' : ContDiffAt ℝ n Ψ (polyArg n (((fun k : Fin (n + 1) => c' k), (0 : ℝ)) :
        (Fin (n + 1) → E) × ℝ)) := by rw [hv]; exact hΨ
    exact ContDiffAt.comp (g := Ψ) (f := polyArg n) _ hΨ' (contDiff_polyArg n).contDiffAt
  simp only [fun R => polyJ_eq_iteratedFDeriv (cR R) (hF (cR R) (h0R R)), polyJ_eq_iteratedFDeriv c (hF c h0)]
  refine Tendsto.div_const ?_ _
  have hv : Tendsto (fun R => (((fun k : Fin (n + 1) => cR R k), (0 : ℝ)) : (Fin (n + 1) → E) × ℝ)) l
      (𝓝 ((fun k : Fin (n + 1) => c k), 0)) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun k => hR k (by omega)) tendsto_const_nhds
  have hc := ((hF c h0).continuousAt_iteratedFDeriv (k := n) le_rfl).tendsto.comp hv
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => (Fin (n + 1) → E) × ℝ) ℝ
    (fun _ => ((0 : Fin (n + 1) → E), (1 : ℝ)))).continuous.tendsto _).comp hc

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem beta_nonneg (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) : 0 ≤ F.βs m := by
  have h1 := (hm1.2 m (Nat.lt_succ_self m)).1
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
  have hn : (0 : ℝ) ≤ (F.n : ℝ) - m := by
    have : (m : ℝ) ≤ F.n := by exact_mod_cast (hm1.lt).le
    linarith
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have h2 : 0 ≤ kappa N * ((F.n : ℝ) - m) * Real.log K.b :=
    mul_nonneg (mul_nonneg hk hn) (Real.log_nonneg hb)
  have h3 := K.three_le_βstar
  unfold hseq at h1
  linarith

theorem noiseNorm_pos (N : ℕ) (γ : ℝ) : 0 < noiseNorm N γ := (YMFlow.Lib.Haar.noiseDensity N γ).1

/-- The constant factor `z(β_m)^{-|links|}` of the transition density. -/
def cst (F : Flow K) (m : ℕ) : ℝ :=
  ((noiseNorm N (F.βs m))⁻¹) ^ Fintype.card (Link (Torus (F.side (m + 1))))

theorem cst_pos (F : Flow K) (m : ℕ) : 0 < cst F m :=
  pow_pos (inv_pos.2 (noiseNorm_pos N _)) _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

/-- The inverse block variables `w ↦ Q(U, w)⁻¹`. -/
def Wq (U : F.Fine m) (w : Ω (F.side (m + 1))) (e : Link (Torus (F.side (m + 1)))) : SU N :=
  (K.Q (F.side_succ hm1) U w e)⁻¹

theorem measurable_Wq2 : Measurable fun x : F.Fine m × Ω (F.side (m + 1)) => Wq F m hm1 x.1 x.2 :=
  measurable_pi_lambda _ fun e =>
    ((measurable_pi_apply e).comp (K.Q_meas (F.side_succ hm1))).inv

theorem measurable_Wq (U : F.Fine m) : Measurable (Wq F m hm1 U) :=
  (measurable_Wq2 F m hm1).comp measurable_prodMk_left

theorem Xi_eq (U : F.Fine m) (V : F.Coarse m) :
    F.Xi m hm1 U V = YMFlow.Lib.Haar.Gabs (omegaLaw (F.side (m + 1))) (F.βs m) (Wq F m hm1 U) V := rfl

theorem card_link (L : ℕ+) :
    (Fintype.card (Link (Torus L)) : ℝ) = 4 * Fintype.card (Pt (Torus L)) := by
  rw [show Fintype.card (Link (Torus L)) = Fintype.card (Pt (Torus L)) * Fintype.card Dir from
    Fintype.card_prod _ _, show Fintype.card Dir = 4 from Fintype.card_fin 4]
  push_cast
  ring

theorem Xi_bounds (U : F.Fine m) (V : F.Coarse m) :
    Real.exp (-(8 * F.βs m * (Fintype.card (Pt (Torus (F.side (m + 1)))) : ℝ))) ≤ F.Xi m hm1 U V ∧
      F.Xi m hm1 U V ≤ 1 := by
  have h := Gabs_bounds (omegaLaw (F.side (m + 1))) (beta_nonneg F hm1) (measurable_Wq F m hm1 U) V
  rw [Xi_eq]
  refine ⟨le_trans (le_of_eq ?_) h.1, h.2⟩
  rw [card_link]
  congr 1
  ring

theorem transDens_eq (hk : m < m + 1) (U : F.Fine m) (V : F.Coarse m) :
    F.transDens m (m + 1) hm1 hk U V = cst F m * F.Xi m hm1 U V := by
  unfold Flow.transDens
  rw [dif_pos rfl]
  unfold Flow.transStep cst
  rw [div_eq_inv_mul, inv_pow]

theorem trans_step (hk : m < m + 1) :
    Trans (F.transDens m (m + 1) hm1 hk) (F.tauKM m (m + 1) hm1 hk) := by
  have hp : F.transDens m (m + 1) hm1 hk = fun U V => cst F m *
      YMFlow.Lib.Haar.Gabs (omegaLaw (F.side (m + 1))) (F.βs m) (Wq F m hm1 U) V :=
    funext fun U => funext fun V => transDens_eq F m hm1 hk U V
  have hr : RegFam (F.transDens m (m + 1) hm1 hk) := by
    rw [hp]
    exact (regFam_Gabs (omegaLaw (F.side (m + 1))) (F.βs m) (measurable_Wq F m hm1)).const_mul _
  have hc := cst_pos F m
  have hb : ∀ U V, cst F m * Real.exp (-(8 * F.βs m *
      (Fintype.card (Pt (Torus (F.side (m + 1)))) : ℝ))) ≤ F.transDens m (m + 1) hm1 hk U V ∧
      F.transDens m (m + 1) hm1 hk U V ≤ cst F m * 1 := fun U V => by
    rw [transDens_eq]
    have := Xi_bounds F m hm1 U V
    exact ⟨mul_le_mul_of_nonneg_left this.1 hc.le, mul_le_mul_of_nonneg_left this.2 hc.le⟩
  have h0 : 0 < cst F m * Real.exp (-(8 * F.βs m *
      (Fintype.card (Pt (Torus (F.side (m + 1)))) : ℝ))) := mul_pos hc (Real.exp_pos _)
  refine ⟨hr, hr.neg_log h0 hb, fun V => ?_, ⟨_, _, h0, hb⟩, fun U V => ?_⟩
  · simp only [transDens_eq]
    exact ((YMFlow.Lib.Misc.measurable_Xi' (F := F) (m := m) (hm1 := hm1) V)).const_mul _
  · unfold Flow.tauKM
    rw [neg_neg, Real.exp_log (h0.trans_le (hb U V).1)]

/-- (e.outputdensity) as an average over the fine field and the random choices. -/
theorem energy_Gabs [IsProbabilityMeasure (F.law m hm1.prev)] (V : F.Coarse m) :
    Real.exp (-F.energyAt (m + 1) hm1 V) = cst F m *
      YMFlow.Lib.Haar.Gabs ((F.law m hm1.prev).prod (omegaLaw (F.side (m + 1)))) (F.βs m)
        (fun x => Wq F m hm1 x.1 x.2) V :=
  YMFlow.Lib.Haar.energy_eq_Pointwise (YMFlow.Lib.Haar.map_mul_right_haar N) (YMFlow.Lib.Haar.noiseDensity N) (YMFlow.Lib.Haar.posStmt N) (F.side_succ hm1)
    (K.Q (F.side_succ hm1)) (K.Q_meas (F.side_succ hm1)) (F.βs m) (F.law m hm1.prev)
    (F.energyAt (m + 1) hm1) (F.energy m hm1) V

theorem energy_ZZ [IsProbabilityMeasure (F.law m hm1.prev)] (hk : m < m + 1) (V : F.Coarse m) :
    Real.exp (-F.energyAt (m + 1) hm1 V) =
      ZZ (F.law m hm1.prev) (F.transDens m (m + 1) hm1 hk) V := by
  rw [energy_Gabs]
  unfold ZZ
  simp only [transDens_eq]
  rw [integral_const_mul]
  congr 1
  unfold YMFlow.Lib.Haar.Gabs
  rw [integral_prod]
  · rfl
  · have hm : Measurable fun x : F.Fine m × Ω (F.side (m + 1)) =>
        ∑ e, YMFlow.rho (V e * Wq F m hm1 x.1 x.2 e) :=
      Finset.measurable_sum _ fun e _ => (YMFlow.continuous_rho N).measurable.comp
        (measurable_const.mul ((measurable_pi_apply e).comp (measurable_Wq2 F m hm1)))
    have hm' : Measurable fun x : F.Fine m × Ω (F.side (m + 1)) =>
        Real.exp (-(F.βs m * ∑ e, YMFlow.rho (V e * Wq F m hm1 x.1 x.2 e))) := by fun_prop
    refine Integrable.of_bound hm'.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (beta_nonneg F hm1)
      (YMFlow.Lib.Haar.sum_rho_mem_Icc fun e => V e * Wq F m hm1 x.1 x.2 e).1)

theorem regFam_energy [IsProbabilityMeasure (F.law m hm1.prev)] :
    RegFam fun (_ : Unit) (V : F.Coarse m) => F.energyAt (m + 1) hm1 V := by
  have h1 := (regFam_Gabs (X := Unit) ((F.law m hm1.prev).prod (omegaLaw (F.side (m + 1))))
    (F.βs m) (W := fun _ x => Wq F m hm1 x.1 x.2) fun _ => measurable_Wq2 F m hm1).const_mul (cst F m)
  have hc := cst_pos F m
  have h2 := h1.neg_log (c := cst F m * Real.exp (-(F.βs m * (2 * Fintype.card
      (Link (Torus (F.side (m + 1)))))))) (A := cst F m * 1) (mul_pos hc (Real.exp_pos _))
    fun _ V => by
      have := Gabs_bounds ((F.law m hm1.prev).prod (omegaLaw (F.side (m + 1))))
        (beta_nonneg F hm1) (measurable_Wq2 F m hm1) V
      exact ⟨mul_le_mul_of_nonneg_left this.1 hc.le, mul_le_mul_of_nonneg_left this.2 hc.le⟩
  have e : (fun (_ : Unit) (V : F.Coarse m) => F.energyAt (m + 1) hm1 V) = fun _ V =>
      -Real.log (cst F m * YMFlow.Lib.Haar.Gabs ((F.law m hm1.prev).prod (omegaLaw (F.side (m + 1)))) (F.βs m)
        (fun x => Wq F m hm1 x.1 x.2) V) := by
    funext _ V
    rw [← energy_Gabs, Real.log_exp, neg_neg]
  rw [e]
  exact h2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- Smoothness of `a ↦ F(e^a V)` at `0` gives the Core's `IsCk` on all links. -/
theorem isCk_of_contDiff {L : ℕ+} {k : WithTop ℕ∞} {F : Field (Torus L) (SU N) → ℝ}
    (h : ∀ V, ContDiff ℝ k (fun a : Link (Torus L) → Lie N => F (HS.expMul a V))) :
    IsCk k F Finset.univ := by
  intro V
  have hr : ContDiff ℝ k (fun a : ↥(Finset.univ : Finset (Link (Torus L))) → Lie N =>
      (extendZero Finset.univ a : Link (Torus L) → Lie N)) := by
    refine contDiff_pi.2 fun e => ?_
    have e1 : (fun a : ↥(Finset.univ : Finset (Link (Torus L))) → Lie N =>
        extendZero Finset.univ a e) = fun a => a ⟨e, Finset.mem_univ e⟩ := by
      funext a
      simp [extendZero]
    rw [e1]
    exact contDiff_apply ℝ (Lie N) _
  exact ((h V).comp hr).contDiffAt

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_line_fst (τ₀ s : ℝ) :
    HasDerivAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) τ₀ :=
  (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ s)

theorem hasDerivAt_line_snd (τ s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => ((τ, s) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) s₀ :=
  (hasDerivAt_const s₀ τ).prodMk (hasDerivAt_id s₀)

/-- The derivative of `τ ↦ ∂_sψ(τ, 0)` at `0` is `∂_τ∂_sψ(0)` (copied from M2 `Orbit/Calc`). -/
theorem hasDerivAt_partial {ψ : ℝ × ℝ → E} (hψ : ContDiffAt ℝ 2 ψ 0) :
    HasDerivAt (fun τ : ℝ => fderiv ℝ ψ (τ, 0) (0, 1)) (fderiv ℝ (fderiv ℝ ψ) 0 (1, 0) (0, 1)) 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ ψ) 0 :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun τ : ℝ => fderiv ℝ ψ (τ, 0)) (fderiv ℝ (fderiv ℝ ψ) 0 (1, 0)) 0 :=
    h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line_fst 0 0) rfl
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) ((0, 1) : ℝ × ℝ))
  simpa using h3

/-- **The second derivative identity** (copied from M2 `Orbit/Calc`): if `G(Ψ(τ, s))` does not depend on
`s` near `0`, then `D²G(0)[∂_τΨ, ∂_sΨ] + DG(0)[∂_τ∂_sΨ] = 0`. -/
theorem second_identity {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ}
    {Ψ : ℝ × ℝ → V} (hG : ContDiffAt ℝ 2 G 0) (hΨ : ContDiffAt ℝ 2 Ψ 0) (h0 : Ψ 0 = 0) {K : ℝ → ℝ}
    (hK : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), G (Ψ p) = K p.1) :
    fderiv ℝ (fderiv ℝ G) 0 (fderiv ℝ Ψ 0 (1, 0)) (fderiv ℝ Ψ 0 (0, 1)) +
      fderiv ℝ G 0 (fderiv ℝ (fderiv ℝ Ψ) 0 (1, 0) (0, 1)) = 0 := by
  have hΨev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ Ψ p :=
    (hΨ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hGev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ G (Ψ p) := by
    have ht : Tendsto Ψ (𝓝 0) (𝓝 0) := by
      have := hΨ.continuousAt.tendsto
      rwa [h0] at this
    exact ht.eventually ((hG.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have hD : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), fderiv ℝ G (Ψ p) (fderiv ℝ Ψ p (0, 1)) = 0 := by
    filter_upwards [hΨev, hGev, hK.eventually_nhds] with p h1 h2 h3
    have hc : HasDerivAt (fun s => G (Ψ (p.1, s))) (fderiv ℝ G (Ψ p) (fderiv ℝ Ψ p (0, 1))) p.2 :=
      (h2.hasFDerivAt.comp p h1.hasFDerivAt).comp_hasDerivAt_of_eq p.2 (hasDerivAt_line_snd p.1 p.2)
        rfl
    have hev : (fun s => G (Ψ (p.1, s))) =ᶠ[𝓝 p.2] fun _ => K p.1 :=
      ((Continuous.prodMk_right p.1).tendsto p.2).eventually h3
    exact hc.unique ((hasDerivAt_const p.2 (K p.1)).congr_of_eventuallyEq hev)
  have hk : (fun τ : ℝ => fderiv ℝ G (Ψ (τ, 0)) (fderiv ℝ Ψ (τ, 0) (0, 1))) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
      exact (Continuous.prodMk_left (X := ℝ) (0 : ℝ)).tendsto 0
    exact ht.eventually hD
  have hGd : DifferentiableAt ℝ (fderiv ℝ G) 0 :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun τ : ℝ => Ψ (τ, 0)) (fderiv ℝ Ψ 0 (1, 0)) 0 :=
    (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_line_fst 0 0) rfl
  have ha : HasDerivAt (fun τ : ℝ => fderiv ℝ G (Ψ (τ, 0))) (fderiv ℝ (fderiv ℝ G) 0 (fderiv ℝ Ψ 0 (1, 0)))
      0 := hGd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by rw [← h0]; rfl)
  have h4 := (ha.clm_apply (hasDerivAt_partial hΨ)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hk)
  rw [Prod.mk_zero_zero, h0] at h4
  simpa using h4

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem derivForm_perm (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ))
    (hG : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G Y) (l : ℕ) (σ : Equiv.Perm (Fin l))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    derivForm G Y l (es ∘ σ) (Xs ∘ σ) = derivForm G Y l es Xs := by
  by_cases h : ∀ i, es i ∈ Y
  · have h' : ∀ i, (es ∘ σ) i ∈ Y := fun i => h (σ i)
    rw [derivForm, dif_pos h', derivForm, dif_pos h,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hc : ContDiffAt ℝ (l : WithTop ℕ∞) (chart G Y 1) 0 :=
      (hG 1).of_le (by exact_mod_cast le_top)
    exact YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm l (chart G Y 1) 0 hc σ
      (fun i => ContinuousLinearMap.single ℝ (fun _ : Y => Lie N) ⟨es i, h i⟩ (Xs i))
  · have h' : ¬ ∀ i, (es ∘ σ) i ∈ Y := fun h' => h fun i => by
      simpa using h' (σ.symm i)
    rw [derivForm, dif_neg h', derivForm, dif_neg h]
    rfl

/-- `B(t) = Σ_i t_i X_i δ_{e_i}`. -/
def Bt {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (t : Fin l → ℝ) : Link ℤ →₀ Lie N :=
  ∑ i, t i • Finsupp.single (es i) (Xs i)

/-- `M_F v = Σ_{σ : Fin m → Fin l} F(e∘σ)(X∘σ) Π_k v_k(σ k)`. -/
def MF {l m : ℕ} (F : Form N m) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => (Fin l → ℝ)) ℝ :=
  ∑ σ : Fin m → Fin l, F (es ∘ σ) (Xs ∘ σ) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
      (fun k => ContinuousLinearMap.proj (σ k))

theorem MF_apply {l m : ℕ} (F : Form N m) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (v : Fin m → Fin l → ℝ) :
    MF F es Xs v = ∑ σ : Fin m → Fin l, F (es ∘ σ) (Xs ∘ σ) * ∏ k, v k (σ k) := by
  simp [MF, sum_apply, smul_apply, ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem Bt_apply {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) (t : Fin l → ℝ) (e : Link ℤ) :
    Bt es Xs t e = ∑ i, if es i = e then t i • Xs i else 0 := by
  simp only [Bt, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

end YMFlow.Lib.Taylor
