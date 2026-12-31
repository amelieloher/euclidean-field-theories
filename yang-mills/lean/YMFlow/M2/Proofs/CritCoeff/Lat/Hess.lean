module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Main
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Critical.XS1

/-!
# The second derivative on a lattice: lower bound, inverse, smoothness
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {G cM r ρB : ℝ} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

/-- **The lower bound** `cM/2` of the second derivative. -/
theorem form_lower (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB)
    (s : Finset (L.FL N)) (x : L.FL N → ℝ) :
    cM / 2 * ∑ p ∈ s, x p ^ 2 ≤
      ∑ p ∈ s, ∑ p' ∈ s, x p * Lib.Critical.kmat (Lib.Critical.bas (Lie N)) ((Lib.Critical.latFam K W D.KJ D.CQ L).hk z) (L.fl p) (L.fl p') * x p' :=
  Lib.Critical.kmat_form_lower P.F.pos P.hr.lt P.hr.pos hz s x

/-- The operator of the second derivative is invertible. -/
theorem exists_inv (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) :
    (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).IsInvertible ∧
    (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).inverse.comp (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z) =
      ContinuousLinearMap.id ℝ _ ∧
    (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).comp (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).inverse =
      ContinuousLinearMap.id ℝ _ ∧
    ‖(Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).inverse‖ ≤ 2 * G := by
  have F2 := P.F.fix2
  have hz' : z ∈ Metric.ball 0 D.ρ := by rw [mem_ball_zero_iff]; exact hz.trans_lt P.hr.lt
  obtain ⟨Kz, k1, k2, k3⟩ := F2.inv hz' ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz F2.M₂_nonneg) F2.G_nonneg).trans P.hr.contr)
  rw [ContinuousLinearMap.inverse_eq k2 k1]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse k2 k1, k1, k2, k3⟩

/-- The kernel of the inverse. -/
def Cker (_P : Pack K W D L Sd G cM r ρB Γ Ψ) (z : L.ZP N) (p p' : L.FL N) : ℝ :=
  Lib.Critical.kmat (Lib.Critical.bas (Lie N)) (Lib.Resolvent.ent (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).inverse) (L.fl p) (L.fl p')

/-- The kernel of the second derivative. -/
def Hker (_P : Pack K W D L Sd G cM r ρB Γ Ψ) (z : L.ZP N) (p p' : L.FL N) : ℝ :=
  Lib.Critical.kmat (Lib.Critical.bas (Lie N)) ((Lib.Critical.latFam K W D.KJ D.CQ L).hk z) (L.fl p) (L.fl p')

theorem ent_inv_le (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) (e e' : L.Fr) :
    ‖Lib.Resolvent.ent (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z).inverse e e'‖ ≤
      2 * (2 * G) * Real.exp (-(Lib.Critical.lRate K W D G * L.dF e e')) := by
  have hT := Lib.Critical.latFam_good K W D L
  have hD := Lib.Critical.latFam_decay K W D L
  have hz' : z ∈ Metric.ball 0 D.ρ := by rw [mem_ball_zero_iff]; exact hz.trans_lt P.hr.lt
  obtain ⟨-, k1, k2, k3⟩ := P.exists_inv hz
  have hG : 0 ≤ G := P.F.G_nonneg
  obtain ⟨l1, l2, l3⟩ := Lib.Critical.lRate_spec K W D hG
  have hb : ∀ e e', ‖(Lib.Critical.latFam K W D.KJ D.CQ L).hk z e e'‖ * Real.exp (c / 2 * L.dF e e') ≤
      (Lib.Critical.latFam K W D.KJ D.CQ L).beta 2 e e' * Real.exp (c / 2 * L.dF e e') := fun e e' =>
    mul_le_mul_of_nonneg_right (hT.norm_hk_le hD hz' e e') (Real.exp_pos _).le
  have hs : ∀ e, Summable fun e' => ‖(Lib.Critical.latFam K W D.KJ D.CQ L).hk z e e'‖ * Real.exp (c / 2 * L.dF e e') := fun e =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Real.exp_pos _).le) (hb e)
      (hD.summable_beta hT 2 e).1
  exact Lib.Resolvent.combesThomas L.pdF (hT.rep_hk hD hz') (half_pos W.c_pos) hs
    (fun e => ((hs e).tsum_le_tsum (hb e) (hD.summable_beta hT 2 e).1).trans (hD.summable_beta hT 2 e).2)
    k1 k2 k3 l1.le l2 l3 e e'

/-- **The kernel of the inverse decays.** -/
theorem Cker_le (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) (p p' : L.FL N) :
    |P.Cker z p p'| ≤ 4 * G * Real.exp (-(Lib.Critical.lRate K W D G * L.d p.1.1 p'.1.1)) := by
  refine (Lib.Critical.abs_kmat_le _ _ _ _).trans ((P.ent_inv_le hz _ _).trans (le_of_eq ?_))
  rw [L.pdF.symm]
  show 2 * (2 * G) * Real.exp (-(Lib.Critical.lRate K W D G * L.d p.1.1 p'.1.1)) = _
  ring

/-- **The kernels are inverse to each other**, with absolutely convergent sums. -/
theorem inv_ker (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : ‖z‖ ≤ 2 * r + ρB) (p p'' : L.FL N) :
    (Summable (fun p' => P.Hker z p p' * P.Cker z p' p'') ∧
      ∑' p', P.Hker z p p' * P.Cker z p' p'' = if p = p'' then 1 else 0) ∧
    Summable (fun p' => P.Cker z p p' * P.Hker z p' p'') ∧
      ∑' p', P.Cker z p p' * P.Hker z p' p'' = if p = p'' then 1 else 0 := by
  have hT := Lib.Critical.latFam_good K W D L
  have hD := Lib.Critical.latFam_decay K W D L
  have hz' : z ∈ Metric.ball 0 D.ρ := by rw [mem_ball_zero_iff]; exact hz.trans_lt P.hr.lt
  obtain ⟨-, k1, k2, -⟩ := P.exists_inv hz
  have hG : 0 ≤ G := P.F.G_nonneg
  obtain ⟨l1, -, -⟩ := Lib.Critical.lRate_spec K W D hG
  have hH := hT.rep_hk hD hz'
  have hS' := P.hS _ l1
  have hk := Lib.Resolvent.rowSum_of_decay (w := fun e e' => Real.exp (-(Lib.Critical.lRate K W D G * L.dF e e')))
    (by positivity) hS'.1 (P.ent_inv_le hz) (fun e => (hS'.2 e).1) fun e => (hS'.2 e).2
  have hC := Lib.Resolvent.rep_inv hH k2 k1 hk
  have hf : ∀ {a b : L.Fr → L.Fr → Lie N →L[ℝ] Lie N} {A B : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)} {S S' : ℝ},
      Lib.Resolvent.Rep A a S → Lib.Resolvent.Rep B b S' → B.comp A = ContinuousLinearMap.id ℝ _ →
      Summable (fun p' => Lib.Critical.kmat (Lib.Critical.bas (Lie N)) a (L.fl p) (L.fl p') * Lib.Critical.kmat (Lib.Critical.bas (Lie N)) b (L.fl p') (L.fl p'')) ∧
      ∑' p', Lib.Critical.kmat (Lib.Critical.bas (Lie N)) a (L.fl p) (L.fl p') * Lib.Critical.kmat (Lib.Critical.bas (Lie N)) b (L.fl p') (L.fl p'') =
        if p = p'' then 1 else 0 := fun {a b A B S S'} hA hB hBA => by
    obtain ⟨q1, q2⟩ := Lib.Critical.kmat_mul_id (Lib.Critical.bas (Lie N)) a b (fun e e'' =>
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
        (ContinuousLinearMap.opNorm_nonneg _)) (fun e' => mul_le_mul_of_nonneg_left (hA.norm_ent_le e' e)
        (ContinuousLinearMap.opNorm_nonneg _)) ((hB.summ e'').mul_right S))
      (fun e'' e X => hB.kernel_id hA hBA e'' e X) (L.fl p) (L.fl p'')
    refine ⟨((L.flE N).summable_iff (f := fun q => Lib.Critical.kmat (Lib.Critical.bas (Lie N)) a (L.fl p) q *
      Lib.Critical.kmat (Lib.Critical.bas (Lie N)) b q (L.fl p''))).2 q1, ?_⟩
    refine ((L.flE N).tsum_eq fun q => Lib.Critical.kmat (Lib.Critical.bas (Lie N)) a (L.fl p) q * Lib.Critical.kmat (Lib.Critical.bas (Lie N)) b q (L.fl p'')).trans
      (q2.trans ?_)
    exact if_congr (L.flE N).injective.eq_iff rfl rfl
  exact ⟨hf hH hC k1, hf hC hH k2⟩

/-- The point of the family at the critical field. -/
def zs (P : Pack K W D L Sd G cM r ρB Γ Ψ) (B : lp (fun _ : Link Rc => Lie N) ∞) : L.ZP N := (0, (P.sol B, B))

theorem norm_zs (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    ‖P.zs B‖ ≤ 2 * r + ρB := by
  have h1 : ‖P.zs B‖ = ‖(P.sol B, B)‖ := Lib.Critical.norm_embU _
  rw [h1]
  exact P.norm_pair ((P.sol_spec hB).1.trans (by linarith [P.hr.r_pos])) hB

/-! ## The second derivatives of `Ψ` -/

/-- The second derivative in the chart `exp(A)U` at `U = exp(a)`. -/
theorem critHess (P : Pack K W D L Sd G cM r ρB Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) (p p' : L.FL N) :
    dirDeriv (fun A => Ψ (fun f => expSU (B f)) (L.UZ (0, (a, B))) (expMul A (L.UZ (0, (a, B))))) 0
      ![p.1.1, p'.1.1] ![Lib.Critical.bas (Lie N) p.1.2, Lib.Critical.bas (Lie N) p'.1.2] = P.Hker (0, (a, B)) p p' := by
  have hz : ((0, (a, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ := P.memU ha hB
  rw [Hker, ← P.hΨ.iter2 hz p p', dirDeriv]
  congr 2
  funext t
  rw [L.UZ_slcU]
  simp only [Fin.sum_univ_two, zero_add]
  rfl

/-- The second derivative in the chart `exp(A)` at `A₀`. -/
theorem expHess (P : Pack K W D L Sd G cM r ρB Γ Ψ) {a : Lib.Critical.FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ ≤ 2 * r) (hB : ‖B‖ < ρB) (p p' : L.FL N) :
    dirDeriv (fun A => Ψ (fun f => expSU (B f)) (expField (L.extF (⇑a))) (expField A)) (L.extF (⇑a))
      ![p.1.1, p'.1.1] ![Lib.Critical.bas (Lie N) p.1.2, Lib.Critical.bas (Lie N) p'.1.2] = P.Hker (a, (0, B)) p p' := by
  have hz : ((a, (0, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ := P.memE ha hB
  rw [Hker, ← P.hΨ.iter2 hz p p', dirDeriv]
  have e0 : L.UZ (a, (0, B)) = expField (L.extF (⇑a)) := by
    have := L.UZ_slcE (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) 0 a B
    rw [map_zero, add_zero] at this
    simpa using this
  congr 2
  funext t
  rw [L.UZ_slcE, e0]
  simp only [Fin.sum_univ_two]
  rfl

end Pack

end YMFlow.M2.Proofs.CritCoeff
