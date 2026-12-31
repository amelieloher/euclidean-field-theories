module

public import YMFlow.M1.Proofs.Tail.Obs
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04

/-!
# The two sides of the chessboard estimate (helper of Tail, Steps 2-3)

On `Λ_0` with blocks of side `ℓ = b^m d`, `d = 2h₀+1`, and `F = F_{p₀}` (as a real function):
`E_ν[F] = E_{μ_m}[G_{p₀}]`, and `E_ν[∏_x F(U^{Θ_x})] ≤ E_{μ_m}[exp(κ Σ_q ψ)]` (locality, Statement 5.1(ii),
independence given `U_0`). `F` is bounded Borel, `≥ 0`, and depends only on the links in `{0, …, ℓ}⁴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem rad_bounds (hloc : _root_.YMFlow.Realise.LocalStmt K) (m : ℕ) {h₀ : ℕ}
    (hh : 3 * K.R₀ + 9 ≤ 2 * h₀) :
    Lib.Misc.rad K m + K.b ^ m ≤ K.b ^ m * h₀ ∧
    2 * (Lib.Misc.rad K m + K.b ^ m) + K.b ^ m < K.b ^ m * (2 * h₀ + 1) ∧
    K.b ^ m * h₀ + (Lib.Misc.rad K m + K.b ^ m) + 1 ≤ K.b ^ m * (2 * h₀ + 1) := by
  have h1 := Nat.mul_le_mul_left (K.R₀ + 2) (hloc.1 m)
  have hB : 1 ≤ K.b ^ m := Nat.one_le_pow _ _ (by have := K.three_le_b; omega)
  have h2 := Nat.mul_le_mul_left (K.b ^ m) hh
  unfold Lib.Misc.rad
  set s := ∑ i ∈ Finset.Icc 1 m, K.b ^ i
  set B := K.b ^ m
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- `F_q` as a real function. -/
def fr (m : ℕ) (hm : F.Def m) (κ τ : ℝ) (q : Plaq (Torus (F.side m)))
    (U : Field (Torus (F.side 0)) (SU N)) : ℝ :=
  (fq F m hm κ τ q U).toReal

theorem measurable_psumExp {L : ℕ+} (κ τ : ℝ) :
    Measurable fun V : Field (Torus L) (SU N) => ENNReal.ofReal (Real.exp (κ * psum τ V)) := by
  apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
  unfold psum
  refine Finset.measurable_sum _ fun p _ => ?_
  have hp : Measurable fun U : Field (Torus L) (SU N) => absSU (hol U p) := by
    apply Lib.Gaussian.measurable_absSU.comp
    unfold hol
    fun_prop
  exact (hp.pow_const 2).min (measurable_const.mul hp)

theorem fq_ne_top {m : ℕ} (hm : F.Def m) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (q : Plaq (Torus (F.side m)))
    (U : Field (Torus (F.side 0)) (SU N)) : fq F m hm κ τ q U ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fq_le F hm hκ τ q U)

/-- `E_ν[F_q] = E_{μ_m}[G_q]`. -/
theorem chess_lhs (hJ : _root_.YMFlow.Joint.Stmt N ε K) {m : ℕ} (hm : F.Def m) {κ : ℝ} (hκ : 0 ≤ κ)
    (τ : ℝ) (q : Plaq (Torus (F.side m))) :
    ∫ U, fr F m hm κ τ q U ∂(wilsonLaw (F.side 0) (F.βs 0)) =
      (∫⁻ V, gq κ τ q V ∂(F.law m hm)).toReal := by
  have hG := ((hJ.2 F).1 m hm).2.2.2
  unfold fr
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun U => ENNReal.toReal_nonneg)
    (measurable_fq F hG κ τ q).ennreal_toReal.aestronglyMeasurable,
    lintegral_law F hJ hm (measurable_gq κ τ q)]
  congr 1
  refine lintegral_congr fun U => ?_
  exact ENNReal.ofReal_toReal (fq_ne_top F hm hκ τ q U)

theorem fr_boundedBorel (hJ : _root_.YMFlow.Joint.Stmt N ε K) {m : ℕ} (hm : F.Def m) {κ : ℝ}
    (hκ : 0 ≤ κ) (τ : ℝ) (q : Plaq (Torus (F.side m))) : IsBoundedBorel (fr F m hm κ τ q) := by
  have hG := ((hJ.2 F).1 m hm).2.2.2
  refine ⟨(measurable_fq F hG κ τ q).ennreal_toReal, Real.exp (κ * 4), fun U => ?_⟩
  unfold fr
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (fq_le F hm hκ τ q U)
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

theorem attachPt_base {m : ℕ} (hm : F.Def m) (h₀ : ℕ) :
    F.attachPt m (basePt (F.side m) h₀) = fun _ => ((K.b ^ m * h₀ : ℕ) : Torus (F.side 0)) := by
  funext α
  exact Lib.LatticeSym.scl_congr (Lib.LatticeSym.side_zero F hm) _ h₀ rfl

theorem attachPt_chess {m : ℕ} (hm : F.Def m) (h₀ : ℕ) {M : ℕ} (x : Dir → Fin M)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    F.attachPt m (Lib.Misc.qPlaq (chessSym (2 * h₀ + 1) x) (basePt (F.side m) h₀, ij)).1 =
      fun α => ((K.b ^ m * ((x α : ℕ) * (2 * h₀ + 1) + delta h₀ x ij α) : ℕ) :
        Torus (F.side 0)) := by
  funext α
  exact Lib.LatticeSym.scl_congr (Lib.LatticeSym.side_zero F hm) _ _ (qPlaq_chess h₀ x ij α).symm

/-- `F_{p₀}` depends only on the links in the block `{0, …, ℓ}⁴`. -/
theorem fr_dependsOn (hJ : _root_.YMFlow.Joint.Stmt N ε K) (hloc : _root_.YMFlow.Realise.LocalStmt K)
    {m : ℕ} (hm : F.Def m) (κ τ : ℝ) {h₀ M : ℕ} (hM : 0 < M)
    (hside : (F.side 0 : ℕ) = 2 * M * (K.b ^ m * (2 * h₀ + 1))) (hh : 3 * K.R₀ + 9 ≤ 2 * h₀)
    (ij : {ij : Dir × Dir // ij.1 < ij.2}) :
    DependsOn (fr F m hm κ τ (basePt (F.side m) h₀, ij))
      (linksWithin fun z : Pt (Torus (F.side 0)) => ∀ α, (z α).val ≤ K.b ^ m * (2 * h₀ + 1)) := by
  have hG := ((hJ.2 F).1 m hm).2.2.2
  obtain ⟨hRh, -, hblock⟩ := rad_bounds hloc m hh
  have hB : 0 < K.b ^ m := Nat.pow_pos (by have := K.three_le_b; omega)
  have hL : K.b ^ m * (2 * h₀ + 1) < (F.side 0 : ℕ) := by
    rw [hside]
    have h1 : 0 < K.b ^ m * (2 * h₀ + 1) := Nat.mul_pos hB (by omega)
    have h2 : 2 ≤ 2 * M := by omega
    calc K.b ^ m * (2 * h₀ + 1) < 2 * (K.b ^ m * (2 * h₀ + 1)) := by omega
      _ ≤ 2 * M * (K.b ^ m * (2 * h₀ + 1)) := Nat.mul_le_mul_right _ h2
  intro U U' hUU'
  have hc := fq_congr F hloc hG κ τ (basePt (F.side m) h₀, ij)
    {z | pdist z (F.attachPt m (basePt (F.side m) h₀)) ≤ Lib.Misc.rad K m + K.b ^ m} (fun z hz => hz)
    (U := U) (U' := U') fun e he => by
      have he' : pdist e.1 (fun _ => ((K.b ^ m * h₀ : ℕ) : Torus (F.side 0))) ≤
          Lib.Misc.rad K m + K.b ^ m := by
        have := he
        simp only [Set.mem_setOf_eq, attachPt_base F hm] at this
        exact this
      exact hUU' e (ball_in_block hRh hblock hL e he')
  unfold fr
  rw [hc]

end YMFlow.M1.Tail
