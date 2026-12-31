module

public import YMFlow.M2.Proofs.ScalingAll.Four.Core
public import YMFlow.M2.Proofs.ScalingAll.JFam
public import YMFlow.M2.Proofs.ScalingAll.Pullback
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08

/-!
# The kernels `J_{m,j}`, `m ≤ ∞`, in Fourier space

The decay of `J` (LiftAll), the absolute summability of the columns `J1_f`, the bodies of l.km for all
`K_m`, `K_∞`, and CORE: `Π(q) (J1_f)^(q) = L_f(q)` for a.e. `q`, `L_f` the right side of (e.longlift).
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- The column `J1_f` of a kernel. -/
@[expose] def col (J : Kern) (f : Link ℤ) : Field ℤ ℝ := fun e => J e f

theorem act_unitField (J : Kern) (f : Link ℤ) : J.act (unitField f) = col J f := by
  funext e
  unfold Kern.act col unitField
  rw [tsum_eq_single f]
  · simp
  · intro f' hf'; simp [hf']

theorem finsupp_single_coe (f : Link ℤ) : ⇑(Finsupp.single f (1 : ℝ)) = unitField f := by
  funext e; simp [unitField, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The bodies of l.km for every `Kc i n`. -/
theorem body_Kc {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K) :
    ∃ c ν C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ν ∧ 0 < C ∧ ∀ (i : Idx K.params) (n : ℕ),
      ∃ G, M2.KmAll.Body c ν C (Kc K.params i n) G := by
  obtain ⟨-, -, c, ν, C, hc, hc1, hν, hC, hm, -, ⟨G, hG⟩, hinf⟩ := hKm
  refine ⟨c, ν, C, hc, hc1, hν, hC, fun i n => ?_⟩
  cases i with
  | inl m => exact ⟨_, (hm (m + n) 0).1⟩
  | inr Ki => exact ⟨G, (hinf Ki.1 G Ki.2 hG).1⟩

/-- The decay of `J_{m,j}` in the form `C^j e^{-cρ}` at the scale `ℓ = b^j`. -/
theorem jm_decay {p : BlockParams} {c C : ℝ} {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (e f : Link ℤ) :
    |J e f| ≤ C ^ j * Real.exp (-(c * rho (p.b ^ j) e f)) := by
  refine (hB.2 e f).trans (le_of_eq ?_)
  unfold rho
  push_cast
  ring_nf

theorem summable_exp_rho_col (L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) (f : Link ℤ) :
    Summable fun e : Link ℤ => Real.exp (-(a * rho L e f)) := by
  refine summable_of_tsum_ofReal_ne_top _ (fun e => (Real.exp_pos _).le) ?_
  refine ne_top_of_le_ne_top ?_ (col_sum_le L hL ha.le f)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (by simp) (Texp_ne_top ha)))

theorem summable_col {p : BlockParams} (hb : 1 ≤ p.b) {c C : ℝ} (hc : 0 < c) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (f : Link ℤ) : Summable fun e => |col J f e| := by
  refine Summable.of_nonneg_of_le (fun e => abs_nonneg _) (fun e => jm_decay hB e f)
    ((summable_exp_rho_col (p.b ^ j) (Nat.one_le_pow _ _ hb) hc f).mul_left _)

/-- `L(k)` is transverse where `h(k) ≠ 0`. -/
theorem longlift_perp {p : BlockParams} {c ν C : ℝ} {Km Kmj : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hBody : M2.KmAll.Body c ν C Km G) (j : ℕ) (B : Field ℤ ℝ) (k : Dir → ℝ) (hk : hvec k ≠ 0) :
    star (hvec k) ⬝ᵥ M2.LiftAll.longliftOf p Km Kmj j B k = 0 := by
  unfold M2.LiftAll.longliftOf
  rw [(hBody.1 k (Lib.SUChart.hsq_ne_of_hvec_ne hk)).1, ← mulVec_mulVec, ← mulVec_mulVec]
  exact Lib.SUChart.star_hvec_dot_piK k _

/-- **CORE for `J_{m,j}`**: `Π(q) (J1_f)^(q) = L_f(q)` for a.e. `q ∈ [-π,π]⁴`. -/
theorem jcore {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern} {j : ℕ}
    {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (f : Link ℤ) :
    ∀ᵐ k ∂μk, piK k *ᵥ fourierField (col J f) k =
      M2.LiftAll.longliftOf p Km Kmj j (unitField f) k := by
  obtain ⟨A, ψ, -, -, hJ, hLi, hA, -, -⟩ := hB.1 (Finsupp.single f 1)
  rw [finsupp_single_coe, act_unitField] at hJ
  rw [finsupp_single_coe] at hLi hA
  exact core_proj (summable_col hb hc hB f) hJ hLi hA (longliftOf_neg p Km Kmj j _)
    (fun k hk => longlift_perp hBody j _ k hk)

end YMFlow.M2.Proofs.ScalingAll
