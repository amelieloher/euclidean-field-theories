module

public import YMFlow.M2.Proofs.ThirdGauge.Growth
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.SUChart.SUChart08
import YMFlow.Lib.LatticeSym.XU1

/-!
# x.thirdgauge: balls, tails and the potential (10:298-305)

The links of `Y_m(e)` lie in a finite ball with at most `324 (log β_m)^{16}` links; `L^{16}e^{-cL^4}` is
of every order in `e^{-L}`; the union bound for the coordinates of a Gaussian field on a finite set;
the bound of `φ` from the bound of `∇φ` ("summing `∇φ` along a path").
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `|φ(y) - φ(x)| ≤ 4G₀(1 + |x-y|)^{E+1}` if `|∇φ(z,i)| ≤ G₀(1 + |x-z|)^E`. -/
theorem phi_bound (φ : Pt ℤ → Lie N) (x : Pt ℤ) {G0 E : ℝ} (hG0 : 0 ≤ G0) (hE : 0 ≤ E)
    (h : ∀ (z : Pt ℤ) (i : Dir), ‖grad φ (z, i)‖ ≤ G0 * (1 + (pdist x z : ℝ)) ^ E) (y : Pt ℤ) :
    ‖φ y - φ x‖ ≤ 4 * G0 * (1 + (pdist x y : ℝ)) ^ (E + 1) := by
  set p : ℝ := (pdist x y : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hG : 0 ≤ G0 * (1 + p) ^ E := mul_nonneg hG0 (Real.rpow_nonneg (by linarith) _)
  have hb := Lib.LatticeSym.path_bound φ x hG (∑ k, (x k - y k).natAbs) y rfl fun z i hz => by
    refine (h z i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by simp only [p]; gcongr) hE) hG0)
  have hn : ((∑ k, (x k - y k).natAbs : ℕ) : ℝ) ≤ 4 * p := by
    have : ∑ k, (x k - y k).natAbs ≤ 4 * pdist x y := by
      rw [Fin.sum_univ_four]
      have := Lib.LatticeSym.natAbs_le_pdist x y 0; have := Lib.LatticeSym.natAbs_le_pdist x y 1
      have := Lib.LatticeSym.natAbs_le_pdist x y 2; have := Lib.LatticeSym.natAbs_le_pdist x y 3
      omega
    simp only [p]; exact_mod_cast this
  refine hb.trans ?_
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  calc ((∑ k, (x k - y k).natAbs : ℕ) : ℝ) * (G0 * (1 + p) ^ E) ≤ 4 * p * (G0 * (1 + p) ^ E) :=
        mul_le_mul_of_nonneg_right hn hG
    _ ≤ 4 * (1 + p) * (G0 * (1 + p) ^ E) := by gcongr; linarith
    _ = _ := by ring

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
  {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}

/-- The union bound: `P(∃ g ∈ S, |Z_g| > t) ≤ |S| dim 2e^{-(t/(dim+1))²/(2V)}`. -/
theorem event_le (hZ : IsCentredGaussianField P Z Γ) {V : ℝ} (hV : 0 < V)
    (hΓ : ∀ g a, Γ (g, a) (g, a) ≤ V) (S : Finset (Link ℤ)) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ∃ g ∈ S, t < ‖Z ω g‖} ≤ ENNReal.ofReal (S.card * (Fintype.card (LieIdx N) *
      (2 * Real.exp (-((t / (Fintype.card (LieIdx N) + 1)) ^ 2 / (2 * V)))))) := by
  set d : ℝ := (Fintype.card (LieIdx N) : ℝ)
  set s := t / (d + 1)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hs : 0 ≤ s := by positivity
  have hsub : {ω | ∃ g ∈ S, t < ‖Z ω g‖} ⊆
      ⋃ g ∈ S, ⋃ a ∈ (Finset.univ : Finset (LieIdx N)),
        {ω | s < |inner ℝ (lieBasis N a) (Z ω g)|} := by
    intro ω ⟨g, hg, hlt⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_true_left]
    refine ⟨g, hg, ?_⟩
    by_contra hall
    push Not at hall
    have h1 : ‖Z ω g‖ ≤ d * s := (Lib.SUChart.norm_le_sum_inner _).trans
      ((Finset.sum_le_sum fun a _ => hall a).trans (by simp [d]))
    have h2 : d * s ≤ t := by
      simp only [s]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ g, P (⋃ a ∈ (Finset.univ : Finset (LieIdx N)),
      {ω | s < |inner ℝ (lieBasis N a) (Z ω g)|}) ≤
        ENNReal.ofReal (d * (2 * Real.exp (-(s ^ 2 / (2 * V))))) := fun g => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (Lib.Gaussian.coord_tail_eq hZ g a s).trans_le
      (Lib.Gaussian.gauss_tail (hΓ g a) hV hs)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hd]
    simp [d]
  refine (Finset.sum_le_sum fun g _ => hterm g).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end YMFlow.M2.Proofs.ThirdGauge
