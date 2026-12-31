module

public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.S1314.Analytic.Montel
import Phi44.Proofs.S1314.Analytic.Periodic

/-!
# Identification on the real slice of the tube

At line 4722, the real momenta at which the finite-volume identity holds
move with the torus size. Local uniform convergence permits these moving
evaluation points, including at the boundary of the Brillouin zone.
-/

public section

open Filter
open scoped Topology

namespace Phi44.Proofs

theorem isOpen_imTube (r : ℝ) : IsOpen (imTube r) := by
  apply isOpen_lt _ continuous_const
  exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
    (Complex.continuous_im.comp (continuous_apply k)).pow 2))

theorem real_mem_imTube {r : ℝ} (hr : 0 < r) (p : Fin 4 → ℝ) :
    (fun k => (p k : ℂ)) ∈ imTube r := by
  simpa [imTube, euclidNorm] using hr

theorem tendsto_eval_of_locallyUniformlyOn
    {U : Set (Fin 4 → ℂ)} (hU : IsOpen U) {F : ℕ → (Fin 4 → ℂ) → ℂ}
    {f : (Fin 4 → ℂ) → ℂ} (hF : TendstoLocallyUniformlyOn F f atTop U)
    {z : ℕ → Fin 4 → ℂ} {p : Fin 4 → ℂ} (hp : p ∈ U)
    (hz : Tendsto z atTop (𝓝 p)) (hf : ContinuousAt f p) :
    Tendsto (fun n => F n (z n)) atTop (𝓝 (f p)) := by
  have hclose : Tendsto (fun n => dist (F n (z n)) (f (z n))) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le dist_nonneg, ?_⟩
    intro ε hε
    obtain ⟨s, hs, hFs⟩ := (Metric.tendstoLocallyUniformlyOn_iff.mp hF) ε hε p hp
    have hsn : s ∈ 𝓝 p := (hU.nhdsWithin_eq hp) ▸ hs
    filter_upwards [hFs, hz.eventually_mem hsn] with n hn hzn
    exact (dist_comm _ _).trans_lt (hn (z n) hzn)
  have hc : Tendsto (fun n => f (z n)) atTop (𝓝 (f p)) := hf.tendsto.comp hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun n => dist_triangle (F n (z n)) (f (z n)) (f p))
  simpa only [zero_add] using hclose.add (tendsto_iff_dist_tendsto_zero.mp hc)

/-- Local uniform convergence transfers the real-slice identification and
periodicity from the approximants. -/
theorem exists_tube_extension_of_grid_limits {r : ℝ} (hr : 0 < r)
    (F : ℕ → (Fin 4 → ℂ) → ℂ) (A : (Fin 4 → ℝ) → ℂ)
    (hF : ∀ M, AnalyticOnNhd ℂ (F M) (imTube r))
    (hB : ∀ M z, z ∈ imTube r → ‖F M z‖ ≤ 2)
    (hgrid : ∀ p ∈ brillouinZone, ∃ q : ℕ → Fin 4 → ℝ,
      Tendsto q atTop (𝓝 p) ∧ Tendsto (fun M => F M (fun k => (q M k : ℂ))) atTop (𝓝 (A p)))
    (hper : ∀ M (p : Fin 4 → ℝ) (n : Fin 4 → ℤ),
      F M (fun k => ((p k + (2 * Real.pi) * n k : ℝ) : ℂ)) = F M (fun k => (p k : ℂ)))
    (hA : ∀ (p : Fin 4 → ℝ) (n : Fin 4 → ℤ), A (fun k => p k + (2 * Real.pi) * n k) = A p) :
    ∃ (f : (Fin 4 → ℂ) → ℂ) (a : ℕ → ℕ), StrictMono a ∧
      TendstoLocallyUniformlyOn (fun M => F (a M)) f atTop (imTube r) ∧
      AnalyticOnNhd ℂ f (imTube r) ∧
      (∀ z ∈ imTube r, ‖f z‖ ≤ 2) ∧ ∀ p : Fin 4 → ℝ, f (fun k => (p k : ℂ)) = A p := by
  have hU := isOpen_imTube r
  obtain ⟨f, a, ha, hconv, hf, hb⟩ :=
    exists_analytic_limit_subseq_of_bound hU F (by norm_num : (0 : ℝ) ≤ 2) hF hB
  refine ⟨f, a, ha, hconv, hf, hb, ?_⟩
  have hat := ha.tendsto_atTop
  have hBZ (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) : f (fun k => (p k : ℂ)) = A p := by
    obtain ⟨q, hq, hl⟩ := hgrid p hp
    have hz : Tendsto (fun M k => (q (a M) k : ℂ)) atTop (𝓝 (fun k => (p k : ℂ))) :=
      tendsto_pi_nhds.mpr fun k => Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp (hq.comp hat)) k)
    have hmem := real_mem_imTube hr p
    have he := tendsto_eval_of_locallyUniformlyOn hU hconv hmem hz
      ((hf _ hmem).continuousAt)
    exact tendsto_nhds_unique he (hl.comp hat)
  intro p
  obtain ⟨q, hq, n, hn⟩ := exists_brillouin_representative p
  have hqp : p = fun k => q k + (2 * Real.pi) * n k := funext hn
  have hp := hconv.tendsto_at (real_mem_imTube hr p)
  have hq' := hconv.tendsto_at (real_mem_imTube hr q)
  have hEq : f (fun k => (p k : ℂ)) = f (fun k => (q k : ℂ)) :=
    tendsto_nhds_unique_of_eventuallyEq hp hq'
      (Eventually.of_forall fun M => by simpa only [hqp, Function.comp_apply] using hper (a M) q n)
  rw [hEq, hBZ q hq]
  exact ((congrArg A hqp).trans (hA q n)).symm

end Phi44.Proofs
