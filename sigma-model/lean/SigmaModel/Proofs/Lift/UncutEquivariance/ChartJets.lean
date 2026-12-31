module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Proofs.Spin.Auxiliary.ChartJets
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-! Polynomial jets of the clipped fields in the scalar inverse (L3906–L3913, L4014). -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg LiftFlatScore

/-- A smooth outer function on a compact range of an inner function with bounded
jets has polynomial jets after composition. -/
theorem polynomialJets_compact {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (I → ℝ) → E} {K : Set E}
    (hK : IsCompact K) (hfK : ∀ z, f z ∈ K)
    (hf : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, JetAt r f z C)
    {g : E → ℝ} (hg : ∀ y ∈ K, ContDiffAt ℝ (⊤ : ENat) g y) :
    HasPolynomialJets (g ∘ f) := by
  have h (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, JetAt r (g ∘ f) z C := by
    obtain ⟨A, hA, hfa⟩ := hf r
    obtain ⟨B, hB, hgb⟩ := JetAt.compact hK (fun y hy => (hg y hy).of_le (by simp))
    exact ⟨r.factorial * B * (max 1 A) ^ r, by positivity,
      fun z => (hfa z).comp (hgb _ (hfK z))⟩
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => contDiffAt_infty.mpr fun r => ?_, fun r => ?_⟩
  · obtain ⟨C, _, hc⟩ := h r
    exact (hc z).smooth
  · obtain ⟨C, hC, hc⟩ := h r
    exact ⟨C, 0, hC, fun z => by simpa using (hc z).norm_le r le_rfl⟩

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

omit [Fintype Y] in
theorem clip_jets (hs : 1 ≤ Real.log D.strength) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, JetAt r (D.clip V) z C := by
  let σ := Real.log D.strength ^ 3
  have hσ : 0 < σ := pow_pos (zero_lt_one.trans_le hs) _
  have hS : 1 ≤ σ ^ 20 := one_le_pow₀ (one_le_pow₀ hs)
  obtain ⟨C, hC, h⟩ := SpinAuxPotential.clipCoord_jet n r
  refine ⟨‖2 * σ ^ 20‖ * C, by positivity, fun z => SpinAuxPotential.jet_pi
    (by positivity) fun x => ?_⟩
  have hh := (h (ContinuousLinearMap.id ℝ (X × Fin n → ℝ))
    (ContinuousLinearMap.norm_id_le) (V (D.parent x)) (σ ^ 20) x z hS).smul
      (2 * σ ^ 20)
  simpa only [ContinuousLinearMap.id_apply, SpinAuxPotential.clip_unscale
    (V (D.parent x)) hσ x, LiftChart.clip] using hh

private noncomputable def graph (u : X → Amb n) (x : X) : Amb n :=
  let w := spinNoise D.strength • u x
  Real.sqrt (1 - ‖w‖ ^ 2) • (V (D.parent x) : Amb n) + w

omit [Fintype Y] in
private theorem graph_smooth (hg : 0 ≤ spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (u : X → Amb n) (hu : ∀ x, ‖u x‖ ≤ 2 * (Real.log D.strength ^ 3) ^ 20) :
    ContDiffAt ℝ (⊤ : ENat) (graph D V) u := by
  apply contDiffAt_pi.mpr
  intro x
  let w : (X → Amb n) → Amb n := fun u => spinNoise D.strength • u x
  have hw : ContDiff ℝ (⊤ : ENat) w := by fun_prop
  have hn : ‖w u‖ < 1 := by
    rw [show w u = spinNoise D.strength • u x by rfl, norm_smul, Real.norm_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left (hu x) hg).trans_lt hsmall
  exact (((contDiffAt_const.sub (hw.contDiffAt.norm_sq ℝ)).sqrt
    (by nlinarith [norm_nonneg (w u)] : 1 - ‖w u‖ ^ 2 ≠ 0)).smul
      contDiffAt_const).add hw.contDiffAt

omit [Fintype X] [Fintype Y] in
private theorem graph_read (hg : 0 ≤ spinNoise D.strength)
    (hs : 1 ≤ Real.log D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (z : X × Fin n → ℝ) :
    graph D V (D.clip V z) = ambientConfig (D.read V z) := by
  funext x
  have he := (SpinOutput.chart_point_graph (V (D.parent x)) hg
    (pow_pos (zero_lt_one.trans_le hs) 3) hsmall).1
    (spinChartProject (V (D.parent x)) z x)
  exact he.symm

omit [Fintype Y] in
private theorem clip_range (hs : 1 ≤ Real.log D.strength) (z : X × Fin n → ℝ) :
    D.clip V z ∈ Metric.closedBall (0 : X → Amb n) (2 * (Real.log D.strength ^ 3) ^ 20) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  exact (SpinOutput.clip_properties (V (D.parent x))
    (pow_pos (zero_lt_one.trans_le hs) 3)).2.1 _

omit [Fintype Y] in
theorem read_comp_jets (hg : 0 ≤ spinNoise D.strength)
    (hs : 1 ≤ Real.log D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (f : (X → Amb n) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f) :
    HasPolynomialJets (fun z => f (ambientConfig (D.read V z))) := by
  have he : (fun z => f (ambientConfig (D.read V z))) = (f ∘ graph D V) ∘ D.clip V := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, graph_read D V hg hs hsmall]
  rw [he]
  apply polynomialJets_compact (isCompact_closedBall _ _) (clip_range D V hs)
    (clip_jets D V hs)
  intro u hu
  have hu' := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤
    2 * (Real.log D.strength ^ 3) ^ 20)).mp (by simpa using hu)
  exact hf.contDiffAt.comp u (graph_smooth D V hg hsmall u hu')

theorem perturbation_jets (hg : 0 ≤ spinNoise D.strength)
    (hs : 1 ≤ Real.log D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.action q + D.cost q V) :
    HasPolynomialJets (D.perturbation V) := by
  let F (u : X → Amb n) :=
    f (graph D V u, ambientConfig V) +
      (∑ x, Real.log (1 - spinNoise D.strength ^ 2 * ‖u x‖ ^ 2) / 2) -
      spinChartQuadratic (D.precision V) (-D.drift V) (fun i => u i.1 i.2)
  have he : D.perturbation V = F ∘ D.clip V := by
    funext z
    simp only [Function.comp_apply, F, graph_read D V hg hs hsmall, htrace,
      LiftChart.perturbation]
  rw [he]
  apply polynomialJets_compact (isCompact_closedBall _ _) (clip_range D V hs)
    (clip_jets D V hs)
  intro u hu
  have hu' := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤
    2 * (Real.log D.strength ^ 3) ^ 20)).mp (by simpa using hu)
  have hgraph := graph_smooth D V hg hsmall u hu'
  have hF : ContDiffAt ℝ (⊤ : ENat) (fun p => f (graph D V p, ambientConfig V)) u :=
    hf.contDiffAt.comp u (hgraph.prodMk contDiffAt_const)
  have harea (x : X) : ContDiffAt ℝ (⊤ : ENat)
      (fun u : X → Amb n => Real.log (1 - spinNoise D.strength ^ 2 * ‖u x‖ ^ 2) / 2) u := by
    have hu₀ : ContDiffAt ℝ (⊤ : ENat) (fun u : X → Amb n => u x) u := by fun_prop
    have hn : spinNoise D.strength * ‖u x‖ < 1 :=
      (mul_le_mul_of_nonneg_left (hu' x) hg).trans_lt hsmall
    have hnon : 1 - spinNoise D.strength ^ 2 * ‖u x‖ ^ 2 ≠ 0 := by
      rw [← mul_pow]
      nlinarith [mul_nonneg hg (norm_nonneg (u x))]
    exact ((contDiffAt_const.sub (contDiffAt_const.mul (hu₀.norm_sq ℝ))).log hnon).div_const _
  have hquad : ContDiff ℝ (⊤ : ENat) (fun u : X → Amb n =>
      spinChartQuadratic (D.precision V) (-D.drift V) (fun i => u i.1 i.2)) := by
    unfold spinChartQuadratic
    fun_prop
  exact (hF.add (ContDiffAt.sum fun x _ => harea x)).sub hquad.contDiffAt

end SigmaModel.LiftUncut
