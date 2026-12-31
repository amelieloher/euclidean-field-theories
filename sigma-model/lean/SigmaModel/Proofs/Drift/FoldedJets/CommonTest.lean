module

public import SigmaModel.Proofs.Drift.FoldedJets.CommonPhase
public import SigmaModel.Proofs.Drift.FoldedJets.CutoffLimit
public import SigmaModel.Proofs.Drift.FoldedJets.CutoffCoordinates

/-!
# One ambient cutoff test for the two fixed-side graph charts, L2219–2236.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Set

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def ambientRead (g : ℝ) (q : X → Amb (d+1)) :
    (X → Amb (d+1)) × (X → Amb (d+1)) :=
  (fun x => g⁻¹ • tang (pole d) (q x),
    fun x => g⁻¹ • tang (scaledRef I v g x) (q x))

def ambientCap (g : ℝ) (q : X → Amb (d+1)) : Prop :=
  ‖q‖ ≤ 1 ∧ (∀ x, 0 < inner ℝ (pole d) (q x)) ∧
    ∀ x, 0 < inner ℝ (scaledRef I v g x) (q x)

/-- The cutoff in the two normalized projection coordinates, evaluated with
the same smooth common-chart action. -/
def commonTest (κ : Lattice → ℝ) (g : ℝ) (k : ℕ) (q : X → Amb (d+1)) : ℝ := by
  classical
  exact if ambientCap I v g q then
    cutoff k (ambientRead I v g q) *
      Real.exp (scaledCoarse I v g -
        commonCost I v κ g (fun x => g⁻¹ • readTail (q x)))
  else 0

omit [Fintype Y] [DecidableEq X] in
private theorem cap_measurable (g : ℝ) : MeasurableSet {q | ambientCap I v g q} := by
  have h (T : X → Amb (d+1)) :
      MeasurableSet {q : X → Amb (d+1) | ∀ x, 0 < inner ℝ (T x) (q x)} := by
    rw [show {q : X → Amb (d+1) | ∀ x, 0 < inner ℝ (T x) (q x)} =
      ⋂ x, {q : X → Amb (d+1) | 0 < inner ℝ (T x) (q x)} by ext q; simp]
    exact MeasurableSet.iInter fun x => measurableSet_lt measurable_const
      (((innerSL ℝ (T x)).continuous.comp (continuous_apply x)).measurable)
  exact (measurableSet_le continuous_norm.measurable measurable_const).inter
    ((h (fun _ => pole d)).inter (h (scaledRef I v g)))

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem ambient_read_continuous (g : ℝ) :
    Continuous (ambientRead I v g) := by
  unfold ambientRead tang
  fun_prop

omit [DecidableEq X] in
private theorem common_test_core_continuous (κ : Lattice → ℝ) (g : ℝ) (k : ℕ) :
    Continuous (fun q : X → Amb (d+1) => cutoff k (ambientRead I v g q) *
      Real.exp (scaledCoarse I v g -
        commonCost I v κ g (fun x => g⁻¹ • readTail (q x)))) := by
  let E := X → Amb (d+1)
  let R : E → ℝ × (X → Amb d) := fun q => (g,fun x => g⁻¹ • readTail (q x))
  let A : ℝ × (X → Amb d) → ℝ := fun p => commonCost I v κ p.1 p.2
  have hR : Continuous R := by
    apply Continuous.prodMk continuous_const
    apply continuous_pi
    intro x
    have ht : Continuous (fun q : E => readTail (q x)) :=
      (read_tail_smooth (r := 0)).continuous.comp (continuous_apply x)
    change Continuous (fun q : E => g⁻¹ • readTail (q x))
    exact ht.const_smul (g⁻¹ : ℝ)
  have hA : Continuous A := (common_cost_smooth I v κ (r := 0)).continuous
  have hcost : Continuous (A ∘ R) := hA.comp hR
  have hcut : Continuous (fun q : E => cutoff k (ambientRead I v g q)) :=
    (cutoff_smooth k (r := 0)).continuous.comp (ambient_read_continuous I v g)
  change Continuous (fun q : E => cutoff k (ambientRead I v g q) *
    Real.exp (scaledCoarse I v g - (A ∘ R) q))
  exact hcut.mul (continuous_const.sub hcost).rexp

omit [DecidableEq X] in
theorem common_test_measurable (κ : Lattice → ℝ) (g : ℝ) (k : ℕ) :
    Measurable (commonTest I v κ g k) := by
  classical
  unfold commonTest
  exact Measurable.ite (cap_measurable I v g)
    (common_test_core_continuous I v κ g k).measurable measurable_const

omit [DecidableEq X] in
theorem common_test_bounded (κ : Lattice → ℝ) (g : ℝ) (k : ℕ) :
    ∃ B, ∀ q, |commonTest I v κ g k q| ≤ B := by
  classical
  let f (q : X → Amb (d+1)) := cutoff k (ambientRead I v g q) *
    Real.exp (scaledCoarse I v g - commonCost I v κ g (fun x => g⁻¹ • readTail (q x)))
  have hf : Continuous f := common_test_core_continuous I v κ g k
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X → Amb (d+1)) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max 0 B, fun q => ?_⟩
  unfold commonTest
  split_ifs with h
  · exact (hB q (by simpa [Metric.mem_closedBall,dist_zero_right] using h.1)).trans
      (le_max_right _ _)
  · simp

theorem tangent_graph_projection {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) :
    tang (T : Amb n) (Real.sqrt (1-‖z‖^2) • (T : Amb n) + (z : Amb n)) = z := by
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have hn : inner ℝ (T : Amb n) (T : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  unfold tang
  simp only [inner_add_right, real_inner_smul_right, hz, hn, mul_one, add_zero]
  abel

omit [DecidableEq X] in
theorem common_test_cap_support (κ : Lattice → ℝ) (g : ℝ) (k : ℕ)
    (T : X → Sph (d+1))
    (hT : (∀ x, (T x : Amb (d+1)) = pole d) ∨
      ∀ x, (T x : Amb (d+1)) = scaledRef I v g x)
    (q : Config X (d+1))
    (hq : ∃ x, inner ℝ (T x : Amb (d+1)) (q x : Amb (d+1)) ≤ 0) :
    commonTest I v κ g k (fun x => (q x : Amb (d+1))) = 0 := by
  classical
  unfold commonTest
  split_ifs with h
  · obtain ⟨x,hx⟩ := hq
    rcases hT with he | hp
    · rw [he x] at hx
      exact (not_lt_of_ge hx (h.2.1 x)).elim
    · rw [hp x] at hx
      exact (not_lt_of_ge hx (h.2.2 x)).elim
  · rfl

omit [DecidableEq X] in
theorem common_test_graph_support (κ : Lattice → ℝ) (g : ℝ) (k : ℕ)
    (T : X → Sph (d+1))
    (hT : (∀ x, (T x : Amb (d+1)) = pole d) ∨
      ∀ x, (T x : Amb (d+1)) = scaledRef I v g x)
    (hg : 0 < g) (hsize : g*(2*((k+1 : ℕ):ℝ)) ≤ 1/2)
    (z : TangentFields T) (hz : ∃ x, 1/2 < ‖z x‖) :
    commonTest I v κ g k (graphAmbient T fun x => (z x : Amb (d+1))) = 0 := by
  classical
  obtain ⟨x,hx⟩ := hz
  let q := graphAmbient T (fun x => (z x : Amb (d+1)))
  have hp : tang (T x : Amb (d+1)) (q x) = z x :=
    tangent_graph_projection (T x) (z x)
  have hnorm : 2*((k+1 : ℕ):ℝ) ≤ ‖g⁻¹ • (z x : Amb (d+1))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg), ← div_eq_inv_mul]
    apply (le_div_iff₀ hg).mpr
    rw [mul_comm]
    exact hsize.trans hx.le
  have hq : 2*((k+1 : ℕ):ℝ) ≤ ‖ambientRead I v g q‖ := by
    rcases hT with he | he
    · rw [he x] at hp
      have h1 : ‖g⁻¹ • (z x : Amb (d+1))‖ ≤ ‖(ambientRead I v g q).1‖ := by
        simpa only [ambientRead, hp] using (norm_le_pi_norm (ambientRead I v g q).1 x)
      exact hnorm.trans (h1.trans (norm_fst_le _))
    · rw [he x] at hp
      have h1 : ‖g⁻¹ • (z x : Amb (d+1))‖ ≤ ‖(ambientRead I v g q).2‖ := by
        simpa only [ambientRead, hp] using (norm_le_pi_norm (ambientRead I v g q).2 x)
      exact hnorm.trans (h1.trans (norm_snd_le _))
  unfold commonTest
  split_ifs with h
  · rw [cutoff_zero k _ hq,zero_mul]
  · rfl

end

end SigmaModel.DriftFoldedJets

