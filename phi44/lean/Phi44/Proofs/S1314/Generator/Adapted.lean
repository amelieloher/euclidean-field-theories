module

public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.S1314.Generator.BoxCausality
import Phi44.Proofs.S1314.Generator.BoxLimit
import Phi44.Proofs.S1314.Generator.BoundaryL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Reconstruction of critical spins from the initial field and the stopped noise. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.Generator

/-- Countably many noise times suffice to recover a continuous version stopped at (t). -/
@[expose] public noncomputable def pastNoise {Ω : Type*} (ξ : (ℝ × Site → ℝ) → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℕ → Field :=
  fun k x => ξ (timeSiteIndicator (min (denseSeq ℝ≥0 k) t) x) ω

private theorem recover_driver (S : Finset Site) :
    ∃ restore : (ℕ → BoxE S) → C(ℝ≥0, BoxE S), Measurable restore ∧
      ∀ w : C(ℝ≥0, BoxE S), restore (fun k => w (denseSeq ℝ≥0 k)) = w := by
  let eval (w : C(ℝ≥0, BoxE S)) (k : ℕ) := w (denseSeq ℝ≥0 k)
  have hc : Continuous eval := continuous_pi fun k => continuous_eval_const (denseSeq ℝ≥0 k)
  have hi : Function.Injective eval := by
    intro w v h
    apply ContinuousMap.ext
    intro t
    exact congrFun ((denseRange_denseSeq (α := ℝ≥0)).equalizer w.continuous v.continuous h) t
  obtain ⟨restore, hM, hR⟩ := (hc.measurableEmbedding hi).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨0⟩)
  exact ⟨restore, hM, fun w => congrFun hR w⟩

private theorem measurable_box_eval (S : Finset Site) (m g : ℝ) (hg : 0 ≤ g)
    (t : ℝ) (x : S) :
    Measurable (fun p : BoxE S × C(ℝ≥0, BoxE S) => boxPath S m g hg p.1 p.2 t x) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun w => box_path_continuous_initial S m g hg w t x)
    (fun u => (box_path_continuous_driver S m g hg u t x).measurable)

private theorem centeredBox_contains (x : Site) : ∃ r : ℕ, x ∈ box r := by
  let r := ∑ i : Fin 4, (x i).natAbs
  refine ⟨r, ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have : (x i).natAbs ≤ r :=
    Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

private theorem continuous_drift {m g : ℝ} {X : ℝ → Field}
    (hX : ∀ x, Continuous (fun t => X t x)) (x : Site) :
    Continuous (fun t => langevinDrift m g (X t) x) := by
  unfold langevinDrift latticeLaplacian
  fun_prop

/-- For a solution in the weighted uniqueness class, a spin at time (t) is
a measurable function of the initial field and countably many noise coordinates
up to (t). -/
public theorem langevin_spin_from_past (hwalk : WalkBounds.Stmt)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Field}
    {m g : ℝ} (hg : 0 ≤ g) {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    (hφ : IsLangevinSolution m g μ ξ φ P) (t : ℝ≥0) (x : Site) :
    ∃ f : Field × (ℕ → Field) → ℝ, Measurable f ∧
      (fun ω => φ t ω x) =ᵐ[P] fun ω => f (φ 0 ω, pastNoise ξ t ω) := by
  obtain ⟨r, hr⟩ := centeredBox_contains x
  let S (n : ℕ) := box (n + r)
  let xS (n : ℕ) : S n := ⟨x, box_mem_add hr n⟩
  choose restore hrestore heval using fun n => recover_driver (S n)
  let z (n : ℕ) (u : Field) : BoxE (S n) := WithLp.toLp 2 fun y => u y
  let v (n : ℕ) (a : ℕ → Field) : C(ℝ≥0, BoxE (S n)) :=
    restore n (fun k => WithLp.toLp 2 fun y => Real.sqrt 2 * a k y)
  let F (n : ℕ) (p : Field × (ℕ → Field)) :=
    boxPath (S n) m g hg (z n p.1) (v n p.2) t (xS n)
  have hF (n : ℕ) : Measurable (F n) := by
    have hz : Measurable (z n) := (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun y => measurable_pi_apply (y : Site))
    have hv : Measurable (v n) := (hrestore n).comp (measurable_pi_iff.mpr fun k =>
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun y =>
        (measurable_const.mul ((measurable_pi_apply (y : Site)).comp (measurable_pi_apply k)))))
    exact (measurable_box_eval (S n) m g hg t (xS n)).comp
      ((hz.comp measurable_fst).prodMk (hv.comp measurable_snd))
  let f (p : Field × (ℕ → Field)) := (limsup (fun n => (F n p : EReal)) atTop).toReal
  refine ⟨f, (Measurable.limsup fun n => measurable_coe_real_ereal.comp (hF n)).ereal_toReal, ?_⟩
  have hnoise : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ y : Site,
      let a := (min (denseSeq ℝ≥0 k) t : ℝ)
      φ a ω y = φ 0 ω y + (∫ s in (0 : ℝ)..a, langevinDrift m g (φ s ω) y) +
        Real.sqrt 2 * pastNoise ξ t ω k y :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun y => hφ.integral_eq _ (min (denseSeq ℝ≥0 k) t).2 y
  filter_upwards [hφ.continuous, hφ.growth, hnoise] with ω hc hw hn
  let X (s : ℝ) : Field := φ (max s 0) ω
  have hX (y : Site) : Continuous (fun s => X s y) :=
    (hc y).comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
  have hX_eq {s : ℝ} (hs : 0 ≤ s) : X s = φ s ω := by simp only [X, max_eq_left hs]
  let R (s : ℝ) (y : Site) := X s y - X 0 y - ∫ a in (0 : ℝ)..s, langevinDrift m g (X a) y
  have hR (y : Site) : Continuous (fun s => R s y) := by
    have hD := continuous_drift (m := m) (g := g) hX y
    have hI : Continuous (fun s : ℝ => ∫ a in (0 : ℝ)..s, langevinDrift m g (X a) y) := by
      apply Differentiable.continuous (𝕜 := ℝ)
      intro s
      exact (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable (μ := volume) 0 s)
        hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt).differentiableAt
    exact ((hX y).sub continuous_const).sub hI
  have hR0 (y : Site) : R 0 y = 0 := by
    simp only [R, sub_self, intervalIntegral.integral_same]
  let w (n : ℕ) : C(ℝ≥0, BoxE (S n)) :=
    ⟨fun s => WithLp.toLp 2 fun y => R s y, (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun y => (hR y).comp NNReal.continuous_coe)⟩
  let Y (n : ℕ) := boxPath (S n) m g hg (z n (φ 0 ω)) (w n)
  have hW : weightedPathSize X t < ⊤ := by
    apply lt_of_le_of_lt ?_ (hw t)
    apply ENNReal.tsum_le_tsum
    intro y
    apply mul_le_mul' le_rfl
    refine iSup₂_le fun s hs => ?_
    rw [congrFun (hX_eq hs.1) y]
    exact le_iSup₂ (f := fun a (_ : a ∈ Icc 0 (t : ℝ)) => ENNReal.ofReal (φ a ω y ^ 2)) s hs
  have hY := fun n => box_path_spec (S n) m g hg (z n (φ 0 ω)) (w n)
  have hY0 (n : ℕ) (y : Site) (hy : y ∈ S n) : Y n 0 y = X 0 y := by
    change boxPath (S n) m g hg (z n (φ 0 ω)) (w n) 0 y = X 0 y
    rw [congrFun (hY n).2.1 y, congrFun (hX_eq le_rfl) y]
    simp only [extend, hy, dite_true, z]
  have hYnoise (n : ℕ) (y : Site) (hy : y ∈ S n) (s : ℝ) (hs : 0 ≤ s) :
      R s y = Y n s y - Y n 0 y - ∫ a in (0 : ℝ)..s, langevinDrift m g (Y n a) y := by
    have H := (hY n).2.2.2 ⟨y, hy⟩ s hs
    change Y n s y = z n (φ 0 ω) ⟨y, hy⟩ +
      (R (s.toNNReal : ℝ) y - R (0 : ℝ≥0) y) + _ at H
    rw [Real.coe_toNNReal _ hs, NNReal.coe_zero, hR0] at H
    rw [H, hY0 n y hy, congrFun (hX_eq le_rfl) y]
    change R s y = φ 0 ω y + _ + _ - φ 0 ω y - _
    ring
  have hlim := box_paths_tendsto hwalk hg Y t.2 hW hX (fun n => (hY n).1)
    (fun n => (hY n).2.2.1) hY0 hYnoise hr
  let wStop (n : ℕ) : C(ℝ≥0, BoxE (S n)) :=
    ⟨fun s => w n (min s t), (w n).continuous.comp (continuous_id.min continuous_const)⟩
  have hsample (n k : ℕ) :
      wStop n (denseSeq ℝ≥0 k) = WithLp.toLp 2 (fun y : S n => Real.sqrt 2 * pastNoise ξ t ω k y) := by
    let a := min (denseSeq ℝ≥0 k) t
    apply WithLp.ofLp_injective 2
    funext y
    change R (a : ℝ) y = _
    have hI : (∫ s in (0 : ℝ)..(a : ℝ), langevinDrift m g (X s) y) =
        ∫ s in (0 : ℝ)..(a : ℝ), langevinDrift m g (φ s ω) y := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (show (0 : ℝ) ≤ a from a.2)] at hs
      exact congrArg (fun η => langevinDrift m g η y) (hX_eq hs.1)
    dsimp only [R]
    have ha : X (a : ℝ) y = φ (a : ℝ) ω y := by simp only [X, max_eq_left (show 0 ≤ (a : ℝ) from a.2)]
    have h0 : X 0 y = φ 0 ω y := by simp only [X, max_self]
    have hh := hn k (y : Site)
    change φ (a : ℝ) ω y = φ 0 ω y +
      (∫ s in (0 : ℝ)..(a : ℝ), langevinDrift m g (φ s ω) y) +
      Real.sqrt 2 * pastNoise ξ t ω k y at hh
    rw [ha, h0, hI, hh]
    ring
  have hmatch (n : ℕ) : F n (φ 0 ω, pastNoise ξ t ω) = Y n t x := by
    have hv' : v n (pastNoise ξ t ω) = wStop n := by
      unfold v
      simp_rw [← hsample n]
      exact heval n _
    have hEq : EqOn (wStop n) (w n) (Iic t) := fun s hs =>
      congrArg (w n : ℝ≥0 → BoxE (S n)) (min_eq_left hs)
    change boxPath (S n) m g hg (z n (φ 0 ω)) (v n (pastNoise ξ t ω)) t x = _
    rw [hv']
    exact congrFun (box_path_causal (S n) m g hg (z n (φ 0 ω)) (wStop n) (w n) t hEq) x
  simp only [f, hmatch]
  have hlim' : Tendsto (fun n => (Y n t x : EReal)) atTop (𝓝 (X t x : EReal)) :=
    (continuous_coe_real_ereal.tendsto (X t x)).comp hlim
  rw [hlim'.limsup_eq, EReal.toReal_coe]
  simp only [X, max_eq_left (show 0 ≤ (t : ℝ) from t.2)]

end Phi44.Proofs.Generator
