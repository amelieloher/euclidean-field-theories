module

public import SigmaModel.Proofs.Compact.Minimum.Chart
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Smooth functions of spins are uniformly dense

A continuous function of finitely many spins is a uniform limit of functions whose normalized
extension is smooth (Stone–Weierstrass). This is used to pass from smooth tests to continuous
tests in `CalReverseStepSupport` and `CalReverseCutoffSupport`, P2:L4654.
-/

public section

namespace SigmaModel.CalReverseSupport

open Compact CompactMinimumTools

variable {X : Type*} [Fintype X] {n : ℕ}

/-- The continuous functions of spins which are restrictions of smooth ambient functions. -/
private def smoothTraces (X : Type*) [Fintype X] (n : ℕ) : Subalgebra ℝ C(Config X n, ℝ) where
  carrier := {g | ∃ G : (X → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
    ∀ q : Config X n, g q = G (fun x => (q x : Amb n))}
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun v => F v * G v, hF.mul hG, fun q => by simp [hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun v => F v + G v, hF.add hG, fun q => by simp [hf, hg]⟩
  algebraMap_mem' c := ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

private theorem separates : (smoothTraces X n).SeparatesPoints := by
  intro q q' hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  set w : Amb n := (q x : Amb n) - (q' x : Amb n) with hw
  have hw0 : w ≠ 0 := sub_ne_zero.mpr fun h => hx (Subtype.ext h)
  let G : (X → Amb n) → ℝ := fun v => inner ℝ w (v x)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  have hc : Continuous fun p : Config X n => G (fun y => (p y : Amb n)) :=
    hG.continuous.comp
      (continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y))
  refine ⟨_, ⟨⟨_, hc⟩, ⟨G, hG, fun _ => rfl⟩, rfl⟩, fun h => ?_⟩
  have h0 : inner ℝ w w = (0 : ℝ) := by
    nth_rewrite 2 [hw]
    rw [inner_sub_right]
    exact sub_eq_zero.mpr h
  exact hw0 (inner_self_eq_zero.mp h0)

/-- Every continuous function of spins is uniformly approximated by continuous functions whose
normalized extension is smooth on the whole chart. -/
theorem exists_smooth_uniform_approx (f : Config X n → ℝ) (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : Config X n → ℝ, Continuous g ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension g) (ambientChart Set.univ) ∧
      ∀ q, |g q - f q| ≤ ε := by
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (smoothTraces X n) separates
  have hmem : (⟨f, hf⟩ : C(Config X n, ℝ)) ∈ (smoothTraces X n).topologicalClosure := by
    rw [htop]
    trivial
  obtain ⟨g, ⟨G, hG, hg⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨g, g.continuous, ?_, fun q => ?_⟩
  · have hhat : ContDiffOn ℝ (⊤ : ℕ∞) (fun v : X → Amb n => G (fun x => hat (v x)))
        (ambientChart Set.univ) := by
      intro v hv
      refine (hG.contDiffAt.comp v ?_).contDiffWithinAt
      rw [contDiffAt_pi]
      intro x
      exact (hat_contDiffAt (hv.choose x)).comp (g := @hat n) v
        (contDiff_apply ℝ (Amb n) x).contDiffAt
    refine hhat.congr fun v hv => ?_
    rw [normalizedExtension_apply _ _ hv.choose, hg]
    rfl
  · rw [abs_sub_comm, ← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist q).trans hdist.le

end SigmaModel.CalReverseSupport
