module

public import SigmaModel.Proofs.Loc.Near.Rotations
public import SigmaModel.Proofs.Bg.Sphere.Moderate.WordAmbient
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Local ambient extensions used in the time-cube and smooth-term estimates of
`LocDerivativeNear` (L3002–L3008). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.LocNear

private theorem extend_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} {x : V} {r : ℕ} (hf : ContDiffAt ℝ r f x) :
    ∃ g : V → ℝ, ContDiff ℝ r g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let χ : ContDiffBump x := ⟨R / 2, R, by positivity, by linarith⟩
  let a : V → V := fun y => x + χ y • (y - x)
  have ha : ContDiff ℝ r a := contDiff_const.add
    (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have ham (y : V) : a y ∈ Metric.ball x R := by
    rw [Metric.mem_ball, dist_eq_norm, show a y - x = χ y • (y - x) by simp [a]]
    by_cases hy : y ∈ Metric.ball x R
    · have h := (norm_smul_le (χ y) (y - x)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_of_nonneg χ.nonneg]
          exact χ.le_one))
      exact h.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    · have hzero : χ y = 0 := Function.notMem_support.mp (by simpa only [χ.support_eq] using hy)
      simpa [hzero] using hR
  refine ⟨f ∘ a, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · exact ((hfs.mono hsub).contDiffAt (Metric.isOpen_ball.mem_nhds (ham y))).comp y
      ha.contDiffAt
  · have hx : x ∈ Metric.ball x χ.rIn := Metric.mem_ball_self χ.rIn_pos
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    simp only [Function.comp_apply, a, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),
      one_smul]
    congr 1
    abel

theorem zero_ambient_flow {G : Type*} [Fintype G] {n : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (q : Config G n) :
    Bg.ambientConfig (locSpinFlow w 0 q) = Bg.ambientConfig q := by
  funext x
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  simpa [Bg.ambientConfig] using (spin_motion w hw 0 q 0 le_rfl (fun _ => by simp) x).1

open Classical in
theorem ambient_word_jet {G : Type*} [Fintype G] {n : ℕ} (w : LocWord G n) (hw : w.IsUnit)
    (q : Config G n) (F : Config G n → ℝ) (f : (G → Amb n) → ℝ)
    (hF : ∀ p, f (Bg.ambientConfig p) = F p)
    (hf : ContDiffAt ℝ w.length f (Bg.ambientConfig q)) :
    locWordDeriv w F q = Bg.rotWord w f (Bg.ambientConfig q) := by
  obtain ⟨g, hg, hgf⟩ := extend_at hf
  let ψ := fun t => Bg.ambientConfig (locSpinFlow w t q)
  have hψ : Continuous ψ := by
    simp only [ψ, spin_flow_ambient w hw]
    exact (smooth_ambient_flow w 0).continuous.comp (continuous_id.prodMk continuous_const)
  have heq : g ∘ ψ =ᶠ[𝓝 0] f ∘ ψ :=
    hgf.comp_tendsto (by
      have hψ₀ : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := hψ.continuousAt.tendsto
      simpa only [ψ, zero_ambient_flow w hw] using hψ₀)
  have heq' := (heq.iteratedFDeriv ℝ w.length).eq_of_nhds
  have hgword := (Bg.RotWordFlow.proof n w g (Bg.ambientConfig q)
    (fun c hc => (hw c hc).1)).1 hg
  suffices locWordDeriv w F q = Bg.rotWord w g (Bg.ambientConfig q) by
    rw [this, (Bg.RotationWords.rotWord_congr w hgf).eq_of_nhds]
  rw [← hgword]
  simp only [locWordDeriv, ← hF]
  have hfun : (fun t => f (Bg.ambientConfig (locSpinFlow w t q))) = f ∘ ψ := rfl
  rw [hfun, ← heq']
  congr 2
  funext t
  exact congrArg g (spin_flow_ambient w hw t q)

open Classical in
theorem local_mixed_time {G : Type*} [Fintype G] {n m : ℕ}
    (w : LocWord G n) (hw : w.IsUnit) (q : Config G n)
    (S : Finset G) (hS : ∀ c ∈ w, c.1 ∈ S) (a : Fin w.length → ℝ)
    (F : Config G n → ℝ) (f : (G → Amb n) → ℝ)
    (hf : ContDiffAt ℝ m f (Bg.ambientConfig (locSpinFlow w a q)))
    (hF : ∀ p, (∀ x ∉ S, p x = q x) → f (Bg.ambientConfig p) = F p)
    (j : Fin m → Fin w.length) :
    ∃ w' : LocWord G n, w'.length = m ∧ w'.IsUnit ∧ (∀ c ∈ w', c.1 ∈ S) ∧
      iteratedFDeriv ℝ m (fun t => F (locSpinFlow w t q)) a (fun i => Pi.single (j i) 1) =
      locWordDeriv w' F (locSpinFlow w a q) := by
  let p := locSpinFlow w a q
  obtain ⟨g, hg, hgf⟩ := extend_at hf
  obtain ⟨w', hl, hw', hs, he⟩ := ambient_mixed_time w hw g hg q a j
  have hS' (c) (hc : c ∈ w') : c.1 ∈ S := by
    obtain ⟨d, hd, he⟩ := List.mem_map.mp (hs c hc)
    exact he ▸ hS d hd
  have hfix (u : LocWord G n) (hu : u.IsUnit) (hSu : ∀ c ∈ u, c.1 ∈ S)
      (b : Fin u.length → ℝ) (p' : Config G n) (x : G) (hx : x ∉ S) :
      locSpinFlow u b p' x = p' x := by
    apply (spin_motion u hu b p' ‖b‖ (norm_nonneg _)
      (fun i => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)) x).2
    rintro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact hx (hSu c hc)
  let v := fun t => Bg.ambientConfig (locSpinFlow w t q)
  let v' := fun t => Bg.ambientConfig (locSpinFlow w' t p)
  have hv : Continuous v := by
    simp only [v, spin_flow_ambient w hw]
    exact (smooth_ambient_flow w 0).continuous.comp (continuous_id.prodMk continuous_const)
  have hv' : Continuous v' := by
    simp only [v', spin_flow_ambient w' hw']
    exact (smooth_ambient_flow w' 0).continuous.comp (continuous_id.prodMk continuous_const)
  have hv₀ : Tendsto v' (𝓝 0) (𝓝 (Bg.ambientConfig p)) := by
    have h : Tendsto v' (𝓝 0) (𝓝 (v' 0)) := hv'.continuousAt.tendsto
    simpa only [v', zero_ambient_flow w' hw'] using h
  have h₁ : (fun t => g (v t)) =ᶠ[𝓝 a] (fun t => F (locSpinFlow w t q)) := by
    filter_upwards [hgf.comp_tendsto hv.continuousAt.tendsto] with t ht
    exact ht.trans (hF _ (fun x hx => hfix w hw hS t q x hx))
  have h₂ : (fun t => g (v' t)) =ᶠ[𝓝 0] (fun t => F (locSpinFlow w' t p)) := by
    filter_upwards [hgf.comp_tendsto hv₀] with t ht
    exact ht.trans (hF _ (fun x hx => (hfix w' hw' hS' t p x hx).trans
      (hfix w hw hS a q x hx)))
  refine ⟨w', hl, hw', hS', ?_⟩
  have he₁ := ((h₁.iteratedFDeriv ℝ m).eq_of_nhds)
  have he₂ := ((h₂.iteratedFDeriv ℝ w'.length).eq_of_nhds)
  change iteratedFDeriv ℝ m (fun t => g (v t)) a (fun i => Pi.single (j i) 1) =
    iteratedFDeriv ℝ w'.length (fun t => g (v' t)) 0 (fun i => Pi.single i 1) at he
  rwa [he₁, he₂] at he

end SigmaModel.LocNear
