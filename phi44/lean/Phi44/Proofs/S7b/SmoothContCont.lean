module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.SmoothCont
import Phi44.Proofs.S7b.SmoothContCont.ParameterRegularity
import Phi44.Proofs.S7b.SmoothContCont.JointCalculus

/-! Joint smoothness of the transfer matrix in the parameters used at
paper lines 1589, 1597–1599, and 3910. -/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Phi44.Proofs

open SmoothContCont

/-- The parameter comparison of the transfer equations gives joint smoothness
and a locally uniform exponential bound on the derivative. -/
public theorem transferMatrixSmoothInParameters_of
    (_h1 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (h2 : Phi44.HSInverse.ExistsUnique.Stmt)
    (h3 : Phi44.GibbsLaw.ExpMoments.Stmt) :
    Phi44.TransferMatrix.SmoothInParameters.Stmt := by
  intro X Y _ _ d W₀ W c U hc hU h₀ hW hH Tadj J hJ
  classical
  have hμ (s : Fin d → ℝ) (hs : s ∈ U) :=
    h3 X (affinePotential W₀ W s) c hc
      ((affinePotential_smooth h₀.contDiff (fun i => (hW i).contDiff) s).of_le (by simp))
      (hH s hs)
  refine ⟨fun s hs => (hμ s hs).1, fun x y => ?_⟩
  let f (p : (Fin d → ℝ) × (X → ℝ)) := J p.1 p.2 x y
  have hlocal (s₀ : Fin d → ℝ) (hs₀ : s₀ ∈ U) :
      ∃ ε > 0, ContDiffOn ℝ ∞ f (Metric.ball s₀ ε ×ˢ Set.univ) ∧
        ∃ K a : ℝ, ∀ s ∈ Metric.ball s₀ ε, ∀ z, ‖fderiv ℝ f (s, z)‖ ≤ K * Real.exp (a * ‖z‖) := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
    let S := Metric.ball s₀ ε
    let u (s : S) (z : X → ℝ) (I : Fin 1 → X) := J s.val z (I 0) y
    let F (_ : S) (_ : X → ℝ) (I : Fin 1 → X) := Tadj (I 0) y
    have hS : IsOpen S := Metric.isOpen_ball
    have hMs (s : S) (i : Fin d) : |s.val i| ≤ ‖s₀‖ + ε := by
      have hh := (norm_le_norm_sub_add s.val s₀)
      have hball : s.val ∈ Metric.ball s₀ ε := s.property
      have hd : ‖s.val - s₀‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hball
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm s.val i).trans (show ‖s.val‖ ≤ ‖s₀‖ + ε by linarith only [hh, hd])
    have hUniform : UniformPotential (fun s : S => affinePotential W₀ W s.val) :=
      uniformPotential_affine h₀ hW (show 0 ≤ ‖s₀‖ + ε by positivity) hMs
    have hjet (n : ℕ) (I : Fin 1 → X) : ParameterJet (fun s z => u s z I) n :=
      parameterJet_of_equation h2 h3 h₀ hW hUniform hc (fun s => hH s.val (hb s.property))
        (by decide : 0 < 1) (u := u) (F := F)
        (fun s I => (hJ s.val (hb s.property)).contDiff (I 0) y)
        (fun s I => (hJ s.val (hb s.property)).memLp (I 0) y)
        (fun s z I => (hJ s.val (hb s.property)).equation y z I)
        (fun I => ParameterJet.const (Tadj (I 0) y) n) I
    let g : S → (X → ℝ) → ℝ := fun s z => u s z (fun _ => x)
    have hg (n : ℕ) : ParameterJet g n := hjet n (fun _ => x)
    have hsame (p : (Fin d → ℝ) × (X → ℝ)) (hp : p.1 ∈ S) : f p = parameterExtension g p :=
      (parameterExtension_apply g ⟨p.1, hp⟩ p.2).symm
    refine ⟨ε, hε, ?_, ?_⟩
    · have hcont : ContDiffOn ℝ ∞ (parameterExtension g) (S ×ˢ Set.univ) :=
        contDiffOn_infty.mpr fun n => (hg (n + 1)).contDiffOn_extension hS
      exact hcont.congr fun p hp => hsame p hp.1
    · obtain ⟨K, a, hK⟩ := (hg 1).extension_fderiv_bound hS
      refine ⟨K, a, fun s hs z => ?_⟩
      have he : f =ᶠ[𝓝 (s, z)] parameterExtension g :=
        (continuous_fst.continuousAt.eventually (hS.mem_nhds hs)).mono fun p hp => hsame p hp
      rw [he.fderiv_eq]
      exact hK ⟨s, hs⟩ z
  refine ⟨?_, fun s hs => ?_⟩
  · intro p hp
    obtain ⟨ε, hε, hsmooth, _⟩ := hlocal p.1 hp.1
    have hOpen : IsOpen (Metric.ball p.1 ε ×ˢ (Set.univ : Set (X → ℝ))) :=
      Metric.isOpen_ball.prod isOpen_univ
    have hmem : p ∈ Metric.ball p.1 ε ×ˢ (Set.univ : Set (X → ℝ)) :=
      ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    exact (hsmooth.contDiffAt (hOpen.mem_nhds hmem)).contDiffWithinAt
  · obtain ⟨ε, hε, _, hK⟩ := hlocal s hs
    exact ⟨ε, hε, hK⟩

end Phi44.Proofs
