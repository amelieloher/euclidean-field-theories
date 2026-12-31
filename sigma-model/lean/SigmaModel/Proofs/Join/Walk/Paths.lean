module

public import SigmaModel.Proofs.Join.PathCalculus.Calculus

/-! # Mesh arcs and concatenation, B (P2:L4162–4171 replacement). -/

public section

namespace SigmaModel.JoinWalk

open Compact

variable {p : ℕ}

theorem angle_self' (x : Sph 3) : InnerProductGeometry.angle (x : Amb 3) (x : Amb 3) = 0 := by
  apply InnerProductGeometry.angle_self
  intro h; have : ‖(x : Amb 3)‖ = 1 := by simp
  simp [h] at this

/-- Concatenate two paths of the same energy cap and support. -/
theorem concat_path {Q P : Finset (Site p p)} {q v w : Config (Site p p) 3}
    {l m h : ℝ} :
    JoinPath Q P q v l h → JoinPath Q P v w m h → JoinPath Q P q w (l + m) h :=
  (JoinPathCalculus.proof p Q P q v w l m h h).2.1

/-- Increase the energy cap of a path. -/
theorem path_mono_energy {Q P : Finset (Site p p)} {v w : Config (Site p p) 3}
    {l h h' : ℝ} (hp : JoinPath Q P v w l h) (hh : h ≤ h') :
    JoinPath Q P v w l h' := by
  obtain ⟨hl, f, h0, h1, hs, ha, hE⟩ := hp
  exact ⟨hl, f, h0, h1, hs, ha, fun t ht => (hE t ht).trans hh⟩



end SigmaModel.JoinWalk
