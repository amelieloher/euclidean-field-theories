import Comparator.Bridge.SolutionBasic
import YMFlowBridge.Proofs.All

/-! # Comparator `Bridge`: transport between the Challenge's structures and the project's (hand-written) -/

noncomputable section

namespace YMFlowChallenge.Transport

-- The elaborator must unfold structurally recursive definitions (`flowLaw`) at a variable argument to see that the
-- Challenge's copy and the project's are the same; smart unfolding stops it there. This changes no limit.
set_option smartUnfolding false

/-! Maps between the structures of the Challenge's vocabulary (namespace `YMFlowChallenge`) and the project's
(namespace `YMFlow`). The two declarations of each structure are the same text in two namespaces, so every map is
fieldwise: a data field is copied, and a Prop field is the same proof, read at the other type (definitionally equal
after unfolding), except where its statement quantifies over another structure, where that structure's map is
applied. Suffix `toP`: Challenge to project; `ofP`: project to Challenge. -/

section Sym

variable {R : Type}

/-- A symmetry of the Challenge as one of the project. -/
def Sym.toP (Θ : YMFlowChallenge.Sym R) : YMFlow.Sym R := ⟨Θ.perm, Θ.flip, Θ.shift⟩

/-- A symmetry of the project as one of the Challenge. -/
def Sym.ofP (Θ : YMFlow.Sym R) : YMFlowChallenge.Sym R := ⟨Θ.perm, Θ.flip, Θ.shift⟩

end Sym

section LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Local terms of the project as local terms of the Challenge. -/
def LocalTerms.ofP (W : YMFlow.LocalTerms N c Cj) : YMFlowChallenge.LocalTerms N c Cj where
  c_pos := W.c_pos
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable := W.summable

/-- Local terms of the Challenge as local terms of the project. -/
def LocalTerms.toP (W : YMFlowChallenge.LocalTerms N c Cj) : YMFlow.LocalTerms N c Cj where
  c_pos := W.c_pos
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable := W.summable

end LocalTerms

section AdmissibleData

variable {N : ℕ} {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ}
  {H : YMFlow.Field (YMFlow.Torus L) (YMFlow.SU N) → ℝ}

/-- Admissible data of the project as admissible data of the Challenge. -/
def AdmissibleData.ofP (d : YMFlow.AdmissibleData N c C Cj L α H) :
    YMFlowChallenge.AdmissibleData N c C Cj L α H where
  three_le := d.three_le
  continuous := d.continuous
  τ := d.τ
  tau_bounds := d.tau_bounds
  W := LocalTerms.ofP d.W
  W_inv := ⟨d.W_inv.1, fun Θ U => d.W_inv.2 (Sym.toP Θ) U⟩
  W_second := d.W_second
  E := d.E
  E_inv := ⟨d.E_inv.1, fun Θ U => d.E_inv.2 (Sym.toP Θ) U⟩
  E_gauge := d.E_gauge
  E_dep := d.E_dep
  E_smooth := d.E_smooth
  E_flat := d.E_flat
  E_bound := d.E_bound
  E_affine := d.E_affine
  HS_const := d.HS_const
  large_one := d.large_one
  large_two := d.large_two

/-- Admissible data of the Challenge as admissible data of the project. -/
def AdmissibleData.toP (d : YMFlowChallenge.AdmissibleData N c C Cj L α H) :
    YMFlow.AdmissibleData N c C Cj L α H where
  three_le := d.three_le
  continuous := d.continuous
  τ := d.τ
  tau_bounds := d.tau_bounds
  W := LocalTerms.toP d.W
  W_inv := ⟨d.W_inv.1, fun Θ U => d.W_inv.2 (Sym.ofP Θ) U⟩
  W_second := d.W_second
  E := d.E
  E_inv := ⟨d.E_inv.1, fun Θ U => d.E_inv.2 (Sym.ofP Θ) U⟩
  E_gauge := d.E_gauge
  E_dep := d.E_dep
  E_smooth := d.E_smooth
  E_flat := d.E_flat
  E_bound := d.E_bound
  E_affine := d.E_affine
  HS_const := d.HS_const
  large_one := d.large_one
  large_two := d.large_two

end AdmissibleData

section Construction

variable {N : ℕ} {ε : ℝ}

/-- A construction of the project as one of the Challenge. -/
def Construction.ofP (K : YMFlow.Construction N ε) : YMFlowChallenge.Construction N ε where
  two_le_N := K.two_le_N
  ε_pos := K.ε_pos
  ε_le := K.ε_le
  b := K.b
  b_odd := K.b_odd
  three_le_b := K.three_le_b
  R₀ := K.R₀
  r := K.r
  four_le_r := K.four_le_r
  Q := K.Q
  Q_meas := K.Q_meas
  Q_local := K.Q_local
  Q_gauge := K.Q_gauge
  Q_sym := fun h Θ U => K.Q_sym h (Sym.toP Θ) U
  δ₀ := K.δ₀
  δ₀_pos := K.δ₀_pos
  q := K.q
  q_local := K.q_local
  Q_flat := K.Q_flat
  q_smooth := K.q_smooth
  Cq := K.Cq
  q_bound := K.q_bound
  Q_one := K.Q_one
  ψ := K.ψ
  q_deriv := K.q_deriv
  Tbar_grad := K.Tbar_grad
  βstar := K.βstar
  three_le_βstar := K.three_le_βstar
  L₀ := K.L₀
  L₀_pos := K.L₀_pos
  four_dvd_L₀ := K.four_dvd_L₀
  c := K.c
  C := K.C
  Cj := K.Cj
  c_pos := K.c_pos
  C_pos := K.C_pos
  Cj_pos := K.Cj_pos
  wilson := fun L β hβ => by
    obtain ⟨d, hE, hW⟩ := K.wilson L β hβ
    exact ⟨AdmissibleData.ofP d, hE, hW⟩
  step := fun n hn L' hL' β hlo hhi => by
    obtain ⟨βs, h0, hs⟩ := K.step n hn L' hL' β hlo hhi
    refine ⟨βs, h0, fun m hm => ?_⟩
    obtain ⟨⟨H, hH, ⟨d⟩⟩, hr⟩ := hs m hm
    exact ⟨⟨H, hH, ⟨AdmissibleData.ofP d⟩⟩, hr⟩

/-- A construction of the Challenge as one of the project. -/
def Construction.toP (K : YMFlowChallenge.Construction N ε) : YMFlow.Construction N ε where
  two_le_N := K.two_le_N
  ε_pos := K.ε_pos
  ε_le := K.ε_le
  b := K.b
  b_odd := K.b_odd
  three_le_b := K.three_le_b
  R₀ := K.R₀
  r := K.r
  four_le_r := K.four_le_r
  Q := K.Q
  Q_meas := K.Q_meas
  Q_local := K.Q_local
  Q_gauge := K.Q_gauge
  Q_sym := fun h Θ U => K.Q_sym h (Sym.ofP Θ) U
  δ₀ := K.δ₀
  δ₀_pos := K.δ₀_pos
  q := K.q
  q_local := K.q_local
  Q_flat := K.Q_flat
  q_smooth := K.q_smooth
  Cq := K.Cq
  q_bound := K.q_bound
  Q_one := K.Q_one
  ψ := K.ψ
  q_deriv := K.q_deriv
  Tbar_grad := K.Tbar_grad
  βstar := K.βstar
  three_le_βstar := K.three_le_βstar
  L₀ := K.L₀
  L₀_pos := K.L₀_pos
  four_dvd_L₀ := K.four_dvd_L₀
  c := K.c
  C := K.C
  Cj := K.Cj
  c_pos := K.c_pos
  C_pos := K.C_pos
  Cj_pos := K.Cj_pos
  wilson := fun L β hβ => by
    obtain ⟨d, hE, hW⟩ := K.wilson L β hβ
    exact ⟨AdmissibleData.toP d, hE, hW⟩
  step := fun n hn L' hL' β hlo hhi => by
    obtain ⟨βs, h0, hs⟩ := K.step n hn L' hL' β hlo hhi
    refine ⟨βs, h0, fun m hm => ?_⟩
    obtain ⟨⟨H, hH, ⟨d⟩⟩, hr⟩ := hs m hm
    exact ⟨⟨H, hH, ⟨AdmissibleData.toP d⟩⟩, hr⟩

end Construction

end YMFlowChallenge.Transport

end
