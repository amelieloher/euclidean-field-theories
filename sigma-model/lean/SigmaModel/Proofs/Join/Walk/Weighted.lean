module

public import SigmaModel.Proofs.Join.StepTaylor.Taylor
public import SigmaModel.Proofs.Join.Variation.Defect
public import SigmaModel.Proofs.Join.Walk.Mesh
public import SigmaModel.Proofs.Join.Walk.Arc
public import SigmaModel.Proofs.Join.Walk.Paths
public import SigmaModel.Proofs.Join.Walk.WeightTaylor
public import SigmaModel.Proofs.Join.Walk.Greedy
public import SigmaModel.Statements.Join.Potential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Weighted potential, B, L2, L3 (P2:L4158–4171 replacement).
Choose a uniform mesh, apply the greedy walk on the fixed-exterior carrier,
and concatenate the normalized curves.
-/

public section

namespace SigmaModel.JoinWalk

open Compact

noncomputable section

variable {p : ℕ} {M T lam U g C : ℝ}

/-- Remaining time at a mesh point. -/
def Mesh.time (m : Mesh M T lam U g C) (j : ℕ) : ℝ :=
  T - j * (m.ε ^ 2 / 6)

private theorem Mesh.time_mem (m : Mesh M T lam U g C) {j : ℕ} (hj : j ≤ m.N) :
    m.time j ∈ Set.Icc 0 T := by
  have h1 : (j : ℝ) ≤ m.N := by exact_mod_cast hj
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ m.ε ^ 2 / 6)
  have h3 : 0 ≤ (j : ℝ) * (m.ε ^ 2 / 6) := by positivity
  have he := m.time_eq
  exact ⟨by unfold Mesh.time; linarith, by unfold Mesh.time; linarith⟩

private theorem Mesh.time_diff (m : Mesh M T lam U g C) (j : ℕ) :
    m.time j - m.time (j + 1) = m.ε ^ 2 / 6 := by
  simp only [Mesh.time, Nat.cast_add, Nat.cast_one]
  ring

/-- Fixed data for the weighted walk. The exterior carrier carries the
support premise of the drift bound at every mesh point. -/
structure WalkData (p : ℕ) (M T lam U : ℝ) where
  Q : Finset (Site p p)
  P : Finset (Site p p)
  c : Sph 3
  χ : Site p p → ℝ
  k : Site p p → ℝ
  μ : Site p p → ℝ → ℝ
  q : Config (Site p p) 3
  I : ℝ
  card_le : (Q.card : ℝ) ≤ M
  chi_mem : ∀ x, χ x ∈ Set.Icc 0 1
  chi_zero : ∀ x ∉ P, χ x = 0
  weights : ∀ x ∈ Q, 0 ≤ k x ∧ ContDiff ℝ 2 (μ x) ∧
    ∀ t ∈ Set.Icc 0 T, 0 ≤ μ x t ∧ μ x t ≤ U ∧
      |deriv (μ x) t| ≤ U ∧ |deriv (deriv (μ x)) t| ≤ U ∧
      deriv (μ x) t = lam * k x - χ x ^ 2 * μ x t
  drift : ∀ v : Config (Site p p) 3, (∀ x ∉ P, v x = q x) →
    (∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i,
      joinSecond (fun a τ => joinBond (joinCurve c (v x) a (χ x) τ)
        (joinCurve c (v (x + step p p i)) a (χ (x + step p p i)) τ))) ≤
    ∑ x ∈ Q, k x * Real.sqrt (joinDefect c (v x))

namespace WalkData

variable (D : WalkData p M T lam U) (m : Mesh M T lam U g C)

def Carrier : Type := {v : Config (Site p p) 3 // ∀ x ∉ D.P, v x = D.q x}

def initial : D.Carrier := ⟨D.q, fun _ _ => rfl⟩

def carrierMove (hv : JoinVariation.Stmt) (a : Fin 3) (τ : ℝ) (v : D.Carrier) :
    D.Carrier :=
  ⟨move hv D.c D.χ a τ v.1, fun x hx => by
    rw [move_fix hv D.c D.χ a τ v.1 (D.chi_zero x hx)]
    exact v.2 x hx⟩

def sixMove (hv : JoinVariation.Stmt) : Fin 6 → D.Carrier → D.Carrier :=
  ![D.carrierMove hv 0 m.ε, D.carrierMove hv 0 (-m.ε),
    D.carrierMove hv 1 m.ε, D.carrierMove hv 1 (-m.ε),
    D.carrierMove hv 2 m.ε, D.carrierMove hv 2 (-m.ε)]

def potential (j : ℕ) (v : D.Carrier) : ℝ :=
  Θr D.Q D.c D.q lam D.I m.η (fun x => D.μ x (m.time j)) v.1

private theorem step_bound (hv : JoinVariation.Stmt) (hdv : JoinDefectVariation.Stmt)
    (hC : 0 < C) (hlam : 0 < lam) (hU : 0 ≤ U)
    (hA : ∀ c w z : Sph 3, ∀ X Y : ℝ, X ∈ Set.Icc 0 1 → Y ∈ Set.Icc 0 1 →
      ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        let f := fun a τ => joinBond (joinCurve c w a X τ) (joinCurve c z a Y τ)
        |joinMean f ε - joinBond w z - ε ^ 2 / 6 * joinSecond f| ≤ C * ε ^ 3)
    (j : ℕ) (hj : j < m.N) (v : D.Carrier) :
    (∑ a : Fin 6, D.potential m (j + 1) (D.sixMove m hv a v)) / 6 ≤
      D.potential m j v + m.loss := by
  have h1 := mean_step hv hdv (M := M) m.η_pos hC m.Cη_pos hlam hU m.ε_pos m.ε_le
    hA m.defect_taylor D.Q D.card_le D.c D.χ D.k
    (fun x => D.μ x (m.time j)) (fun x => D.μ x (m.time (j + 1))) D.chi_mem
    (fun x hx => (D.weights x hx).1)
    (fun x hx => by
      obtain ⟨_, _, h3⟩ := D.weights x hx
      exact ⟨(h3 _ (m.time_mem hj)).1, (h3 _ (m.time_mem hj)).2.1⟩)
    (fun x hx => by
      obtain ⟨_, h2, h3⟩ := D.weights x hx
      have e := m.time_diff j
      have hle : m.time (j + 1) ≤ m.time j := by
        linarith [show 0 ≤ m.ε ^ 2 / 6 by positivity]
      have ht := weight_taylor h2 hU (T := T) (fun t ht => (h3 t ht).2.2.2.1)
        (m.time_mem hj).1 hle (m.time_mem hj.le).2
      rw [e, (h3 _ (m.time_mem hj)).2.2.2.2] at ht
      exact ht)
    D.q v.1 D.I (D.drift v.1 v.2)
  rw [m.loss_eq]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  rw [Fin.sum_univ_six, Fin.sum_univ_three]
  simp only [potential, sixMove, carrierMove, Matrix.cons_val]
  ring

private theorem initial_bound (hT : 0 < T) (hU : 0 ≤ U) :
    D.potential m 0 D.initial ≤
      joinPotential D.Q D.c D.q D.q lam D.I T D.μ + M * U * m.r := by
  simp only [potential, Θr, joinPotential, Mesh.time, Nat.cast_zero, zero_mul, sub_zero, initial]
  have hsum : ∑ x ∈ D.Q, D.μ x T * Real.sqrt (joinDefect D.c (D.q x) + m.η) ≤
      ∑ x ∈ D.Q, (D.μ x T * Real.sqrt (joinDefect D.c (D.q x)) + U * m.r) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨_, _, h3⟩ := D.weights x hx
    obtain ⟨m1, m2, _⟩ := h3 T ⟨hT.le, le_rfl⟩
    have hs : Real.sqrt (joinDefect D.c (D.q x) + m.η) ≤
        Real.sqrt (joinDefect D.c (D.q x)) + m.r := by
      have hs1 := Real.sq_sqrt (defect_bounds D.c (D.q x)).1
      have hs0 := Real.sqrt_nonneg (joinDefect D.c (D.q x))
      have he := Real.sq_sqrt m.η_pos.le
      rw [m.sqrt_eq] at he
      exact Real.sqrt_le_iff.2 ⟨by linarith [m.r_pos], by
        nlinarith [mul_nonneg hs0 m.r_pos.le]⟩
    have := mul_le_mul_of_nonneg_left hs m1
    have := mul_le_mul_of_nonneg_right m2 m.r_pos.le
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have h4 := mul_le_mul_of_nonneg_right D.card_le (mul_nonneg hU m.r_pos.le)
  linarith

private theorem energy_bound {h₀ h : ℝ} (hg : g = h - h₀) (hg0 : 0 < g)
    (hlam : 0 < lam) {j : ℕ} (hj : j ≤ m.N) (v : D.Carrier)
    (hpot : D.potential m j v < h₀ + g / 2) :
    energyOn 1 D.Q v.1 + 8 * M * C * m.ε ≤
      energyOn 1 D.Q D.q + h / lam - D.I := by
  simp only [potential, Θr] at hpot
  have h2 : 0 ≤ ∑ x ∈ D.Q, D.μ x (m.time j) *
      Real.sqrt (joinDefect D.c (v.1 x) + m.η) :=
    Finset.sum_nonneg fun x hx =>
      mul_nonneg ((D.weights x hx).2.2 _ (m.time_mem hj)).1 (Real.sqrt_nonneg _)
  have h3 : lam * (energyOn 1 D.Q v.1 - energyOn 1 D.Q D.q + D.I +
      8 * M * C * m.ε) ≤ h := by linarith [m.arc_budget]
  rw [← le_div_iff₀' hlam] at h3
  linarith

private theorem terminal_bound (hT : 0 < T) {h : ℝ} (v : D.Carrier)
    (hb : D.potential m m.N v ≤ h) :
    joinPotential D.Q D.c D.q v.1 lam D.I 0 D.μ ≤ h := by
  have ht : m.time m.N = 0 := by simp only [Mesh.time, m.time_eq, sub_self]
  simp only [potential, Θr, ht] at hb
  have h3 : ∑ x ∈ D.Q, D.μ x 0 * Real.sqrt (joinDefect D.c (v.1 x)) ≤
      ∑ x ∈ D.Q, D.μ x 0 * Real.sqrt (joinDefect D.c (v.1 x) + m.η) :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [m.η_pos]))
      ((D.weights x hx).2.2 0 ⟨le_rfl, hT.le⟩).1
  unfold joinPotential
  linarith

private theorem step_arc (hv : JoinVariation.Stmt) (hC : 0 < C)
    (hB : ∀ c w : Sph 3, ∀ a : Fin 3, ∀ X ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        InnerProductGeometry.angle (joinCurve c w a X s) (joinCurve c w a X t) ≤
          C * |s - t|)
    (v : D.Carrier) (a : Fin 6) :
    JoinPath D.Q D.P v.1 (D.sixMove m hv a v).1 (C * m.ε)
      (energyOn 1 D.Q v.1 + 8 * M * C * m.ε) := by
  have gen : ∀ (b : Fin 3) (sg : ℝ), (sg = 1 ∨ sg = -1) →
      JoinPath D.Q D.P v.1 (move hv D.c D.χ b (sg * m.ε) v.1) (C * m.ε)
        (energyOn 1 D.Q v.1 + 8 * M * C * m.ε) := fun b sg hsg =>
    arc_path hv hC m.ε_pos m.ε_le hB D.Q D.P D.card_le D.c D.χ D.chi_mem D.chi_zero
      v.1 b sg hsg
  have g1 : ∀ b, JoinPath D.Q D.P v.1 (move hv D.c D.χ b m.ε v.1) (C * m.ε)
      (energyOn 1 D.Q v.1 + 8 * M * C * m.ε) := fun b => by
    simpa only [one_mul] using gen b 1 (Or.inl rfl)
  have g2 : ∀ b, JoinPath D.Q D.P v.1 (move hv D.c D.χ b (-m.ε) v.1) (C * m.ε)
      (energyOn 1 D.Q v.1 + 8 * M * C * m.ε) := fun b => by
    simpa only [neg_mul, one_mul] using gen b (-1) (Or.inr rfl)
  fin_cases a <;> simp only [sixMove]
  · exact g1 0
  · exact g2 0
  · exact g1 1
  · exact g2 1
  · exact g1 2
  · exact g2 2

private theorem assemble (hv : JoinVariation.Stmt) (hC : 0 < C)
    (hB : ∀ c w : Sph 3, ∀ a : Fin 3, ∀ X ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        InnerProductGeometry.angle (joinCurve c w a X s) (joinCurve c w a X t) ≤
          C * |s - t|)
    (w : ℕ → D.Carrier) (w0 : w 0 = D.initial)
    (wmv : ∀ j < m.N, ∃ a, w (j + 1) = D.sixMove m hv a (w j))
    (H : ℝ)
    (hE : ∀ j ≤ m.N, energyOn 1 D.Q (w j).1 + 8 * M * C * m.ε ≤ H) :
    JoinPath D.Q D.P D.q (w m.N).1 (m.N * (C * m.ε)) H := by
  have hall : ∀ j ≤ m.N, JoinPath D.Q D.P D.q (w j).1 (j * (C * m.ε)) H := by
    intro j
    induction j with
    | zero =>
      intro _
      have hw : (w 0).1 = D.q := by rw [w0]; rfl
      refine ⟨by simp, fun _ => D.q, rfl, by rw [hw],
        fun _ _ _ _ => rfl, fun s _ t _ x => ?_, fun _ _ => ?_⟩
      · rw [angle_self']
        exact abs_nonneg _
      · have he := hE 0 (Nat.zero_le _)
        rw [hw] at he
        have hM : 0 ≤ M := (Nat.cast_nonneg _).trans D.card_le
        have hp : 0 ≤ 8 * M * C * m.ε := by
          have := m.ε_pos
          positivity
        linarith
    | succ j ih =>
      intro hj
      obtain ⟨a, ha⟩ := wmv j hj
      have hprev : j ≤ m.N := by omega
      have harc := path_mono_energy (D.step_arc m hv hC hB (w j) a) (hE j hprev)
      rw [← ha] at harc
      have hp := concat_path (ih hprev) harc
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact hp
  exact hall m.N le_rfl

end WalkData

end
end SigmaModel.JoinWalk

namespace SigmaModel

open JoinWalk

private theorem weighted_potential (hv : JoinVariation.Stmt)
    (hdv : JoinDefectVariation.Stmt) (hty : JoinStepTaylor.Stmt) :
    JoinWeightedPotential.Stmt := by
  classical
  obtain ⟨C, hC, hA, hB, hDD⟩ := hty
  intro M T lam U h₀ h hT hlam hU hh
  let g := h - h₀
  have hg0 : 0 < g := sub_pos.mpr hh
  obtain ⟨m⟩ := mesh_exists (M := (M : ℝ)) (Nat.cast_nonneg _) hT hlam hU hg0 hC hDD
  refine ⟨m.N * (C * m.ε), by have := m.ε_pos; positivity, ?_⟩
  intro p Q P _ _ hQ c χ k μ hχ hχ0 hμ q hdrift I hstart
  let D : WalkData p (M : ℝ) T lam U :=
    ⟨Q, P, c, χ, k, μ, q, I, Nat.cast_le.mpr hQ, hχ, hχ0, hμ, hdrift⟩
  have hst : D.potential m 0 D.initial + m.N * m.loss < h₀ + g / 2 := by
    have hb := D.initial_bound m hT hU
    have ht : joinPotential D.Q D.c D.q D.q lam D.I T D.μ ≤ h₀ := hstart
    linarith [m.total_loss]
  obtain ⟨w, w0, wmv, wbd⟩ := JoinGreedyWalk.proof D.Carrier m.N
    (D.potential m) (D.sixMove m hv) D.initial m.loss (h₀ + g / 2)
    m.loss_nonneg hst (fun j hj v _ => D.step_bound m hv hdv hC hlam hU hA j hj v)
  have hE : ∀ j ≤ m.N, energyOn 1 D.Q (w j).1 + 8 * (M : ℝ) * C * m.ε ≤
      energyOn 1 D.Q D.q + h / lam - D.I :=
    fun j hj => D.energy_bound m rfl hg0 hlam hj (w j) (wbd j hj).2
  refine ⟨(w m.N).1, D.assemble m hv hC hB w w0 wmv _ hE, ?_⟩
  apply D.terminal_bound m hT
  linarith [(wbd m.N le_rfl).2]

theorem JoinWeightedPotential.proof : JoinWeightedPotential.Stmt :=
  weighted_potential JoinVariation.proof JoinDefectVariation.proof JoinStepTaylor.proof

end SigmaModel
