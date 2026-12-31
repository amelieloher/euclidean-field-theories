module

public import SigmaModel.Statements.Geom.Profile
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-! InsertionProfileFamily, P2:L3997, P2:L4039–4049, P2:L4141–4152, P2:L4509–4514.
-/

public section

namespace SigmaModel

private theorem sq_norm_three (v : Amb 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private theorem sq_norm_two (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem InsertionProfileFamily.proof : InsertionProfileFamily.Stmt := by
  intro ψ hψ S hS R t A hR ht hA hRpos
  obtain ⟨hsm, -, hone, hzero⟩ := hψ
  have hden : ∀ s ∈ S, ∀ x : E2, (0 < t s ∨ x ≠ 0) →
      0 < ‖A s x‖ ^ 2 + (t s * ψ (‖x‖ / R s)) ^ 2 := by
    intro s hs x hx
    by_cases h0 : x = 0
    · subst h0
      have ht0 : 0 < t s := by simpa using hx
      have : ψ (‖(0 : E2)‖ / R s) = 1 := hone _ (by simp)
      rw [this]
      positivity
    · have : 0 < ‖A s x‖ := by simpa using h0
      positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨hs, hx⟩
    apply ContDiffAt.contDiffWithinAt
    have hSn : S ∈ nhds s := hS.mem_nhds hs
    have hR' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => R p.1) (s, x) :=
      ContDiffAt.comp (s, x) (hR.contDiffAt hSn) contDiffAt_fst
    have ht' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => t p.1) (s, x) :=
      ContDiffAt.comp (s, x) (ht.contDiffAt hSn) contDiffAt_fst
    have hA' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => A p.1 p.2) (s, x) := by
      have h : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => (A p.1).toContinuousLinearMap) (s, x) :=
        ContDiffAt.comp (f := Prod.fst) (s, x) (hA.contDiffAt hSn) contDiffAt_fst
      exact h.clm_apply contDiffAt_snd
    have hψ' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => ψ (‖p.2‖ / R p.1)) (s, x) := by
      by_cases h0 : x = 0
      · subst h0
        have hlt : ∀ᶠ p : ℝ × E2 in nhds (s, 0), ‖p.2‖ / R p.1 < 1 := by
          have hc : ContinuousAt (fun p : ℝ × E2 => ‖p.2‖ / R p.1) (s, 0) :=
            (continuous_snd.norm.continuousAt).div hR'.continuousAt (hRpos s hs).ne'
          exact hc.eventually_lt_const (by simp)
        refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hlt] with p hp using hone _ hp.le
      · exact hsm.contDiffAt.comp (s, x)
          ((contDiffAt_snd.norm ℝ h0).div hR' (hRpos s hs).ne')
    have hu : ∀ i, ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × E2 => A p.1 p.2 i) (s, x) :=
      fun i => contDiffAt_euclidean.1 hA' i
    have hd := hden s hs x hx
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact ((contDiffAt_const.mul (ht'.mul hψ')).mul (hu 0)).div
        ((hA'.norm_sq ℝ).add ((ht'.mul hψ').pow 2)) hd.ne'
    · exact ((contDiffAt_const.mul (ht'.mul hψ')).mul (hu 1)).div
        ((hA'.norm_sq ℝ).add ((ht'.mul hψ').pow 2)) hd.ne'
    · exact ((hA'.norm_sq ℝ).sub ((ht'.mul hψ').pow 2)).div
        ((hA'.norm_sq ℝ).add ((ht'.mul hψ').pow 2)) hd.ne'
  · intro s hs x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hd := hden s hs x hx
      have h : ‖insertionProfile ψ (R s) (t s) (A s) x‖ ^ 2 = 1 := by
        have hd' := hd.ne'
        rw [sq_norm_three]
        simp only [insertionProfile, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [sq_norm_two] at hd' ⊢
        generalize t s * ψ (‖x‖ / R s) = a at hd' ⊢
        generalize (A s x) 0 = u at hd' ⊢
        generalize (A s x) 1 = v at hd' ⊢
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
          div_eq_one_iff_eq (pow_ne_zero 2 hd')]
        ring
      nlinarith [norm_nonneg (insertionProfile ψ (R s) (t s) (A s) x)]
    · have hr := hRpos s hs
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
        linarith
      have hz : ψ (‖x‖ / R s) = 0 := hzero _ ((le_div_iff₀ hr).2 hx)
      have hu : ‖A s x‖ ≠ 0 := by simpa using hx0
      ext i
      fin_cases i <;> simp [insertionProfile, hz, hu]

end SigmaModel

