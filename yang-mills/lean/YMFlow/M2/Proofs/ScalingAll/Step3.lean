module

public import YMFlow.M2.Proofs.ScalingAll.Step2
public import YMFlow.M2.Proofs.ScalingAll.Jfour

/-!
# The steps of the families: index shifts, `J_n^*K_n = K_{n+1} - K_{n+1}²`, `J_{i,j+1} = J_i J_{i+1,j}`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- The index shifted by `n` steps. -/
def shI (p : BlockParams) : Idx p → ℕ → Idx p
  | .inl m, n => .inl (m + n)
  | .inr K, _ => .inr K

theorem Kc_shI (p : BlockParams) (i : Idx p) (n k : ℕ) : Kc p (shI p i n) k = Kc p i (n + k) := by
  cases i <;> simp [shI, Kc, add_assoc]

theorem Js_shI (p : BlockParams) (i : Idx p) (n k : ℕ) : Js p (shI p i n) k = Js p i (n + k) := by
  simp [Js, Kc_shI]

theorem jm_one (p : BlockParams) (i : Idx p) : jm p i 1 = Js p i 0 := by
  rw [jm_succ, jm_zero, Kern.idK_comp]

theorem Kc_prime {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (i : Idx K.params) (n : ℕ) : (Kc K.params i n).prime K.params = Kc K.params i (n + 1) := by
  cases i with
  | inl m => rfl
  | inr Ki =>
    obtain ⟨-, -, c, ν, C, -, -, -, -, -, -, ⟨G, hG⟩, hinf⟩ := hKm
    exact (hinf Ki.1 G Ki.2 hG).2.1

/-- `BodyOf` for the single steps. -/
theorem step_body {N : ℕ} {ε : ℝ} {K : Construction N ε} (hL : M2.LiftAll.Stmt N ε K) :
    ∃ cL CL : ℝ, 0 < cL ∧ 0 < CL ∧ ∀ (i : Idx K.params) (n : ℕ),
      M2.LiftAll.BodyOf K.params cL CL (Kc K.params i n) (Kc K.params i (n + 1)) (Js K.params i n) 1 := by
  obtain ⟨cL, CL, hc, hC, h⟩ := lift_body hL
  refine ⟨cL, CL, hc, hC, fun i n => ?_⟩
  have := h (shI K.params i n) 1
  simp only [Kc_shI, jm_one, Js_shI, add_zero] at this
  exact this

/-- **One step** for the families: `J_n^*K_n = K_{n+1} - K_{n+1}²`. -/
theorem step_pk {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params) (n : ℕ) :
    pk (Js K.params i n) (Kc K.params i n) =
      Kc K.params i (n + 1) - (Kc K.params i (n + 1)).comp (Kc K.params i (n + 1)) := by
  have hb : Odd K.params.b := K.b_odd
  obtain ⟨cL, CL, hcL, -, hstep⟩ := step_body hL
  obtain ⟨c, ν, C, -, -, -, -, hbody⟩ := body_Kc hKm
  obtain ⟨G, hG⟩ := hbody i n
  obtain ⟨G', hG'⟩ := hbody i (n + 1)
  obtain ⟨η, ν', hη, hη1, hν', hcl⟩ := class_all hKm
  obtain ⟨cF, CF, -, hF⟩ := hFl η ν' hη hη1 hν'
  have hcs := (hF _ (hcl i n)).2.1.1
  rw [Kc_prime hKm] at hcs
  have hw : ∀ n, (Kc K.params i n).wnorm ν' ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcl i n).2.2.1
  exact step_pk_gen hb hcL (hstep i n) hG hG' (jmap_cov K.params (Kc_transInv hKm i n)) hcs hν'.le
    (hw n) (hw (n + 1))

end YMFlow.M2.Proofs.ScalingAll
