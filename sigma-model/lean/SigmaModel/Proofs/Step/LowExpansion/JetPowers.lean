module

public import SigmaModel.Proofs.Step.LowExpansion.ParameterJets
public import SigmaModel.Proofs.Step.LowExpansion.FiniteRows

/-! Polynomial losses under operations on the fixed-order Taylor parameter jets (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open LiftFlatScore

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r a b : ℕ} {x : E} {R : ℝ}

theorem jet_pow_mono {f : E → F} (hf : LiftFlatScore.JetAt r f x (R ^ a))
    (hR : 1 ≤ R) (hab : a ≤ b) : LiftFlatScore.JetAt r f x (R ^ b) :=
  hf.mono (pow_le_pow_right₀ hR hab)

theorem jet_pow_add {f g : E → F} (hf : LiftFlatScore.JetAt r f x (R ^ a))
    (hg : LiftFlatScore.JetAt r g x (R ^ b)) (hR : 2 ≤ R) :
    LiftFlatScore.JetAt r (fun z => f z + g z) x (R ^ (max a b + 1)) := by
  have h₁ := pow_le_pow_right₀ (show 1 ≤ R by linarith) (le_max_left a b)
  have h₂ := pow_le_pow_right₀ (show 1 ≤ R by linarith) (le_max_right a b)
  refine (hf.add hg).mono ?_
  rw [pow_succ]
  nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hR
    (show 0 ≤ R ^ max a b by positivity)]

theorem jet_pow_sub {f g : E → F} (hf : LiftFlatScore.JetAt r f x (R ^ a))
    (hg : LiftFlatScore.JetAt r g x (R ^ b)) (hR : 2 ≤ R) :
    LiftFlatScore.JetAt r (fun z => f z - g z) x (R ^ (max a b + 1)) := by
  exact (hf.sub hg).mono (by
    have h₁ := pow_le_pow_right₀ (show 1 ≤ R by linarith) (le_max_left a b)
    have h₂ := pow_le_pow_right₀ (show 1 ≤ R by linarith) (le_max_right a b)
    rw [pow_succ]
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hR
      (show 0 ≤ R ^ max a b by positivity)])

theorem jet_pow_smul {f : E → ℝ} {g : E → F} (hf : LiftFlatScore.JetAt r f x (R ^ a))
    (hg : LiftFlatScore.JetAt r g x (R ^ b)) (hR : 1 ≤ R) (hR' : (2 : ℝ) ^ r ≤ R) :
    LiftFlatScore.JetAt r (fun z => f z • g z) x (R ^ (a + b + 1)) := by
  apply (parameter_jet_smul hf hg).mono
  rw [pow_succ, pow_add]
  calc
    _ ≤ R * R ^ a * R ^ b := by gcongr
    _ = _ := by ring

theorem jet_pow_mul {f g : E → ℝ} (hf : LiftFlatScore.JetAt r f x (R ^ a))
    (hg : LiftFlatScore.JetAt r g x (R ^ b)) (hR : 1 ≤ R) (hR' : (2 : ℝ) ^ r ≤ R) :
    LiftFlatScore.JetAt r (fun z => f z * g z) x (R ^ (a + b + 1)) :=
  jet_pow_smul hf hg hR hR'

theorem jet_pow_inner {n : ℕ} {f g : E → Amb n}
    (hf : LiftFlatScore.JetAt r f x (R ^ a)) (hg : LiftFlatScore.JetAt r g x (R ^ b))
    (hR : 1 ≤ R) (hR' : (2 : ℝ) ^ r ≤ R) :
    LiftFlatScore.JetAt r (fun z => inner ℝ (f z) (g z)) x (R ^ (a + b + 1)) := by
  apply (hf.inner hg).mono
  rw [pow_succ, pow_add]
  calc
    _ ≤ R * R ^ a * R ^ b := by gcongr
    _ = _ := by ring

theorem jet_pow_tang {n : ℕ} {f g : E → Amb n}
    (hf : LiftFlatScore.JetAt r f x (R ^ a)) (hg : LiftFlatScore.JetAt r g x (R ^ b))
    (hR : 2 ≤ R) (hR' : (2 : ℝ) ^ r ≤ R) :
    LiftFlatScore.JetAt r (fun z => tang (f z) (g z)) x (R ^ (2 * a + b + 3)) := by
  have h := jet_pow_smul (jet_pow_inner hf hg (by linarith) hR') hf (by linarith) hR'
  have h' := jet_pow_sub hg h hR
  exact jet_pow_mono h' (by linarith) (by omega)

theorem jet_pow_kernel {A B : Type} (K : A → B → ℝ) (hK : FiniteKernelRows K)
    (i : A) (f : B → E → F) (h : ∑' b, |K i b| ≤ R)
    (hf : ∀ b, LiftFlatScore.JetAt r (f b) x (R ^ a)) (hR : 1 ≤ R) :
    LiftFlatScore.JetAt r (fun z => ∑' b, K i b • f b z) x (R ^ (a + 1)) := by
  classical
  let S := (hK i).toFinset
  have hz (b : B) (hb : b ∉ S) : K i b = 0 := by
    by_contra he
    exact hb ((Set.Finite.mem_toFinset (hK i)).mpr he)
  have he : (∑' b : B, |K i b|) = ∑ b ∈ S, |K i b| :=
    tsum_eq_sum fun b hb => by simp [hz b hb]
  have hh : ∑ b ∈ S, |K i b| ≤ R := he ▸ h
  have hjet := kernel_parameter_jet (K i) S f hz hh (by positivity) (fun b _ => hf b)
  convert hjet using 1
  rw [pow_succ, mul_comm]

end SigmaModel.LowExpansionAux
