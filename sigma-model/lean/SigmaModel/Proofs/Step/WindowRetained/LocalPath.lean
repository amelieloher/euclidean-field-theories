module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets

/-! Local retained exponent estimates along a joint input/output path,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G')
  (V : D → Config G' n) (q : D → Config G n) (a : D) (R : ℝ)

local notation "s" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- The three row squares inherit a quadratic bound on their vector arguments. -/
theorem rowFar_path_jet (h : RowOf G ⊕ G')
    (hphys : LiftFlatScore.JetAt 8 (fun t => X.phys B (q t) (V t) h) a R)
    (haff : LiftFlatScore.JetAt 8
      (fun t => X.affineAt (s t) (X.coord (V t) (q t)) h) a R)
    (hres : LiftFlatScore.JetAt 8 (fun t => X.resid (s t) h) a R) :
    LiftFlatScore.JetAt 8 (fun t => X.rowFar (s t) h) a (3 * 2 ^ 8 * R ^ 2 / 2) := by
  have he : (fun t => X.rowFar (s t) h) =
      fun t => ((2 : ℝ)⁻¹ •
        (‖X.phys B (q t) (V t) h‖ ^ 2 -
          ‖X.affineAt (s t) (X.coord (V t) (q t)) h‖ ^ 2)) +
        (2 : ℝ)⁻¹ • ‖X.resid (s t) h‖ ^ 2 := by
    funext t
    simp [StepOn.rowFar, StepOn.beyond, StepOn.Near, IsNear,
      StepOn.rowRest, StepOn.rowStat, div_eq_mul_inv, mul_comm]
  rw [he]
  have h₁ := hphys.inner hphys
  have h₂ := haff.inner haff
  have h₃ := hres.inner hres
  simp only [real_inner_self_eq_norm_sq] at h₁ h₂ h₃
  apply (((h₁.sub h₂).smul (2 : ℝ)⁻¹).add (h₃.smul (2 : ℝ)⁻¹)).mono
  simp only [Real.norm_eq_abs, abs_inv, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

/-- The local exponent budget uses only the actual nonzero weighted contributions.
In particular no smoothness of unread sample coordinates is required. -/
structure LocalPathBudget (o : G') : Prop where
  fine : ∀ e ∈ X.edges B, endWeight X.g X.T X.T' e o ≠ 0 → ∀ i,
    LiftFlatScore.JetAt 8 (fun t => X.rowFar (s t) (Sum.inl (i,e))) a R
  block : o ∈ B → LiftFlatScore.JetAt 8 (fun t => X.rowFar (s t) (Sum.inr o)) a R
  bond : ∀ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o ≠ 0 →
    LiftFlatScore.JetAt 8 (fun t => X.bondFar (s t) f) a R
  plaquette : ∀ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o ≠ 0 →
    LiftFlatScore.JetAt 8 (fun t => X.plaquetteFar (s t) Y) a R
  area : ∀ y ∈ X.free B ∅, X.T.blockOf X.g X.T' y = o →
    LiftFlatScore.JetAt 8
      (fun t => Real.log (inner ℝ (X.parent (V t) y : Amb n) (q t y))) a R

/-- The local exponent is a finite weighted sum of these contributions. -/
theorem local_exp_path_jet (o : G')
    (h : LocalPathBudget X B V q a R o) :
    LiftFlatScore.JetAt 8 (fun t => X.locExp (s t) o) a
      (|X.b| * (2 * (∑ e ∈ X.edges B, |endWeight X.g X.T X.T' e o|) +
        (B.filter (· = o)).card +
        (∑ f : X.T'.bondsIn B, |coarseEndWeight X.T' f.1 o|) +
        ∑ Y : X.T'.plaquettesIn B, |cornerWeight X.T' Y.1 o|) * R +
        ((X.free B ∅).filter (fun y => X.T.blockOf X.g X.T' y = o)).card * R) := by
  have h₁ : LiftFlatScore.JetAt 8 (fun t =>
      ∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
        ∑ i, X.rowFar (s t) (Sum.inl (i,e))) a
      (∑ e ∈ X.edges B, |endWeight X.g X.T X.T' e o| * (2 * R)) := by
    apply LiftFlatScore.JetAt.sum
    intro e he
    by_cases hz : endWeight X.g X.T X.T' e o = 0
    · simp only [hz, abs_zero, zero_mul]
      simpa using (LiftFlatScore.JetAt.const 8 (0 : ℝ) a)
    · have H := (LiftFlatScore.JetAt.sum Finset.univ
        (fun i _ => h.fine e he hz i)).smul (endWeight X.g X.T X.T' e o)
      simpa using H
  have h₂ : LiftFlatScore.JetAt 8 (fun t =>
      ∑ Y ∈ B.filter (· = o), X.rowFar (s t) (Sum.inr Y)) a
      (∑ _ ∈ B.filter (· = o), R) := by
    apply LiftFlatScore.JetAt.sum
    intro Y hY
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hY
    exact h.block hm
  have h₃ : LiftFlatScore.JetAt 8 (fun t =>
      ∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.1 o * X.bondFar (s t) f) a
      (∑ f : X.T'.bondsIn B, |coarseEndWeight X.T' f.1 o| * R) := by
    apply LiftFlatScore.JetAt.sum
    intro f _
    by_cases hz : coarseEndWeight X.T' f.1 o = 0
    · simp only [hz, abs_zero, zero_mul]
      simpa using (LiftFlatScore.JetAt.const 8 (0 : ℝ) a)
    · simpa only [Real.norm_eq_abs, smul_eq_mul] using (h.bond f hz).smul
        (coarseEndWeight X.T' f.1 o)
  have h₄ : LiftFlatScore.JetAt 8 (fun t =>
      ∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.1 o * X.plaquetteFar (s t) Y) a
      (∑ Y : X.T'.plaquettesIn B, |cornerWeight X.T' Y.1 o| * R) := by
    apply LiftFlatScore.JetAt.sum
    intro Y _
    by_cases hz : cornerWeight X.T' Y.1 o = 0
    · simp only [hz, abs_zero, zero_mul]
      simpa using (LiftFlatScore.JetAt.const 8 (0 : ℝ) a)
    · simpa only [Real.norm_eq_abs, smul_eq_mul] using (h.plaquette Y hz).smul
        (cornerWeight X.T' Y.1 o)
  have h₅ := LiftFlatScore.JetAt.sum
    ((X.free B ∅).filter (fun y => X.T.blockOf X.g X.T' y = o))
    (fun y hy => h.area y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  have H := (((h₁.add h₂).add h₃).add h₄).smul (-X.b)
  unfold StepOn.locExp
  simp only [StepOn.beyond, StepOn.Near, IsNear, Finset.notMem_empty,
    false_and, exists_false, ite_false]
  apply (H.sub h₅).mono
  simp only [Real.norm_eq_abs, abs_neg, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  ring_nf
  rfl

end SigmaModel.WindowRetained

